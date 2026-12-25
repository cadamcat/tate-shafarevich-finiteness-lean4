-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Connect
public import OAI.NumberTheory.EllipticRank.XTR.Launch.Stock

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096
open HX.Obj Tally

open Lookup

variable {I A B : NSA.Obj.{0}}

def thenPatch (e : Patch I A) (f : Patch A B) : Patch I B := Transfer.Prog.read
  ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × ((delta% (delta% (delta% ρ.1).1).2) ↪ (delta% (delta% ρ.1).2))) × ((delta% (delta% (delta% ρ.1).1).2) ↪ (delta% (delta% ρ.1).2))) (fun ρ =>
  (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) ↪ (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Function.Embedding.trans (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × ((delta% (delta% (delta% ρ.1).1).2) ↪ (delta% (delta% ρ.1).2))) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) ↪ (delta% (delta% ρ.1).2)) (Patch A B) (Transfer.Prog.push
  ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) ↪ (delta% (delta% ρ.1).2)) (Patch I A) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type)
  (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) A) B) e) f) (Patch I B) (by
                                                                 (set_option backward.isDefEq.respectTransparency false in
                                                                  have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                    (GermKit.U.standard Type) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q32 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 A q4) =>
                                                                    have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                    ρ.1.2 ↪ ρ.2) _ _ q7 :); have q31 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) ↪ q4 (q9.run i)) (q11 : Rep q9.stage e q10) =>
                                                                    have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4 (q9.run i)) (@Transfer.Prog.models_empty q9.stage)
                                                                    (Rep.reidx q5 q9) :); have q29 := (fun (q12 : ShelfModel.Sample → Type) (q13 : Rep q9.stage B q12) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                    (GermKit.U.standard Type) _ B _ q12 q14 q13 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ↪ ρ.2) _ _ q15 :); have q28 := (fun (q17 : Reidx q9.stage)
                                                                    (q18 : (i : ShelfModel.Sample) → q4 (q9.run (q17.run i)) ↪ q12 (q17.run i)) (q19 : Rep q17.stage f q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                    (GermKit.U.standard Type) _ I _ (fun i => q2 (q9.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q3 q9) q17) :);
                                                                    have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4 (q9.run (q17.run i))) q20 (Rep.reidx (Rep.reidx q5 q9) q17) :);
                                                                    have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ B _ (fun i => q12 (q17.run i)) q21 (Rep.reidx q13 q17) :);
                                                                    have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ↪ ρ.1.2) (Patch I A) _ e _ (fun i => q10 (q17.run i)) q22 (@Rep.reidx _ _ _ e q10 q11 q17) :);
                                                                    have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ↪ ρ.1.2) (Patch A B) _ f _ q18 q23 q19 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                    (GermKit.U.standard Type) _ B _ (fun i => q12 (q17.run i)) q20 (Rep.reidx q13 q17) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ↪ ρ.2) _ _ q25 :);
                                                                    have q27 := (@Transfer.Prog.fits q17.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 ↪ ρ.1.2)) × (ρ.1.1.2 ↪ ρ.1.2)) (fun ρ =>
                                                                    ρ.1.1.1.1.2 ↪ ρ.1.1.2) (fun ρ => Function.Embedding.trans ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 ↪ ρ.1.2))
                                                                    (fun ρ => ρ.1.1.2 ↪ ρ.1.2) (Patch A B) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 ↪ ρ.1.2) (Patch I A) (Transfer.Prog.push
                                                                    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                                    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) A) B) e) f) (Patch I B) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q9.run
                                                                    (q17.run i))⟩, q4 (q9.run (q17.run i))⟩, q12 (q17.run i)⟩, q10 (q17.run i)⟩, q18 i⟩) q24 q26 :); (Transfer.doneBase q17.stage _ q27 :) :); (Transfer.discharge _ _
                                                                    (Patch A B) _ _ q16 q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage (Type 1) Type) q29 :) :); (Transfer.discharge _ _ (Patch I A) _ _ q8 q31 :) :);
                                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q34 :)
                                                                  exact Transfer.doneClose _ _ q36))

theorem raise_trans (e : Patch I A) (f : Patch A B) (p : HPerm I) :
    raise (thenPatch e f) p = raise f (raise e p) := by
  (suffices q0 : ∀ {x7 : Type}, ∀ {x8 : Type}, ∀ (x9 : x8 ≃ x8), ∀ {x10 : Type}, ∀ (x11 : x8 ↪ x10), ∀ (x12 : x10 ↪ x7), @Eq (x7 ≃ x7) (Equiv.Perm.viaEmbedding x9 (Function.Embedding.trans x11 x12)) (Equiv.Perm.viaEmbedding
     (Equiv.Perm.viaEmbedding x9 x11) x12) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      have q65 := fun (q30 : ShelfModel.Stage) => have q63 := (fun (q31 : ShelfModel.Sample → Type) (q32 : Rep q30 I q31) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q31 (@Transfer.Prog.models_empty q30) q32 :);
        have q61 := (fun (q33 : ShelfModel.Sample → Type) (q34 : Rep q30 A q33) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q33 q35 q34 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 ↪ ρ.2) _ _ q36 :); have q60 := (fun (q38 : Reidx q30) (q39 : (i : ShelfModel.Sample) → q31 (q38.run i) ↪ q33 (q38.run i)) (q40 : Rep q38.stage e q39) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _
        (fun i => q33 (q38.run i)) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx q34 q38) :); have q58 := (fun (q41 : ShelfModel.Sample → Type) (q42 : Rep q38.stage B q41) => have q44 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ B _ q41 q43 q42 :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ↪ ρ.2) _ _ q44 :); have q57 := (fun (q46 : Reidx q38.stage) (q47 : (i : ShelfModel.Sample) → q33 (q38.run (q46.run i)) ↪ q41 (q46.run i))
        (q48 : Rep q46.stage f q47) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q31 (q38.run (q46.run i))) (@Transfer.Prog.models_empty q46.stage) (Rep.reidx (Rep.reidx q32 q38) q46) :);
        have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q33 (q38.run (q46.run i))) q49 (Rep.reidx (Rep.reidx q34 q38) q46) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i => q41
        (q46.run i)) q50 (Rep.reidx q42 q46) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ↪ ρ.1.2) (Patch I A) _ e _ (fun i => q39 (q46.run i)) q51 (@Rep.reidx _ _ _ e q39 q40 q46) :);
        have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ↪ ρ.1.2) (Patch A B) _ f _ q47 q52 q48 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i => q41 (q46.run i)) q49 (Rep.reidx q42 q46) :);
        have q55 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ↪ ρ.2) _ _ q54 :); have q56 := (@Transfer.Prog.fits q46.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 ↪ ρ.1.2)) × (ρ.1.1.2 ↪ ρ.1.2)) (fun ρ =>
        ρ.1.1.1.1.2 ↪ ρ.1.1.2) (fun ρ => Function.Embedding.trans ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 ↪ ρ.1.2)) (fun ρ => ρ.1.1.2 ↪ ρ.1.2) (Patch A B) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 ↪ ρ.1.2) (Patch I A) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) A) B) e) f) (Patch I B) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q31 (q38.run (q46.run i))⟩, q33 (q38.run (q46.run i))⟩, q41 (q46.run i)⟩, q39
        (q46.run i)⟩, q47 i⟩) q53 q55 :); (Transfer.doneBase q46.stage _ q56 :) :); (Transfer.discharge _ _ (Patch A B) _ _ q45 q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38.stage (Type 1) Type) q58 :) :);
        (Transfer.discharge _ _ (Patch I A) _ _ q37 q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 (Type 1) Type) q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 (Type 1) Type) q63 :)
      have q96 := fun (q1 : ShelfModel.Stage) => have q94 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 B q2) => have q92 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 I q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ I _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q8 :); have q91 := (fun
        (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → q5 (q10.run i) ≃ q5 (q10.run i)) (q12 : Rep q10.stage p q11) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q10.run i))
        (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q6 q10) :); have q89 := (fun (q13 : ShelfModel.Sample → Type) (q14 : Rep q10.stage A q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q13 q15 q14 :);
        have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ↪ ρ.2) _ _ q16 :); have q88 := (fun (q18 : Reidx q10.stage) (q19 : (i : ShelfModel.Sample) → q5 (q10.run (q18.run i)) ↪ q13 (q18.run i)) (q20 : Rep q18.stage e q19) =>
        have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q13 (q18.run i)) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx q14 q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i =>
        q2 (q10.run (q18.run i))) q21 (Rep.reidx (Rep.reidx q3 q10) q18) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ↪ ρ.2) _ _ q22 :); have q87 := (fun (q24 : Reidx q18.stage) (q25 : (i : ShelfModel.Sample) → q13 (q18.run
        (q24.run i)) ↪ q2 (q10.run (q18.run (q24.run i)))) (q26 : Rep q24.stage f q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q10.run (q18.run (q24.run i))))
        (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q18) q24) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i => q2 (q10.run (q18.run (q24.run i)))) q27 (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q10) q18) q24) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm I) _ p _ (fun i => q11 (q18.run (q24.run i))) q28 (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p q11 q12 q18) q24) :);
        have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q13 (q18.run (q24.run i))) q27 (Rep.reidx (Rep.reidx q14 q18) q24) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i => q2
        (q10.run (q18.run (q24.run i)))) q66 (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q18) q24) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ↪ ρ.1.2) (Patch I A) _ e _ (fun i => q19 (q24.run i)) q67 (Rep.reidx q20 q24) :);
        have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ↪ ρ.1.2) (Patch A B) _ f _ q25 q68 q26 :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q65) _ q69 :);
        have q71 := (@Transfer.Prog.models_push q24.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.1.2 ↪ ρ.1.2) (Patch I B) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        ρ.1.2 ≃ ρ.1.2) (HPerm I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) B) p) (thenPatch e f) (fun i => ⟨⟨⟨PUnit.unit, q5 (q10.run (q18.run
        (q24.run i)))⟩, q2 (q10.run (q18.run (q24.run i)))⟩, q11 (q18.run (q24.run i))⟩) (fun i => Function.Embedding.trans (q19 (q24.run i)) (q25 i)) q29 q70 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (@raise._proof_1 I B
        (thenPatch e f) p) _ q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm I) _ p _ (fun i => q11 (q18.run (q24.run i))) q66 (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p q11 q12 q18) q24) :);
        have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ↪ ρ.1.2) (Patch I A) _ e _ (fun i => q19 (q24.run i)) q73 (Rep.reidx q20 q24) :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (@raise._proof_1 I A e p) _ q74 :);
        have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q13 (q18.run (q24.run i))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx q14 q18) q24) :); have q77 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ B _ (fun i => q2 (q10.run (q18.run (q24.run i)))) q76 (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q18) q24) :); have q78 := (@Transfer.Prog.models_push q24.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        ρ.1.2 ≃ ρ.1.2) (HPerm A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) B) (raise e p) (fun i => ⟨⟨PUnit.unit, q13 (q18.run (q24.run i))⟩, q2
        (q10.run (q18.run (q24.run i)))⟩) (fun i => Equiv.Perm.viaEmbedding (q11 (q18.run (q24.run i))) (q19 (q24.run i))) q77 q75 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ↪ ρ.1.2) (Patch A B) _ f _ q25 q78 q26 :);
        have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (@raise._proof_1 A B f (raise e p)) _ q79 :); have q81 := (Transfer.tr_eq _ _ (raise (thenPatch e f) p) (raise f (raise e p)) _ _ q72 q80 :);
        have q85 : (∀ (q82 : ShelfModel.Sample), Equiv.Perm.viaEmbedding (q11 (q18.run (q24.run q82))) (Function.Embedding.trans (q19 (q24.run q82)) (q25 q82)) = Equiv.Perm.viaEmbedding (Equiv.Perm.viaEmbedding (q11 (q18.run (q24.run q82)))
          (q19 (q24.run q82))) (q25 q82)) := (fun (q82 : ShelfModel.Sample) => let q83 := (q18.run (q24.run q82) :); (@q0 (q2 (q10.run q83)) (q5 (q10.run q83)) (q11 q83) (q13 q83) (q19 (q24.run q82)) (q25 q82) :) :);
        (Transfer.doneBase q24.stage _ (Transfer.finish _ _ q81 q85) :) :); (Transfer.discharge _ _ (Patch A B) _ _ q23 q87 :) :); (Transfer.discharge _ _ (Patch I A) _ _ q17 q88 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q10.stage (Type 1) Type) q89 :) :); (Transfer.discharge _ _ (HPerm I) _ _ q9 q91 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q92 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q94 :)
      exact Transfer.doneClose _ _ q96); clear I A B raise_trans e f p; intro B I p A e f); ext x
  by_cases h : x ∈ Set.range f
  · obtain ⟨x,rfl⟩ := h
    rw [Equiv.Perm.viaEmbedding_apply]
    by_cases k : x ∈ Set.range e
    · obtain ⟨x,rfl⟩ := k
      rw [Equiv.Perm.viaEmbedding_apply]
      exact Equiv.Perm.viaEmbedding_apply p (e.trans f) x
    rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ k]
    exact Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ (by rintro ⟨u,w⟩; exact k ⟨u,f.injective w⟩)
  rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ h]
  exact Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ (by rintro ⟨u,w⟩; exact h ⟨e u,w⟩)

def pointPatch : Patch Pairing Dot :=
  @Transfer.Prog.read (@Subtype ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) (delta% ρ.2))) (fun ρ => Bool × Fin (delta% (delta% (delta% ρ.1).1).2) ↪ Fin
    (delta% (delta% ρ.1).2) × Bool × Fin (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => { toFun := fun x => (⟨0, ((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       have q1 := @Subtype.property ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => 0 < ρ.2) hpb0
       exact first._proof_1 (⟨⟨PUnit.unit, hpb0.val.snd⟩, q1⟩)))) : ∀ (ρ : @Subtype ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) (delta% ρ.2))), @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) ((delta% (delta% (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) (delta% ρ.2)) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (delta% (delta% ρ.1).2)) ρ.2).1).2))) ρ⟩, x), inj' := ((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       have q4 := @Subtype.property ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => 0 < ρ.2) hpb0
       have q5 := first._proof_1 (⟨⟨PUnit.unit, hpb0.val.snd⟩, q4⟩)
       let q6 : (Fin hpb0.val.snd) := ⟨0, q5⟩
       exact fun (q1 : Bool × Fin hpb0.val.fst.snd) (q2 : Bool × Fin hpb0.val.fst.snd) (q3 : (q6, q1) = (q6, q2)) => And.right
         (Prod.mk.inj q3)))) : ∀ (ρ : @Subtype ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) (delta% ρ.2))), ∀ (x5 : Bool × Fin (delta% (delta% (delta% ρ.1).1).2)), ∀ (x6 : Bool × Fin (delta% (delta% (delta% ρ.1).1).2)), (@Eq (Fin (delta% (delta% ρ.1).2) × Bool × Fin (delta% (delta% (delta% ρ.1).1).2)) ((fun x => (⟨0, first._proof_1 ⟨⟨PUnit.unit, (delta% (delta% ρ.1).2)⟩, ρ.2⟩⟩, x)) x5) ((fun x => (⟨0, first._proof_1 ⟨⟨PUnit.unit, (delta% (delta% ρ.1).2)⟩, ρ.2⟩⟩, x)) x6)) → x5 = x6) ρ }) (@Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) (delta% ρ.2)) (0 < repeats) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 506000000)) (QN 509700000)) (by
      (set_option backward.isDefEq.respectTransparency false in
       exact id reps))) (Patch Pairing Dot) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q25 := id reps
       have q32 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q30 := (fun (q2 : ShelfModel.Sample → ℕ)
         (q3 : Rep q1 (QN 509700000) q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :); have q29 := (fun (q7 : Reidx q1)
         (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q7.stage)
         (@Transfer.tr_std q7.stage Type Bool) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Block _ (fun i => Fin (q2 (q7.run i))) (@Transfer.Prog.models_empty q7.stage)
         (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7))) :); have q27 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q7.stage
         (QN 506000000) q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 506000000) _ q9 (@Transfer.Prog.models_empty q7.stage) q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
         (QN 509700000) _ (fun i => q2 (q7.run i)) q11 (Rep.reidx q3 q7) :); have q13 := (@Transfer.Prog.models_assumeProof q7.stage ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => 0 < ρ.2) _ (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
         (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 506000000)) (QN 509700000)) (id reps) (fun i => ⟨⟨PUnit.unit, q9 i⟩, q2 (q7.run i)⟩) q8 q12 :); have q15 := (Transfer.Prog.models_push _
         (fun ρ => ℕ) (fixed ℕ) _ N _ q9 (@Transfer.Prog.models_empty q7.stage) q10 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ Bank _ (fun i => Fin (q9 i)) q14 q16 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ Pairing _ (fun i => Bool × Fin (q9 i)) (@Transfer.Prog.models_empty q7.stage) q18 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Pairing _ (fun i => Bool × Fin
         (q9 i)) q20 q18 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Dot _ (fun i => Fin (q2 (q7.run i)) × Bool × Fin
         (q9 i)) q19 q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ↪ ρ.2) _ _ q23 :); have q26 := (@Transfer.Prog.fits q7.stage ({ ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }) (fun ρ =>
         Bool × Fin ρ.1.1.2 ↪ Fin ρ.1.2 × Bool × Fin ρ.1.1.2) (fun ρ => { toFun := fun x => (⟨0, first._proof_1 ⟨⟨PUnit.unit, ρ.1.2⟩, ρ.2⟩⟩, x), inj' := fun x x_1 e => (Prod.mk.inj e).right }) (Transfer.Prog.assumeProof
         ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => 0 < ρ.2) (0 < repeats) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 506000000))
         (QN 509700000)) q25) (Patch Pairing Dot) (fun i => ⟨⟨⟨PUnit.unit, q9 i⟩, q2 (q7.run i)⟩, q8 i⟩) q13 q24 :); (Transfer.doneBase q7.stage _ q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℕ) q27 :) :);
         (Transfer.dischargeProof _ _ _ (id reps) _ q6 q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q30 :)
       exact Transfer.doneClose _ _ q32))

/-- Replica seats live in first block. -/
def place (k : Seats I) : FieldPatch J I Dot :=
  thenPatch (thenPatch k active) pointPatch

theorem place_slot (k : Seats I) (j i) :
    slotAt (place k) j i = dot (ipair live (k (ipair j i))) := by (suffices q0 : ∀ (capture : ℕ), ∀ (x6 : ℕ), ∀ {x7 : Type}, ∀ (x8 : ℕ), ∀ (x9 : Fin x8 × x7 ↪ Fin x6), ∀ (x10 : @LT.lt ℕ _ (@OfNat.ofNat ℕ
                                                                     (nat_lit 0) Zero.toOfNat0) capture), ∀ (x11 : Fin x8), ∀ (x12 : x7), ∀ (x13 : @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) capture), @Eq
                                                                     (Fin capture × Bool × Fin x6) (@DFunLike.coe (x7 ↪ Fin capture × Bool × Fin x6) x7 (fun x => Fin capture × Bool × Fin x6) _ (Local.row (Function.Embedding.trans
                                                                     (Function.Embedding.trans x9 { toFun := fun i => (false, i), inj' := active._proof_3
                                                                                                      ⟨PUnit.unit, x6⟩ }) { toFun := fun x => (⟨0, pointPatch._proof_1 ⟨⟨⟨PUnit.unit, x6⟩, capture⟩, x10⟩⟩, x), inj' := pointPatch._proof_7
                                                                                                                              ⟨⟨⟨PUnit.unit, x6⟩, capture⟩, x10⟩ }) x11) x12) (⟨0, first._proof_1
                                                                     ⟨⟨PUnit.unit, capture⟩, x13⟩⟩, false, DFunLike.coe x9 (x11, x12)) from (by
                                                                      set_option backward.isDefEq.respectTransparency false in
                                                                      let q8 := GermKit.U.standard Type
                                                                      let q16 := ProdObj (HFin J) I
                                                                      have q44 := @Patch.eval._proof_1 I Dot (slotAt (place k) j) i
                                                                      let q68 := Patch q16 Pairing
                                                                      let q77 := Patch Pairing Dot
                                                                      have q94 := fun (q57 : ShelfModel.Stage) => have q92 := (fun (q58 : ShelfModel.Sample → Type) (q59 : Rep q57 q16 q58) => have q62 := (Transfer.Prog.models_push _
                                                                        (fun ρ => Type) q8 _ q16 _ q58 (@Transfer.Prog.models_empty q57) q59 :); have q90 := (fun (q60 : ShelfModel.Sample → Type) (q61 : Rep q57 Pairing q60) =>
                                                                        have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Pairing _ q60 q62 q61 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ↪ ρ.2) _ _ q63 :);
                                                                        have q89 := (fun (q65 : Reidx q57) (q66 : (i : ShelfModel.Sample) → q58 (q65.run i) ↪ q60 (q65.run i)) (q67 : Rep q65.stage (thenPatch k active) q66) =>
                                                                        have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Pairing _ (fun i => q60 (q65.run i)) (@Transfer.Prog.models_empty q65.stage) (Rep.reidx q61 q65) :);
                                                                        have q87 := (fun (q69 : ShelfModel.Sample → Type) (q70 : Rep q65.stage Dot q69) => have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Dot _ q69 q71 q70 :);
                                                                        have q73 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ↪ ρ.2) _ _ q72 :); have q86 := (fun (q74 : Reidx q65.stage) (q75 : (i : ShelfModel.Sample) → q60 (q65.run
                                                                        (q74.run i)) ↪ q69 (q74.run i)) (q76 : Rep q74.stage pointPatch q75) => have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q16 _ (fun i => q58 (q65.run
                                                                        (q74.run i))) (@Transfer.Prog.models_empty q74.stage) (Rep.reidx (Rep.reidx q59 q65) q74) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Pairing _
                                                                        (fun i => q60 (q65.run (q74.run i))) q78 (Rep.reidx (Rep.reidx q61 q65) q74) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Dot _ (fun i => q69
                                                                        (q74.run i)) q79 (Rep.reidx q70 q74) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ↪ ρ.1.2) q68 _ (thenPatch k active) _ (fun i => q66 (q74.run i)) q80
                                                                        (@Rep.reidx _ q68 _ _ q66 q67 q74) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ↪ ρ.1.2) q77 _ pointPatch _ q75 q81 q76 :);
                                                                        have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Dot _ (fun i => q69 (q74.run i)) q78 (Rep.reidx q70 q74) :); have q84 := (Transfer.Prog.rep_readType _
                                                                        (fun ρ => ρ.1.2 ↪ ρ.2) _ _ q83 :); have q85 := (@Transfer.Prog.fits q74.stage
                                                                        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 ↪ ρ.1.2)) × (ρ.1.1.2 ↪ ρ.1.2)) (fun ρ => ρ.1.1.1.1.2 ↪ ρ.1.1.2) (fun ρ =>
                                                                        Function.Embedding.trans ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 ↪ ρ.1.2)) (fun ρ => ρ.1.1.2 ↪ ρ.1.2) q77
                                                                        (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 ↪ ρ.1.2) q68 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
                                                                        (fun ρ => Type) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                        Type) q8 Transfer.Prog.empty q16) Pairing) Dot) (thenPatch k active)) pointPatch) (Patch q16 Dot) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q58 (q65.run (q74.run i))⟩, q60 (q65.run
                                                                        (q74.run i))⟩, q69 (q74.run i)⟩, q66 (q74.run i)⟩, q75 i⟩) q82 q84 :); (Transfer.doneBase q74.stage _ q85 :) :); (Transfer.discharge _ _ q77 _ _ q73 q86 :) :);
                                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65.stage (Type 1) Type) q87 :) :); (Transfer.discharge _ _ q68 _ _ q64 q89 :) :);
                                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q57 (Type 1) Type) q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q57 (Type 1) Type) q92 :)
                                                                      let q114 := Patch q16 Bank
                                                                      have q140 := fun (q103 : ShelfModel.Stage) => have q138 := (fun (q104 : ShelfModel.Sample → Type) (q105 : Rep q103 q16 q104) => have q108 := (Transfer.Prog.models_push _
                                                                        (fun ρ => Type) q8 _ q16 _ q104 (@Transfer.Prog.models_empty q103) q105 :); have q136 := (fun (q106 : ShelfModel.Sample → Type) (q107 : Rep q103 Bank q106) =>
                                                                        have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bank _ q106 q108 q107 :); have q110 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ↪ ρ.2) _ _ q109 :);
                                                                        have q135 := (fun (q111 : Reidx q103) (q112 : (i : ShelfModel.Sample) → q104 (q111.run i) ↪ q106 (q111.run i)) (q113 : Rep q111.stage k q112) =>
                                                                        have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bank _ (fun i => q106 (q111.run i)) (@Transfer.Prog.models_empty q111.stage) (Rep.reidx q107 q111) :);
                                                                        have q133 := (fun (q115 : ShelfModel.Sample → Type) (q116 : Rep q111.stage Pairing q115) => have q118 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                        Type) q8 _ Pairing _ q115 q117 q116 :); have q119 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ↪ ρ.2) _ _ q118 :); have q131 := (fun (q120 : Reidx q111.stage)
                                                                        (q121 : (i : ShelfModel.Sample) → q106 (q111.run (q120.run i)) ↪ q115 (q120.run i)) (q122 : Rep q120.stage active q121) => have q123 := (Transfer.Prog.models_push _
                                                                        (fun ρ => Type) q8 _ q16 _ (fun i => q104 (q111.run (q120.run i))) (@Transfer.Prog.models_empty q120.stage) (Rep.reidx (Rep.reidx q105 q111) q120) :);
                                                                        have q124 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bank _ (fun i => q106 (q111.run (q120.run i))) q123 (Rep.reidx (Rep.reidx q107 q111) q120) :);
                                                                        have q125 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Pairing _ (fun i => q115 (q120.run i)) q124 (Rep.reidx q116 q120) :);
                                                                        have q126 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ↪ ρ.1.2) q114 _ k _ (fun i => q112 (q120.run i)) q125 (@Rep.reidx _ q114 _ k q112 q113 q120) :);
                                                                        have q127 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ↪ ρ.1.2) (Patch Bank Pairing) _ active _ q121 q126 q122 :); have q128 := (Transfer.Prog.models_push _
                                                                        (fun ρ => Type) q8 _ Pairing _ (fun i => q115 (q120.run i)) q123 (Rep.reidx q116 q120) :); have q129 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                        ρ.1.2 ↪ ρ.2) _ _ q128 :); have q130 := (@Transfer.Prog.fits q120.stage
                                                                        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 ↪ ρ.1.2)) × (ρ.1.1.2 ↪ ρ.1.2)) (fun ρ => ρ.1.1.1.1.2 ↪ ρ.1.1.2) (fun ρ =>
                                                                        Function.Embedding.trans ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 ↪ ρ.1.2)) (fun ρ => ρ.1.1.2 ↪ ρ.1.2)
                                                                        (Patch Bank Pairing) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 ↪ ρ.1.2) q114 (Transfer.Prog.push
                                                                        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                        Type) q8 Transfer.Prog.empty q16) Bank) Pairing) k) active) q68 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q104 (q111.run (q120.run i))⟩, q106 (q111.run (q120.run i))⟩, q115
                                                                        (q120.run i)⟩, q112 (q120.run i)⟩, q121 i⟩) q127 q129 :); (Transfer.doneBase q120.stage _ q130 :) :); (Transfer.discharge _ _ (Patch Bank Pairing) _ _ q119 q131 :) :);
                                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q111.stage (Type 1) Type) q133 :) :); (Transfer.discharge _ _ q114 _ _ q110 q135 :) :);
                                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q103 (Type 1) Type) q136 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q103 (Type 1) Type) q138 :)
                                                                      let q159 := Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 506000000))
                                                                        (QN 509700000)
                                                                      have q174 := id reps
                                                                      have q182 := fun (q149 : ShelfModel.Stage) => have q152 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q149)
                                                                        (@Transfer.tr_std q149 ℕ 0) :); have q180 := (fun (q150 : ShelfModel.Sample → ℕ) (q151 : Rep q149 (QN 509700000) q150) => have q153 := (Transfer.Prog.models_push _
                                                                        (fun ρ => ℕ) (fixed ℕ) _ repeats _ q150 q152 q151 :); have q154 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q153 :); have q178 := (fun
                                                                        (q155 : Reidx q149) (q156 : ∀ (i : ShelfModel.Sample), 0 < q150 (q155.run i)) => have q163 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bit _ (fun i => Bool)
                                                                        (@Transfer.Prog.models_empty q155.stage) (@Transfer.tr_std q155.stage Type Bool) :); have q169 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Block _ (fun i =>
                                                                        Fin (q150 (q155.run i))) (@Transfer.Prog.models_empty q155.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                                        (@Transfer.Prog.models_empty q155.stage) (Rep.reidx q151 q155))) :); have q176 := (fun (q157 : ShelfModel.Sample → ℕ) (q158 : Rep q155.stage (QN 506000000) q157) =>
                                                                        have q160 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 506000000) _ q157 (@Transfer.Prog.models_empty q155.stage) q158 :);
                                                                        have q161 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 509700000) _ (fun i => q150 (q155.run i)) q160 (Rep.reidx q151 q155) :);
                                                                        have q162 := (@Transfer.Prog.models_assumeProof q155.stage ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => 0 < ρ.2) _ q159 (id reps) (fun i => ⟨⟨PUnit.unit, q157 i⟩, q150
                                                                        (q155.run i)⟩) q156 q161 :); have q164 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q157 (@Transfer.Prog.models_empty q155.stage) q158 :);
                                                                        have q165 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q164 :); have q166 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bank _ (fun i => Fin
                                                                        (q157 i)) q163 q165 :); have q167 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q166 :); have q168 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                        Type) q8 _ Pairing _ (fun i => Bool × Fin (q157 i)) (@Transfer.Prog.models_empty q155.stage) q167 :); have q170 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                        Type) q8 _ Pairing _ (fun i => Bool × Fin (q157 i)) q169 q167 :); have q171 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q170 :);
                                                                        have q172 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Dot _ (fun i => Fin (q150 (q155.run i)) × Bool × Fin (q157 i)) q168 q171 :);
                                                                        have q173 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ↪ ρ.2) _ _ q172 :); have q175 := (@Transfer.Prog.fits q155.stage
                                                                        ({ ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }) (fun ρ => Bool × Fin ρ.1.1.2 ↪ Fin ρ.1.2 × Bool × Fin ρ.1.1.2) (fun ρ =>
                                                                        { toFun := fun x => (⟨0, first._proof_1 ⟨⟨PUnit.unit, ρ.1.2⟩, ρ.2⟩⟩, x), inj' := fun x x_1 e => (Prod.mk.inj e).right }) (Transfer.Prog.assumeProof
                                                                        ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => 0 < ρ.2) (0 < repeats) q159 q174) q77 (fun i => ⟨⟨⟨PUnit.unit, q157 i⟩, q150 (q155.run i)⟩, q156 i⟩) q162 q173 :);
                                                                        (Transfer.doneBase q155.stage _ q175 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q155.stage Type ℕ) q176 :) :); (Transfer.dischargeProof _ _ _
                                                                        (id reps) _ q154 q178 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q149 Type ℕ) q180 :)
                                                                      let q194 := ipair live (Patch.eval k (ipair j i))
                                                                      have q198 := @ipair._proof_1 Bit Bank live (Patch.eval k (ipair j i))
                                                                      have q232 := fun (q1 : ShelfModel.Stage) => have q230 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 509700000) q2) => have q228 := (fun
                                                                        (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (QN 506000000) q4) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q4
                                                                        (@Transfer.Prog.models_empty q1) q5 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q18 :); have q226 := (fun (q6 : ShelfModel.Sample → Type)
                                                                        (q7 : Rep q1 I q6) => have q224 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q1 (QN 505000000) q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                        (fixed ℕ) _ J _ q9 (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q11 :);
                                                                        have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (HFin J) _ (fun i => Fin (q9 i)) (@Transfer.Prog.models_empty q1) q12 :);
                                                                        have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ I _ q6 q13 q7 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q14 :);
                                                                        have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q16 _ (fun i => Fin (q9 i) × q6 i) (@Transfer.Prog.models_empty q1) q15 :);
                                                                        have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bank _ (fun i => Fin (q4 i)) q17 q19 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                        ρ.1.2 ↪ ρ.2) _ _ q20 :); have q223 := (fun (q22 : Reidx q1) (q23 : (i : ShelfModel.Sample) → Fin (q9 (q22.run i)) × q6 (q22.run i) ↪ Fin (q4 (q22.run i)))
                                                                        (q24 : Rep q22.stage k q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q22.stage)
                                                                        (@Transfer.tr_std q22.stage ℕ 0) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ (fun i => q2 (q22.run i)) q25 (Rep.reidx q3 q22) :);
                                                                        have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q26 :); have q221 := (fun (q28 : Reidx q22.stage) (q29 : ∀ (i : ShelfModel.Sample), 0 < q2 (q22.run
                                                                        (q28.run i))) => have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ J _ (fun i => q9 (q22.run (q28.run i))) (@Transfer.Prog.models_empty q28.stage)
                                                                        (Rep.reidx (Rep.reidx q10 q22) q28) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q30 :); have q220 := (fun (q32 : Reidx q28.stage)
                                                                        (q33 : (i : ShelfModel.Sample) → Fin (q9 (q22.run (q28.run (q32.run i))))) (q34 : Rep q32.stage j q33) => have q218 := (fun (q35 : Reidx q32.stage)
                                                                        (q36 : (i : ShelfModel.Sample) → q6 (q22.run (q28.run (q32.run (q35.run i))))) (q37 : Rep q35.stage i q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                        (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q35.stage) (@Transfer.tr_std q35.stage ℕ 0) :); have q39 := (Rep.reidx (Rep.reidx (Rep.reidx
                                                                        (Rep.reidx q3 q22) q28) q32) q35 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ (fun i => q2 (q22.run (q28.run (q32.run
                                                                        (q35.run i))))) q38 q39 :); have q41 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q40 :); have q47 := (Rep.reidx (Rep.reidx (Rep.reidx
                                                                        (Rep.reidx q5 q22) q28) q32) q35 :); have q216 := (fun (q42 : Reidx q35.stage) (q43 : ∀ (i : ShelfModel.Sample), 0 < q2 (q22.run (q28.run (q32.run (q35.run
                                                                        (q42.run i)))))) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Block _ (fun i => Fin (q2 (q22.run (q28.run (q32.run (q35.run (q42.run i)))))))
                                                                        (@Transfer.Prog.models_empty q42.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                                        (@Transfer.Prog.models_empty q42.stage) (@Rep.reidx _ _ _ _ _ q39 q42))) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bit _ (fun i => Bool)
                                                                        (@Transfer.Prog.models_empty q42.stage) (@Transfer.tr_std q42.stage Type Bool) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q4
                                                                        (q22.run (q28.run (q32.run (q35.run (q42.run i)))))) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx q47 q42) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                        Fin ρ.2) _ _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bank _ (fun i => Fin (q4 (q22.run (q28.run (q32.run (q35.run
                                                                        (q42.run i))))))) q46 q49 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                        Type) q8 _ Pairing _ (fun i => Bool × Fin (q4 (q22.run (q28.run (q32.run (q35.run (q42.run i))))))) q45 q51 :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                        ρ.1.2 × ρ.2) _ _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ I _ (fun i => q6 (q22.run (q28.run (q32.run (q35.run (q42.run i))))))
                                                                        (@Transfer.Prog.models_empty q42.stage) (@Rep.reidx _ q8 _ I _ (@Rep.reidx _ q8 _ I _ (Rep.reidx (Rep.reidx (Rep.reidx q7 q22) q28) q32) q35) q42) :);
                                                                        have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Dot _ (fun i => Fin (q2 (q22.run (q28.run (q32.run (q35.run (q42.run i)))))) × Bool × Fin (q4 (q22.run
                                                                        (q28.run (q32.run (q35.run (q42.run i))))))) q54 q53 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ J _ (fun i => q9 (q22.run (q28.run (q32.run
                                                                        (q35.run (q42.run i)))))) q55 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q10 q22) q28) q32) q35) q42) :);
                                                                        have q95 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ J _ (fun i => q9 (q22.run (q28.run (q32.run (q35.run (q42.run i))))))
                                                                        (@Transfer.Prog.models_empty q42.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q10 q22) q28) q32) q35) q42) :);
                                                                        have q96 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (HFin J) _ (fun i => Fin (q9
                                                                        (q22.run (q28.run (q32.run (q35.run (q42.run i))))))) (@Transfer.Prog.models_empty q42.stage) q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ I _
                                                                        (fun i => q6 (q22.run (q28.run (q32.run (q35.run (q42.run i)))))) q97 (@Rep.reidx _ q8 _ I _ (@Rep.reidx _ q8 _ I _ (Rep.reidx (Rep.reidx
                                                                        (Rep.reidx q7 q22) q28) q32) q35) q42) :); have q99 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q98 :); have q100 := (Transfer.Prog.models_push _
                                                                        (fun ρ => Type) q8 _ q16 _ (fun i => Fin (q9 (q22.run (q28.run (q32.run (q35.run (q42.run i)))))) × q6 (q22.run (q28.run (q32.run (q35.run (q42.run i))))))
                                                                        (@Transfer.Prog.models_empty q42.stage) q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Pairing _ (fun i => Bool × Fin (q4 (q22.run (q28.run
                                                                        (q32.run (q35.run (q42.run i))))))) q100 q51 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Dot _ (fun i => Fin (q2 (q22.run (q28.run (q32.run
                                                                        (q35.run (q42.run i)))))) × Bool × Fin (q4 (q22.run (q28.run (q32.run (q35.run (q42.run i))))))) q101 q53 :); have q141 := (Rep.reidx (@Rep.reidx _ _ _ k _
                                                                        (@Rep.reidx _ _ _ k _ (@Rep.reidx _ _ _ k q23 q24 q28) q32) q35) q42 :); have q142 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bank _ (fun i => Fin (q4
                                                                        (q22.run (q28.run (q32.run (q35.run (q42.run i))))))) q100 q49 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Pairing _ (fun i => Bool × Fin (q4
                                                                        (q22.run (q28.run (q32.run (q35.run (q42.run i))))))) q142 q51 :); have q144 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ↪ ρ.1.2) q114 _ k _ (fun i => q23
                                                                        (q28.run (q32.run (q35.run (q42.run i))))) q143 q141 :); have q145 := (Transfer.Prog.rep_read _ _ _ _ _ active._proof_2 _ (@Transfer.Prog.models_push _
                                                                        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q42.stage) (Rep.reidx q47 q42)) :); have q146 := (@Transfer.Prog.models_push q42.stage
                                                                        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 ↪ ρ.1.2)) (fun ρ => ρ.1.1.2 ↪ ρ.1.2) (Patch Bank Pairing) (Transfer.Prog.push
                                                                        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 ↪ ρ.1.2) q114 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q8
                                                                        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q16) Bank) Pairing) k) active
                                                                        (fun i => ⟨⟨⟨⟨PUnit.unit, Fin (q9 (q22.run (q28.run (q32.run (q35.run (q42.run i)))))) × q6 (q22.run (q28.run (q32.run (q35.run (q42.run i)))))⟩, Fin (q4 (q22.run
                                                                        (q28.run (q32.run (q35.run (q42.run i))))))⟩, Bool × Fin (q4 (q22.run (q28.run (q32.run (q35.run (q42.run i))))))⟩, q23 (q28.run (q32.run (q35.run (q42.run i))))⟩)
                                                                        (fun i => { toFun := fun i_1 => (false, i_1), inj' := active._proof_3 ⟨PUnit.unit, q4 (q22.run (q28.run (q32.run (q35.run (q42.run i)))))⟩ }) q144 q145 :);
                                                                        have q147 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q140) _ q146 :); have q148 := (@Transfer.Prog.models_push q42.stage
                                                                        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 ↪ ρ.1.2) q68 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q8
                                                                        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q16) Pairing) Dot)
                                                                        (thenPatch k active) (fun i => ⟨⟨⟨PUnit.unit, Fin (q9 (q22.run (q28.run (q32.run (q35.run (q42.run i)))))) × q6 (q22.run (q28.run (q32.run (q35.run
                                                                        (q42.run i)))))⟩, Bool × Fin (q4 (q22.run (q28.run (q32.run (q35.run (q42.run i))))))⟩, Fin (q2 (q22.run (q28.run (q32.run (q35.run (q42.run i)))))) × Bool × Fin (q4
                                                                        (q22.run (q28.run (q32.run (q35.run (q42.run i))))))⟩) (fun i => Function.Embedding.trans (q23 (q28.run (q32.run (q35.run
                                                                        (q42.run i))))) { toFun := fun i_1 => (false, i_1), inj' := active._proof_3 ⟨PUnit.unit, q4 (q22.run (q28.run (q32.run (q35.run (q42.run i)))))⟩ }) q102 q147 :);
                                                                        have q184 := (fun (q183 : ShelfModel.Sample) => q29 (q32.run (q35.run (q42.run q183))) :); have q185 := (@Transfer.Prog.models_assumeProof q42.stage
                                                                        ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => 0 < ρ.2) _ q159 q174 (fun i => ⟨⟨PUnit.unit, q4 (q22.run (q28.run (q32.run (q35.run (q42.run i)))))⟩, q2 (q22.run (q28.run
                                                                        (q32.run (q35.run (q42.run i)))))⟩) q184 (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                                        (@Transfer.Prog.models_empty q42.stage) (Rep.reidx q47 q42)) (@Rep.reidx _ _ _ _ _ q39 q42)) :); have q186 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                        (Transfer.doneClose _ _ q182) _ q185 :); have q187 := (@Transfer.Prog.models_push q42.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 ↪ ρ.1.2))
                                                                        (fun ρ => ρ.1.1.2 ↪ ρ.1.2) q77 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 ↪ ρ.1.2) q68 (Transfer.Prog.push
                                                                        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                        Type) q8 Transfer.Prog.empty q16) Pairing) Dot) (thenPatch k active)) pointPatch (fun i => ⟨⟨⟨⟨PUnit.unit, Fin (q9 (q22.run (q28.run (q32.run (q35.run
                                                                        (q42.run i)))))) × q6 (q22.run (q28.run (q32.run (q35.run (q42.run i)))))⟩, Bool × Fin (q4 (q22.run (q28.run (q32.run (q35.run (q42.run i))))))⟩, Fin (q2 (q22.run
                                                                        (q28.run (q32.run (q35.run (q42.run i)))))) × Bool × Fin (q4 (q22.run (q28.run (q32.run (q35.run (q42.run i))))))⟩, Function.Embedding.trans (q23 (q28.run (q32.run
                                                                        (q35.run (q42.run i))))) { toFun := fun i_1 => (false, i_1), inj' := active._proof_3 ⟨PUnit.unit, q4 (q22.run (q28.run (q32.run (q35.run (q42.run i)))))⟩ }⟩) (fun
                                                                        (x89 : ShelfModel.Sample) => @Function.Embedding.mk (Bool × Fin (q4 (q22.run (q28.run (q32.run (q35.run (q42.run x89))))))) (Fin (q2 (q22.run (q28.run (q32.run (q35.run
                                                                        (q42.run x89)))))) × Bool × Fin (q4 (q22.run (q28.run (q32.run (q35.run (q42.run x89))))))) (fun (x : Bool × Fin (q4 (q22.run (q28.run (q32.run (q35.run
                                                                        (q42.run x89))))))) => @Prod.mk (Fin (q2 (q22.run (q28.run (q32.run (q35.run (q42.run x89))))))) (Bool × Fin (q4 (q22.run (q28.run (q32.run (q35.run (q42.run x89)))))))
                                                                        (@Fin.mk (q2 (q22.run (q28.run (q32.run (q35.run (q42.run x89)))))) 0 (@first._proof_1 (@Subtype.mk ((_ : PUnit.{1}) × ℕ) (fun ρ => 0 < ρ.2) (@Sigma.mk (PUnit.{1})
                                                                        (fun ρ => ℕ) PUnit.unit ((@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun
                                                                        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat
                                                                        (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
                                                                        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q4 (@Reidx.run q1 q22 (@Reidx.run
                                                                        (@Reidx.stage q1 q22) q28 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q22) q28) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q28) q32) q35
                                                                        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q28) q32) q35) q42 x89))))))) (q2 (@Reidx.run q1 q22 (@Reidx.run (@Reidx.stage q1 q22) q28
                                                                        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q22) q28) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q28) q32) q35 (@Reidx.run (@Reidx.stage
                                                                        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q28) q32) q35) q42 x89))))))) (q29 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q22) q28) q32 (@Reidx.run (@Reidx.stage
                                                                        (@Reidx.stage (@Reidx.stage q1 q22) q28) q32) q35 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q28) q32) q35) q42 x89))))).1.2))
                                                                        ((@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
                                                                        (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
                                                                        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                                        Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q4 (@Reidx.run q1 q22 (@Reidx.run (@Reidx.stage q1 q22) q28 (@Reidx.run (@Reidx.stage
                                                                        (@Reidx.stage q1 q22) q28) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q28) q32) q35 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
                                                                        (@Reidx.stage q1 q22) q28) q32) q35) q42 x89))))))) (q2 (@Reidx.run q1 q22 (@Reidx.run (@Reidx.stage q1 q22) q28 (@Reidx.run (@Reidx.stage
                                                                        (@Reidx.stage q1 q22) q28) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q28) q32) q35 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
                                                                        (@Reidx.stage q1 q22) q28) q32) q35) q42 x89))))))) (q29 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q22) q28) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage
                                                                        (@Reidx.stage q1 q22) q28) q32) q35 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q28) q32) q35) q42 x89))))).2)))) x) (fun x x_1 e =>
                                                                        (Prod.mk.inj e).right)) q148 q186 :); have q188 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q94) _ q187 :);
                                                                        have q189 := (@Transfer.Prog.models_push q42.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => Fin ρ.2 × ρ.1.1.2 ↪ ρ.1.2) (FieldPatch J I Dot)
                                                                        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8
                                                                        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty I) Dot) J) (place k) (fun i => ⟨⟨⟨PUnit.unit, q6 (q22.run (q28.run (q32.run (q35.run
                                                                        (q42.run i)))))⟩, Fin (q2 (q22.run (q28.run (q32.run (q35.run (q42.run i)))))) × Bool × Fin (q4 (q22.run (q28.run (q32.run (q35.run (q42.run i))))))⟩, q9 (q22.run
                                                                        (q28.run (q32.run (q35.run (q42.run i)))))⟩) (fun (x91 : ShelfModel.Sample) => @Function.Embedding.trans (Fin (q9 (q22.run (q28.run (q32.run (q35.run
                                                                        (q42.run x91)))))) × q6 (q22.run (q28.run (q32.run (q35.run (q42.run x91)))))) (Bool × Fin (q4 (q22.run (q28.run (q32.run (q35.run (q42.run x91))))))) (Fin (q2 (q22.run
                                                                        (q28.run (q32.run (q35.run (q42.run x91)))))) × Bool × Fin (q4 (q22.run (q28.run (q32.run (q35.run (q42.run x91))))))) (Function.Embedding.trans (q23 (q28.run (q32.run
                                                                        (q35.run (q42.run x91))))) { toFun := fun i => (false, i), inj' := active._proof_3 ⟨PUnit.unit, q4 (q22.run (q28.run (q32.run (q35.run (q42.run x91)))))⟩ })
                                                                        (@Function.Embedding.mk (Bool × Fin (q4 (q22.run (q28.run (q32.run (q35.run (q42.run x91))))))) (Fin (q2 (q22.run (q28.run (q32.run (q35.run
                                                                        (q42.run x91)))))) × Bool × Fin (q4 (q22.run (q28.run (q32.run (q35.run (q42.run x91))))))) (fun (x : Bool × Fin (q4 (q22.run (q28.run (q32.run (q35.run
                                                                        (q42.run x91))))))) => @Prod.mk (Fin (q2 (q22.run (q28.run (q32.run (q35.run (q42.run x91))))))) (Bool × Fin (q4 (q22.run (q28.run (q32.run (q35.run (q42.run x91)))))))
                                                                        (@Fin.mk (q2 (q22.run (q28.run (q32.run (q35.run (q42.run x91)))))) 0 (@first._proof_1 (@Subtype.mk ((_ : PUnit.{1}) × ℕ) (fun ρ => 0 < ρ.2) (@Sigma.mk (PUnit.{1})
                                                                        (fun ρ => ℕ) PUnit.unit ((@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun
                                                                        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat
                                                                        (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
                                                                        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q4 (@Reidx.run q1 q22 (@Reidx.run
                                                                        (@Reidx.stage q1 q22) q28 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q22) q28) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q28) q32) q35
                                                                        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q28) q32) q35) q42 x91))))))) (q2 (@Reidx.run q1 q22 (@Reidx.run (@Reidx.stage q1 q22) q28
                                                                        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q22) q28) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q28) q32) q35 (@Reidx.run (@Reidx.stage
                                                                        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q28) q32) q35) q42 x91))))))) (q29 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q22) q28) q32 (@Reidx.run (@Reidx.stage
                                                                        (@Reidx.stage (@Reidx.stage q1 q22) q28) q32) q35 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q28) q32) q35) q42 x91))))).1.2))
                                                                        ((@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
                                                                        (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
                                                                        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                                        Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q4 (@Reidx.run q1 q22 (@Reidx.run (@Reidx.stage q1 q22) q28 (@Reidx.run (@Reidx.stage
                                                                        (@Reidx.stage q1 q22) q28) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q28) q32) q35 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
                                                                        (@Reidx.stage q1 q22) q28) q32) q35) q42 x91))))))) (q2 (@Reidx.run q1 q22 (@Reidx.run (@Reidx.stage q1 q22) q28 (@Reidx.run (@Reidx.stage
                                                                        (@Reidx.stage q1 q22) q28) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q28) q32) q35 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
                                                                        (@Reidx.stage q1 q22) q28) q32) q35) q42 x91))))))) (q29 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q22) q28) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage
                                                                        (@Reidx.stage q1 q22) q28) q32) q35 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q28) q32) q35) q42 x91))))).2)))) x) (fun x x_1 e =>
                                                                        (Prod.mk.inj e).right))) q56 q188 :); have q190 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2) (HFin J) _ j _ (fun i => q33 (q35.run (q42.run i))) q189
                                                                        (@Rep.reidx _ _ _ j _ (@Rep.reidx _ _ _ j q33 q34 q35) q42) :); have q191 := (Transfer.Prog.rep_read _ _ _ _ _ (@slotAt._proof_1 I Dot J (place k) j) _ q190 :);
                                                                        have q192 := (@Transfer.Prog.models_push q42.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ↪ ρ.2) (Patch I Dot) (Transfer.Prog.push
                                                                        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty I) Dot) (slotAt (place k) j) (fun i => ⟨⟨PUnit.unit, q6
                                                                        (q22.run (q28.run (q32.run (q35.run (q42.run i)))))⟩, Fin (q2 (q22.run (q28.run (q32.run (q35.run (q42.run i)))))) × Bool × Fin (q4 (q22.run (q28.run (q32.run (q35.run
                                                                        (q42.run i))))))⟩) (fun (i : ShelfModel.Sample) => Local.row (Function.Embedding.trans (β := Bool × Fin (q4 (q22.run (q28.run (q32.run (q35.run (q42.run i)))))))
                                                                        (Function.Embedding.trans (q23 (q28.run (q32.run (q35.run
                                                                        (q42.run i))))) { toFun := fun (i_1 : Fin (q4 (q22.run (q28.run (q32.run (q35.run (q42.run i))))))) => (false, i_1), inj' := active._proof_3 (Sigma.mk (β := fun
                                                                                            (ρ : PUnit.{1}) => ℕ) PUnit.unit (q4 (q22.run (q28.run (q32.run (q35.run (q42.run i))))))) : Fin (q4 (q22.run (q28.run (q32.run (q35.run
                                                                                            (q42.run i)))))) ↪ Bool × Fin (q4 (q22.run (q28.run (q32.run (q35.run
                                                                        (q42.run i)))))) }) { toFun := fun (x : Bool × Fin (q4 (q22.run (q28.run (q32.run (q35.run (q42.run i))))))) => ((⟨OfNat.ofNat (nat_lit 0), first._proof_1 (⟨Sigma.mk
                                                                                                (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
                                                                                                ℕ) PUnit.unit (q4 (q22.run (q28.run (q32.run (q35.run (q42.run i))))))) (q2 (q22.run (q28.run (q32.run (q35.run (q42.run i)))))), q29 (q32.run
                                                                                                (q35.run (q42.run i)))⟩ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }).1.2, (⟨Sigma.mk (β := fun
                                                                                                (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q4 (q22.run (q28.run (q32.run (q35.run (q42.run i)))))))
                                                                                                (q2 (q22.run (q28.run (q32.run (q35.run (q42.run i)))))), q29 (q32.run (q35.run
                                                                                                (q42.run i)))⟩ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat
                                                                                                                     (nat_lit 0) < ρ.2 }).2⟩ : { ρ : (_ : PUnit.{1}) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 })⟩ : Fin (q2 (q22.run (q28.run
                                                                                                (q32.run (q35.run (q42.run i))))))), x), inj' := fun (x x_1 : Bool × Fin (⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk
                                                                                                (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q4 (q22.run (q28.run (q32.run (q35.run (q42.run i))))))) (q2 (q22.run (q28.run (q32.run (q35.run
                                                                                                (q42.run i)))))), q29 (q32.run (q35.run (q42.run i)))⟩ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }).1.1.2) (e : Eq
                                                                                                (α := Fin (⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q4 (q22.run (q28.run
                                                                                                (q32.run (q35.run (q42.run i))))))) (q2 (q22.run (q28.run (q32.run (q35.run (q42.run i)))))), q29 (q32.run (q35.run
                                                                                                (q42.run i)))⟩ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }).1.2 × Bool × Fin (⟨Sigma.mk (β := fun
                                                                                                (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q4 (q22.run (q28.run (q32.run (q35.run (q42.run i)))))))
                                                                                                (q2 (q22.run (q28.run (q32.run (q35.run (q42.run i)))))), q29 (q32.run (q35.run
                                                                                                (q42.run i)))⟩ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }).1.1.2) (((⟨OfNat.ofNat (nat_lit 0), first._proof_1
                                                                                                (⟨Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun
                                                                                                (ρ : PUnit.{1}) => ℕ) PUnit.unit (q4 (q22.run (q28.run (q32.run (q35.run (q42.run i))))))) (q2 (q22.run (q28.run (q32.run (q35.run
                                                                                                (q42.run i)))))), q29 (q32.run (q35.run (q42.run i)))⟩ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }).1.2, (⟨Sigma.mk
                                                                                                (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q4 (q22.run (q28.run (q32.run (q35.run
                                                                                                (q42.run i))))))) (q2 (q22.run (q28.run (q32.run (q35.run (q42.run i)))))), q29 (q32.run (q35.run
                                                                                                (q42.run i)))⟩ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat
                                                                                                                     (nat_lit 0) < ρ.2 }).2⟩ : { ρ : (_ : PUnit.{1}) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 })⟩ : Fin (⟨Sigma.mk (β := fun
                                                                                                (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q4 (q22.run (q28.run (q32.run (q35.run (q42.run i)))))))
                                                                                                (q2 (q22.run (q28.run (q32.run (q35.run (q42.run i)))))), q29 (q32.run (q35.run
                                                                                                (q42.run i)))⟩ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }).1.2), x) : Fin (⟨Sigma.mk (β := fun
                                                                                                (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q4 (q22.run (q28.run (q32.run (q35.run (q42.run i)))))))
                                                                                                (q2 (q22.run (q28.run (q32.run (q35.run (q42.run i)))))), q29 (q32.run (q35.run
                                                                                                (q42.run i)))⟩ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }).1.2 × Bool × Fin (⟨Sigma.mk (β := fun
                                                                                                (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q4 (q22.run (q28.run (q32.run (q35.run (q42.run i)))))))
                                                                                                (q2 (q22.run (q28.run (q32.run (q35.run (q42.run i)))))), q29 (q32.run (q35.run
                                                                                                (q42.run i)))⟩ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }).1.1.2) (((⟨OfNat.ofNat (nat_lit 0), first._proof_1
                                                                                                (⟨Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun
                                                                                                (ρ : PUnit.{1}) => ℕ) PUnit.unit (q4 (q22.run (q28.run (q32.run (q35.run (q42.run i))))))) (q2 (q22.run (q28.run (q32.run (q35.run
                                                                                                (q42.run i)))))), q29 (q32.run (q35.run (q42.run i)))⟩ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }).1.2, (⟨Sigma.mk
                                                                                                (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q4 (q22.run (q28.run (q32.run (q35.run
                                                                                                (q42.run i))))))) (q2 (q22.run (q28.run (q32.run (q35.run (q42.run i)))))), q29 (q32.run (q35.run
                                                                                                (q42.run i)))⟩ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat
                                                                                                                     (nat_lit 0) < ρ.2 }).2⟩ : { ρ : (_ : PUnit.{1}) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 })⟩ : Fin (⟨Sigma.mk (β := fun
                                                                                                (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q4 (q22.run (q28.run (q32.run (q35.run (q42.run i)))))))
                                                                                                (q2 (q22.run (q28.run (q32.run (q35.run (q42.run i)))))), q29 (q32.run (q35.run
                                                                                                (q42.run i)))⟩ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }).1.2), x_1) : Fin (⟨Sigma.mk (β := fun
                                                                                                (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q4 (q22.run (q28.run (q32.run (q35.run (q42.run i)))))))
                                                                                                (q2 (q22.run (q28.run (q32.run (q35.run (q42.run i)))))), q29 (q32.run (q35.run
                                                                                                (q42.run i)))⟩ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }).1.2 × Bool × Fin (⟨Sigma.mk (β := fun
                                                                                                (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q4 (q22.run (q28.run (q32.run (q35.run (q42.run i)))))))
                                                                                                (q2 (q22.run (q28.run (q32.run (q35.run (q42.run i)))))), q29 (q32.run (q35.run
                                                                                                (q42.run i)))⟩ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }).1.1.2)) => (Prod.mk.inj e).right : Bool × Fin (q4
                                                                                                (q22.run (q28.run (q32.run (q35.run (q42.run i)))))) ↪ Fin (q2 (q22.run (q28.run (q32.run (q35.run (q42.run i)))))) × Bool × Fin (q4 (q22.run
                                                                        (q28.run (q32.run (q35.run (q42.run i)))))) }) (q33 (q35.run (q42.run i)))) q55 q191 :); have q193 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ (fun i =>
                                                                        q36 (q42.run i)) q192 (@Rep.reidx _ I _ i q36 q37 q42) :); have q195 := (@Transfer.Prog.models_assumeProof q42.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => 0 < ρ.2) _
                                                                        (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 509700000)) reps (fun i => ⟨PUnit.unit, q2 (q22.run (q28.run (q32.run (q35.run
                                                                        (q42.run i)))))⟩) q43 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q42.stage) (@Rep.reidx _ _ _ _ _ q39 q42)) :);
                                                                        have q196 := (Transfer.Prog.rep_read _ _ _ _ _ first._proof_3 _ q195 :); have q197 := (@Transfer.Prog.models_push q42.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
                                                                        (fun ρ => ρ.1.2) Block (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                        Type) q8 Transfer.Prog.empty Block) Pairing) first (fun i => ⟨⟨PUnit.unit, Fin (q2 (q22.run (q28.run (q32.run (q35.run (q42.run i))))))⟩, Bool × Fin (q4 (q22.run
                                                                        (q28.run (q32.run (q35.run (q42.run i))))))⟩) (fun i => ⟨0, first._proof_1 ⟨⟨PUnit.unit, q2 (q22.run (q28.run (q32.run (q35.run (q42.run i)))))⟩, q43 i⟩⟩) q52 q196 :);
                                                                        have q199 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (HFin J) _ j _ (fun i => q33 (q35.run (q42.run i))) q98 (@Rep.reidx _ _ _ j _
                                                                        (@Rep.reidx _ _ _ j q33 q34 q35) q42) :); have q200 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ (fun i => q36 (q42.run i)) q199 (Rep.reidx q37 q42) :);
                                                                        have q201 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 (HFin J) I j i) _ q200 :); have q202 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ↪ ρ.2) q114 _ k _
                                                                        (fun i => q23 (q28.run (q32.run (q35.run (q42.run i))))) q142 q141 :); have q203 := (@Transfer.Prog.models_push q42.stage
                                                                        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ↪ ρ.2)) (fun ρ => ρ.1.1.2) q16 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ↪ ρ.2) q114
                                                                        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q16) Bank) k) (ipair j i) (fun i =>
                                                                        ⟨⟨⟨PUnit.unit, Fin (q9 (q22.run (q28.run (q32.run (q35.run (q42.run i)))))) × q6 (q22.run (q28.run (q32.run (q35.run (q42.run i)))))⟩, Fin (q4 (q22.run (q28.run
                                                                        (q32.run (q35.run (q42.run i))))))⟩, q23 (q28.run (q32.run (q35.run (q42.run i))))⟩) (fun i => (q33 (q35.run (q42.run i)), q36 (q42.run i))) q202 q201 :);
                                                                        have q204 := (Transfer.Prog.rep_read _ _ _ _ _ (@Patch.eval._proof_1 q16 Bank k (ipair j i)) _ q203 :); have q205 := (@Transfer.Prog.models_push q42.stage
                                                                        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Bit (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                        Type) q8 Transfer.Prog.empty Bit) Bank) live (fun i => ⟨⟨PUnit.unit, Bool⟩, Fin (q4 (q22.run (q28.run (q32.run (q35.run (q42.run i))))))⟩) (fun i => false) q50
                                                                        (@Transfer.tr_std q42.stage Bool false) :); have q206 := (@Transfer.Prog.models_push q42.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) Bank
                                                                        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Bit (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8
                                                                        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty Bit) Bank) live) (Patch.eval k (ipair j i)) (fun i => ⟨⟨⟨PUnit.unit, Bool⟩, Fin (q4 (q22.run
                                                                        (q28.run (q32.run (q35.run (q42.run i))))))⟩, false⟩) (fun i => DFunLike.coe (q23 (q28.run (q32.run (q35.run (q42.run i))))) (q33 (q35.run (q42.run i)), q36
                                                                        (q42.run i))) q205 q204 :); have q207 := (@Transfer.Prog.models_push q42.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) Pairing
                                                                        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Block (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8
                                                                        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty Block) Pairing) first) q194 (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q22.run (q28.run (q32.run (q35.run
                                                                        (q42.run i))))))⟩, Bool × Fin (q4 (q22.run (q28.run (q32.run (q35.run (q42.run i))))))⟩, ⟨0, first._proof_1 ⟨⟨PUnit.unit, q2 (q22.run (q28.run (q32.run (q35.run
                                                                        (q42.run i)))))⟩, q43 i⟩⟩⟩) (fun i => (false, DFunLike.coe (q23 (q28.run (q32.run (q35.run (q42.run i))))) (q33 (q35.run (q42.run i)), q36 (q42.run i)))) q197
                                                                        (Transfer.Prog.rep_read _ _ _ _ _ q198 _ q206) :); have q208 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 Block Pairing first q194) _ q207 :);
                                                                        have q209 := (Transfer.tr_eq _ _ (Patch.eval (slotAt (place k) j) i) (dot q194) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q44 _ q193) q208 :);
                                                                        have q214 : (∀ (q210 : ShelfModel.Sample), Eq (α := Fin (q2 (q22.run (q28.run (q32.run (q35.run (q42.run q210)))))) × Bool × Fin (q4 (q22.run (q28.run (q32.run (q35.run
                                                                          (q42.run q210))))))) (DFunLike.coe (F := q6 (q22.run (q28.run (q32.run (q35.run (q42.run q210))))) ↪ Fin (q2 (q22.run (q28.run (q32.run (q35.run
                                                                          (q42.run q210)))))) × Bool × Fin (q4 (q22.run (q28.run (q32.run (q35.run (q42.run q210))))))) (β := fun (x : q6 (q22.run (q28.run (q32.run (q35.run
                                                                          (q42.run q210)))))) => Fin (q2 (q22.run (q28.run (q32.run (q35.run (q42.run q210)))))) × Bool × Fin (q4 (q22.run (q28.run (q32.run (q35.run (q42.run q210)))))))
                                                                          (Local.row (n := q9 (q22.run (q28.run (q32.run (q35.run (q42.run q210)))))) (Function.Embedding.trans (β := Bool × Fin (q4 (q22.run (q28.run (q32.run (q35.run
                                                                          (q42.run q210))))))) (Function.Embedding.trans (q23 (q28.run (q32.run (q35.run
                                                                          (q42.run q210))))) { toFun := fun (i : Fin (q4 (q22.run (q28.run (q32.run (q35.run (q42.run q210))))))) => (false, i), inj' := active._proof_3 (Sigma.mk (β := fun
                                                                          (ρ : PUnit.{1}) => ℕ) PUnit.unit (q4 (q22.run (q28.run (q32.run (q35.run
                                                                          (q42.run q210))))))) }) { toFun := fun (x : Bool × Fin (q4 (q22.run (q28.run (q32.run (q35.run (q42.run q210))))))) => (⟨OfNat.ofNat (nat_lit 0), pointPatch._proof_1
                                                                                                      ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q4 (q22.run (q28.run (q32.run
                                                                                                      (q35.run (q42.run q210))))))) (q2 (q22.run (q28.run (q32.run (q35.run (q42.run q210)))))), q29 (q32.run (q35.run
                                                                                                      (q42.run q210)))⟩⟩, x), inj' := pointPatch._proof_7 ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun
                                                                          (ρ : PUnit.{1}) => ℕ) PUnit.unit (q4 (q22.run (q28.run (q32.run (q35.run (q42.run q210))))))) (q2 (q22.run (q28.run (q32.run (q35.run (q42.run q210)))))), q29
                                                                          (q32.run (q35.run (q42.run q210)))⟩ }) (q33 (q35.run (q42.run q210))) : q6 (q22.run (q28.run (q32.run (q35.run (q42.run q210))))) ↪ Fin (q2 (q22.run (q28.run (q32.run
                                                                          (q35.run (q42.run q210)))))) × Bool × Fin (q4 (q22.run (q28.run (q32.run (q35.run (q42.run q210))))))) (q36 (q42.run q210)) : Fin (q2 (q22.run (q28.run (q32.run
                                                                          (q35.run (q42.run q210)))))) × Bool × Fin (q4 (q22.run (q28.run (q32.run (q35.run (q42.run q210))))))) ((⟨OfNat.ofNat (nat_lit 0), first._proof_1 ⟨Sigma.mk (β := fun
                                                                          (ρ : PUnit.{1}) => ℕ) PUnit.unit (q2 (q22.run (q28.run (q32.run (q35.run (q42.run q210)))))), q43 q210⟩⟩, false, DFunLike.coe (F := Fin (q9 (q22.run (q28.run (q32.run
                                                                          (q35.run (q42.run q210)))))) × q6 (q22.run (q28.run (q32.run (q35.run (q42.run q210))))) ↪ Fin (q4 (q22.run (q28.run (q32.run (q35.run (q42.run q210))))))) (β := fun
                                                                          (x : Fin (q9 (q22.run (q28.run (q32.run (q35.run (q42.run q210)))))) × q6 (q22.run (q28.run (q32.run (q35.run (q42.run q210)))))) => Fin (q4 (q22.run (q28.run
                                                                          (q32.run (q35.run (q42.run q210))))))) (q23 (q28.run (q32.run (q35.run (q42.run q210))))) (q33 (q35.run (q42.run q210)), q36 (q42.run q210))) : Fin (q2 (q22.run
                                                                          (q28.run (q32.run (q35.run (q42.run q210)))))) × Bool × Fin (q4 (q22.run (q28.run (q32.run (q35.run (q42.run q210)))))))) := (fun (q210 : ShelfModel.Sample) =>
                                                                        let q211 := (q32.run (q35.run (q42.run q210)) :); let q212 := (q22.run (q28.run q211) :); (@q0 _ (q4 q212) (q6 q212) (q9 q212) (q23 (q28.run q211)) (q29 q211) (q33
                                                                        (q35.run (q42.run q210))) (q36 (q42.run q210)) (q43 q210) :) :); (Transfer.doneBase q42.stage _ (Transfer.finish _ _ q209 q214) :) :); (Transfer.dischargeProof _ _ _
                                                                        (id reps) _ q41 q216 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q7 q22) q28) q32) q218 :) :); (Transfer.discharge _ _
                                                                        (HFin J) _ _ q31 q220 :) :); (Transfer.dischargeProof _ _ _ (id (id reps)) _ q27 q221 :) :); (Transfer.discharge _ _ (Seats I) _ _ q21 q223 :) :);
                                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q224 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q226 :) :);
                                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q228 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q230 :)
                                                                      exact Transfer.doneClose _ _ q232); clear I place_slot k j i; intro capture capture I capture k capture j i capture); rfl

theorem echo_sew (e : FieldPatch J I A) (p : HPerm I) :
    echo e (sew p) = sew (raise e (reindex p)) := by
  (suffices q0 : ∀ {x5 : Type}, ∀ {x6 : Type}, ∀ (capture : ℕ), ∀ (x8 : Fin capture × x6 ↪ x5), ∀ (x9 : x6 ≃ x6), @Eq ((x5 → Bool) ≃ (x5 → Bool)) (Local.echo x8 (Equiv.arrowCongr x9 (Equiv.refl Bool))) (Equiv.arrowCongr
     (Equiv.Perm.viaEmbedding (Equiv.prodCongr (Equiv.refl (Fin capture)) x9) x8) (Equiv.refl Bool)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q14 := ProdObj (HFin J) I
      have q60 := fun (q1 : ShelfModel.Stage) => have q58 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q56 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 I q5) => have q54 := (fun (q7 : ShelfModel.Sample → ℕ)
        (q8 : Rep q1 (QN 505000000) q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ J _ q7 (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :);
        have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin J) _ (fun i => Fin (q7 i)) (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q5 q11 q6 :);
        have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q14 _ (fun i => Fin (q7 i) × q5 i) (@Transfer.Prog.models_empty q1) q13 :);
        have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q2 q15 q3 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ↪ ρ.2) _ _ q16 :); have q52 := (fun (q18 : Reidx q1) (q19 : (i : ShelfModel.Sample) → Fin (q7
        (q18.run i)) × q5 (q18.run i) ↪ q2 (q18.run i)) (q20 : Rep q18.stage e q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q18.run i)) (@Transfer.Prog.models_empty q18.stage)
        (Rep.reidx q6 q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q18.run i)) q21 (Rep.reidx q6 q18) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q22 :);
        have q51 := (fun (q24 : Reidx q18.stage) (q25 : (i : ShelfModel.Sample) → q5 (q18.run (q24.run i)) ≃ q5 (q18.run (q24.run i))) (q26 : Rep q24.stage p q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _
        (fun i => q5 (q18.run (q24.run i))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx q6 q18) q24) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q18.run (q24.run i))) q27 (Rep.reidx
        (Rep.reidx q3 q18) q24) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ J _ (fun i => q7 (q18.run (q24.run i))) q28 (Rep.reidx (Rep.reidx q8 q18) q24) :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
        Fin ρ.2 × ρ.1.1.2 ↪ ρ.1.2) (FieldPatch J I A) _ e _ (fun i => q19 (q24.run i)) q29 (@Rep.reidx _ _ _ e q19 q20 q24) :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@sew._proof_1 I p) _
        (@Transfer.Prog.models_push _ _ _ _ _ p _ q25 q27 q26) :); have q32 := (@Transfer.Prog.models_push q24.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (Fin ρ.2 × ρ.1.1.2 ↪ ρ.1.2)) (fun ρ =>
        (ρ.1.1.1.2 → Bool) ≃ (ρ.1.1.1.2 → Bool)) (HPerm (Packet I)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => Fin ρ.2 × ρ.1.1.2 ↪ ρ.1.2) (FieldPatch J I A) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) A) J) e) (sew p) (fun i =>
        ⟨⟨⟨⟨PUnit.unit, q5 (q18.run (q24.run i))⟩, q2 (q18.run (q24.run i))⟩, q7 (q18.run (q24.run i))⟩, q19 (q24.run i)⟩) (fun i => Equiv.arrowCongr (q25 i) (Equiv.refl Bool)) q30 q31 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _
        (@echo._proof_1 I A J e (sew p)) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q18.run (q24.run i))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx q3 q18) q24) :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin J) _ (fun i => Fin (q7 (q18.run (q24.run i)))) (@Transfer.Prog.models_empty q24.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx q8 q18) q24))) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q18.run (q24.run i))) q35 (Rep.reidx
        (Rep.reidx q6 q18) q24) :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q14 _ (fun i => Fin (q7 (q18.run (q24.run i))) × q5 (q18.run
        (q24.run i))) (@Transfer.Prog.models_empty q24.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q18.run (q24.run i))) q38 (Rep.reidx (Rep.reidx q3 q18) q24) :);
        have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@reindex._proof_1 I p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ q25 (@Transfer.Prog.models_push _ _ _ q4 _ I _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx q8 q18) q24)) (Rep.reidx (Rep.reidx q6 q18) q24)) q26) :); have q41 := (@Transfer.Prog.models_push q24.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        ρ.1.2 ≃ ρ.1.2) (HPerm q14) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q14) A) (reindex p) (fun i => ⟨⟨PUnit.unit, Fin (q7 (q18.run
        (q24.run i))) × q5 (q18.run (q24.run i))⟩, q2 (q18.run (q24.run i))⟩) (fun i => Equiv.prodCongr (Equiv.refl (Fin (q7 (q18.run (q24.run i))))) (q25 i)) q39 q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ↪ ρ.1.2)
        (Patch q14 A) _ e _ (fun i => q19 (q24.run i)) q41 (@Rep.reidx _ _ _ e q19 q20 q24) :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@raise._proof_1 q14 A e (reindex p)) _ q42 :); have q44 := (@Transfer.Prog.models_push q24.stage
        ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 ≃ ρ.2) (HPerm A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) (raise e (reindex p)) (fun i => ⟨PUnit.unit, q2 (q18.run (q24.run i))⟩) (fun i =>
        Equiv.Perm.viaEmbedding (Equiv.prodCongr (Equiv.refl (Fin (q7 (q18.run (q24.run i))))) (q25 i)) (q19 (q24.run i))) q34 q43 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@sew._proof_1 A (raise e (reindex p))) _ q44 :);
        have q46 := (Transfer.tr_eq _ _ (echo e (sew p)) (sew (raise e (reindex p))) _ _ q33 q45 :); have q49 := (fun (q47 : ShelfModel.Sample) => @q0 (q2 (q18.run (q24.run q47))) (q5 (q18.run (q24.run q47))) (q7 (q18.run (q24.run q47)))
        (q19 (q24.run q47)) (q25 q47) :); (Transfer.doneBase q24.stage _ (Transfer.finish _ _ q46 q49) :) :); (Transfer.discharge _ _ (HPerm I) _ _ q23 q51 :) :); (Transfer.discharge _ _ (FieldPatch J I A) _ _ q17 q52 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q56 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q58 :)
      exact Transfer.doneClose _ _ q60); clear I A echo_sew e p; intro A I capture e p)
  apply Equiv.ext; intro x
  let r := Equiv.Perm.viaEmbedding (Equiv.prodCongr (Equiv.refl _) p) e
  funext y
  change _ = x (r.symm y)
  obtain ⟨u,rfl⟩ := r.surjective y
  rw [r.symm_apply_apply]
  by_cases h : u ∈ Set.range e
  · obtain ⟨⟨j,i⟩,rfl⟩ := h
    unfold r; rw [Equiv.Perm.viaEmbedding_apply]
    simp [Local.echo_at,Local.peek,Local.row]
  rw [show r u = u from Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ h]
  exact Local.echo_off _ _ _ _ (fun j i h' => h ⟨(j,i),h'.symm⟩)

/-- Echo for bit-index permutation. -/
theorem sew_place (k : Seats I) (p : HPerm I) :
    echo (place k) (sew p) = sew (raise pointPatch (engage (bankSpin k p))) := by
  rw [echo_sew,place,raise_trans,raise_trans]; rfl

theorem point_image (p : HPerm Pairing) (r : Reads) :
    himage (raise pointPatch p) (ink r) = ink (himage p r) := by
  (suffices q0 : ∀ (capture : ℕ), ∀ (x4 : ℕ), ∀ (x5 : Bool × Fin x4 ≃ Bool × Fin x4), ∀ (x6 : @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) capture), ∀ (x7 : @LT.lt ℕ _ (@OfNat.ofNat ℕ
     (nat_lit 0) Zero.toOfNat0) capture), ∀ (x8 : Finset (Bool × Fin x4)), @Eq (Finset (Fin capture × Bool × Fin x4)) (Finset.map (Equiv.toEmbedding
     (Equiv.Perm.viaEmbedding x5 { toFun := fun x => (⟨0, pointPatch._proof_1 ⟨⟨⟨PUnit.unit, x4⟩, capture⟩, x6⟩⟩, x), inj' := pointPatch._proof_7 ⟨⟨⟨PUnit.unit, x4⟩, capture⟩, x6⟩ }))
     (Finset.map { toFun := fun u => (⟨0, ink._proof_1 ⟨⟨⟨⟨PUnit.unit, x4⟩, capture⟩, x7⟩, x8⟩⟩, u), inj' := ink._proof_6 ⟨⟨⟨⟨PUnit.unit, x4⟩, capture⟩, x7⟩, x8⟩ } x8))
     (Finset.map { toFun := fun u => (⟨0, ink._proof_1 ⟨⟨⟨⟨PUnit.unit, x4⟩, capture⟩, x7⟩, Finset.map (Equiv.toEmbedding x5) x8⟩⟩, u), inj' := ink._proof_6 ⟨⟨⟨⟨PUnit.unit, x4⟩, capture⟩, x7⟩, Finset.map
     (Equiv.toEmbedding x5) x8⟩ } (Finset.map (Equiv.toEmbedding x5) x8)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := GermKit.U.standard Type
      have q38 := @himage._proof_1 Dot (raise pointPatch p) (ink r)
      let q63 := Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 506000000)) (QN 509700000)
      have q78 := id reps
      have q86 := fun (q53 : ShelfModel.Stage) => have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q53) (@Transfer.tr_std q53 ℕ 0) :); have q84 := (fun
        (q54 : ShelfModel.Sample → ℕ) (q55 : Rep q53 (QN 509700000) q54) => have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ q54 q56 q55 :); have q58 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 < ρ.2) _ _ q57 :); have q82 := (fun (q59 : Reidx q53) (q60 : ∀ (i : ShelfModel.Sample), 0 < q54 (q59.run i)) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool)
        (@Transfer.Prog.models_empty q59.stage) (@Transfer.tr_std q59.stage Type Bool) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Block _ (fun i => Fin (q54 (q59.run i))) (@Transfer.Prog.models_empty q59.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q59.stage) (Rep.reidx q55 q59))) :); have q80 := (fun (q61 : ShelfModel.Sample → ℕ) (q62 : Rep q59.stage
        (QN 506000000) q61) => have q64 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 506000000) _ q61 (@Transfer.Prog.models_empty q59.stage) q62 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
        (QN 509700000) _ (fun i => q54 (q59.run i)) q64 (Rep.reidx q55 q59) :); have q66 := (@Transfer.Prog.models_assumeProof q59.stage ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => 0 < ρ.2) _ q63 (id reps) (fun i => ⟨⟨PUnit.unit, q61 i⟩, q54
        (q59.run i)⟩) q60 q65 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q61 (@Transfer.Prog.models_empty q59.stage) q62 :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q68 :);
        have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q61 i)) q67 q69 :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q6 _ Pairing _ (fun i => Bool × Fin (q61 i)) (@Transfer.Prog.models_empty q59.stage) q71 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Pairing _ (fun i => Bool × Fin (q61 i)) q73 q71 :);
        have q75 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Dot _ (fun i => Fin (q54 (q59.run i)) × Bool × Fin (q61 i)) q72 q75 :);
        have q77 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ↪ ρ.2) _ _ q76 :); have q79 := (@Transfer.Prog.fits q59.stage ({ ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }) (fun ρ =>
        Bool × Fin ρ.1.1.2 ↪ Fin ρ.1.2 × Bool × Fin ρ.1.1.2) (fun ρ => { toFun := fun x => (⟨0, first._proof_1 ⟨⟨PUnit.unit, ρ.1.2⟩, ρ.2⟩⟩, x), inj' := fun x x_1 e => (Prod.mk.inj e).right }) (Transfer.Prog.assumeProof
        ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => 0 < ρ.2) (0 < repeats) q63 q78) (Patch Pairing Dot) (fun i => ⟨⟨⟨PUnit.unit, q61 i⟩, q54 (q59.run i)⟩, q60 i⟩) q66 q77 :); (Transfer.doneBase q59.stage _ q79 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59.stage Type ℕ) q80 :) :); (Transfer.dischargeProof _ _ _ (id reps) _ q58 q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q53 Type ℕ) q84 :)
      have q121 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :); have q119 := (fun
        (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 509700000) q2) => have q117 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (QN 506000000) q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q4
        (@Transfer.Prog.models_empty q1) q5 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q4 i)) q7 q9 :);
        have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Pairing _ (fun i => Bool × Fin (q4 i)) (@Transfer.Prog.models_empty q1) q11 :);
        have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Pairing _ (fun i => Bool × Fin (q4 i)) q12 q11 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q13 :); have q115 := (fun (q15 : Reidx q1)
        (q16 : (i : ShelfModel.Sample) → Bool × Fin (q4 (q15.run i)) ≃ Bool × Fin (q4 (q15.run i))) (q17 : Rep q15.stage p q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0)
        (@Transfer.Prog.models_empty q15.stage) (@Transfer.tr_std q15.stage ℕ 0) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ (fun i => q2 (q15.run i)) q18 (Rep.reidx q3 q15) :);
        have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q19 :); have q113 := (fun (q21 : Reidx q15.stage) (q22 : ∀ (i : ShelfModel.Sample), 0 < q2 (q15.run (q21.run i))) => have q23 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q21.stage) (@Transfer.tr_std q21.stage ℕ 0) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ (fun i => q2 (q15.run
        (q21.run i))) q23 (Rep.reidx (Rep.reidx q3 q15) q21) :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q24 :); have q111 := (fun (q26 : Reidx q21.stage) (q27 : ∀ (i : ShelfModel.Sample), 0 < q2 (q15.run
        (q21.run (q26.run i)))) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q26.stage) (@Transfer.tr_std q26.stage Type Bool) :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q4 (q15.run (q21.run (q26.run i)))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q15) q21) q26) :);
        have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q4 (q15.run (q21.run (q26.run i))))) q28 q30 :);
        have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Pairing _ (fun i => Bool × Fin (q4 (q15.run (q21.run (q26.run i)))))
        (@Transfer.Prog.models_empty q26.stage) q32 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q33 :); have q110 := (fun (q35 : Reidx q26.stage) (q36 : (i : ShelfModel.Sample) → Finset (Bool × Fin (q4 (q15.run
        (q21.run (q26.run (q35.run i))))))) (q37 : Rep q35.stage r q36) => have q39 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q21) q26) q35 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _
        (fun i => q2 (q15.run (q21.run (q26.run (q35.run i))))) (@Transfer.Prog.models_empty q35.stage) q39 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q6 _ Block _ (fun i => Fin (q2 (q15.run (q21.run (q26.run (q35.run i)))))) (@Transfer.Prog.models_empty q35.stage) q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool)
        (@Transfer.Prog.models_empty q35.stage) (@Transfer.tr_std q35.stage Type Bool) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q4 (q15.run (q21.run (q26.run (q35.run i)))))) q43
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q35.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q5 q15) q21) q26) q35))) :);
        have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Pairing _ (fun i => Bool × Fin (q4 (q15.run (q21.run (q26.run (q35.run i)))))) q42 q45 :);
        have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Dot _ (fun i => Fin (q2 (q15.run (q21.run (q26.run (q35.run i))))) × Bool × Fin (q4 (q15.run
        (q21.run (q26.run (q35.run i)))))) (@Transfer.Prog.models_empty q35.stage) q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Pairing _ (fun i => Bool × Fin (q4 (q15.run (q21.run (q26.run (q35.run i))))))
        (@Transfer.Prog.models_empty q35.stage) q45 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Dot _ (fun i => Fin (q2 (q15.run (q21.run (q26.run (q35.run i))))) × Bool × Fin (q4 (q15.run (q21.run (q26.run
        (q35.run i)))))) q49 q47 :); have q51 := (Rep.reidx (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p q16 q17 q21) q26) q35 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm Pairing) _ p _ (fun i => q16 (q21.run
        (q26.run (q35.run i)))) q50 q51 :); have q88 := (fun (q87 : ShelfModel.Sample) => q22 (q26.run (q35.run q87)) :); have q89 := (@Transfer.Prog.models_assumeProof q35.stage ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => 0 < ρ.2) _ q63 q78
        (fun i => ⟨⟨PUnit.unit, q4 (q15.run (q21.run (q26.run (q35.run i))))⟩, q2 (q15.run (q21.run (q26.run (q35.run i))))⟩) q88 (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q35.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q5 q15) q21) q26) q35)) q39) :); have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q86) _ q89 :);
        have q91 := (@Transfer.Prog.models_push q35.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.1.2 ↪ ρ.1.2) (Patch Pairing Dot) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        ρ.1.2 ≃ ρ.1.2) (HPerm Pairing) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty Pairing) Dot) p) pointPatch (fun i => ⟨⟨⟨PUnit.unit, Bool × Fin (q4
        (q15.run (q21.run (q26.run (q35.run i)))))⟩, Fin (q2 (q15.run (q21.run (q26.run (q35.run i))))) × Bool × Fin (q4 (q15.run (q21.run (q26.run (q35.run i)))))⟩, q16 (q21.run (q26.run (q35.run i)))⟩) (fun (i : ShelfModel.Sample) =>
        @Function.Embedding.mk (Bool × Fin (q4 (q15.run (q21.run (q26.run (q35.run i)))))) (Fin (q2 (q15.run (q21.run (q26.run (q35.run i))))) × Bool × Fin (q4 (q15.run (q21.run (q26.run (q35.run i)))))) (fun (x : Bool × Fin (q4 (q15.run
        (q21.run (q26.run (q35.run i)))))) => @Prod.mk (Fin (q2 (q15.run (q21.run (q26.run (q35.run i)))))) (Bool × Fin (q4 (q15.run (q21.run (q26.run (q35.run i)))))) (@Fin.mk (q2 (q15.run (q21.run (q26.run (q35.run i))))) 0
        (@first._proof_1 (@Subtype.mk ((_ : PUnit.{1}) × ℕ) (fun ρ => 0 < ρ.2) (@Sigma.mk (PUnit.{1}) (fun ρ => ℕ) PUnit.unit ((@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q4 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q21) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q15) q21) q26) q35 i)))))) (q2
        (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q21) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q15) q21) q26) q35 i)))))) (q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q15) q21) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q15) q21) q26) q35 i)))).1.2)) ((@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q4 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q21) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q15) q21) q26) q35 i)))))) (q2
        (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q21) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q15) q21) q26) q35 i)))))) (q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q15) q21) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q15) q21) q26) q35 i)))).2)))) x) (fun x x_1 e => (Prod.mk.inj e).right)) q52 q90 :); have q92 := (Transfer.Prog.rep_read _ _ _ _ _
        (@raise._proof_1 Pairing Dot pointPatch p) _ q91 :); have q93 := (@Transfer.Prog.models_push q35.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 ≃ ρ.2) (HPerm Dot) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q6 Transfer.Prog.empty Dot) (raise pointPatch p) (fun i => ⟨PUnit.unit, Fin (q2 (q15.run (q21.run (q26.run (q35.run i))))) × Bool × Fin (q4 (q15.run (q21.run (q26.run (q35.run i)))))⟩) (fun (i : ShelfModel.Sample) =>
        @Equiv.Perm.viaEmbedding (Bool × Fin (q4 (q15.run (q21.run (q26.run (q35.run i)))))) (Fin (q2 (q15.run (q21.run (q26.run (q35.run i))))) × Bool × Fin (q4 (q15.run (q21.run (q26.run (q35.run i)))))) (q16 (q21.run (q26.run
        (q35.run i)))) (@Function.Embedding.mk (Bool × Fin (q4 (q15.run (q21.run (q26.run (q35.run i)))))) (Fin (q2 (q15.run (q21.run (q26.run (q35.run i))))) × Bool × Fin (q4 (q15.run (q21.run (q26.run (q35.run i)))))) (fun (x : Bool × Fin
        (q4 (q15.run (q21.run (q26.run (q35.run i)))))) => @Prod.mk (Fin (q2 (q15.run (q21.run (q26.run (q35.run i)))))) (Bool × Fin (q4 (q15.run (q21.run (q26.run (q35.run i)))))) (@Fin.mk (q2 (q15.run (q21.run (q26.run (q35.run i))))) 0
        (@first._proof_1 (@Subtype.mk ((_ : PUnit.{1}) × ℕ) (fun ρ => 0 < ρ.2) (@Sigma.mk (PUnit.{1}) (fun ρ => ℕ) PUnit.unit ((@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q4 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q21) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q15) q21) q26) q35 i)))))) (q2
        (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q21) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q15) q21) q26) q35 i)))))) (q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q15) q21) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q15) q21) q26) q35 i)))).1.2)) ((@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q4 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q21) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q15) q21) q26) q35 i)))))) (q2
        (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q21) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q15) q21) q26) q35 i)))))) (q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q15) q21) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q15) q21) q26) q35 i)))).2)))) x) (fun x x_1 e => (Prod.mk.inj e).right))) q48 q92 :); have q95 := (fun (q94 : ShelfModel.Sample) => q27
        (q35.run q94) :); have q96 := (@Transfer.Prog.models_assumeProof q35.stage ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => 0 < ρ.2) _ q63 OAI.NumberTheory.RankCircuits.XTR.Player.first._proof_2 (fun i => ⟨⟨PUnit.unit, q4 (q15.run (q21.run
        (q26.run (q35.run i))))⟩, q2 (q15.run (q21.run (q26.run (q35.run i))))⟩) q95 (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q35.stage)
        (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q5 q15) q21) q26) q35)) q39) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Finset (Bool × Fin ρ.1.1.2)) Reads _ r _ q36 q96 q37 :);
        have q98 := (Transfer.Prog.rep_read _ _ _ _ _ (ink._proof_3 r) _ q97 :); have q99 := (@Transfer.Prog.models_push q35.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 ≃ ρ.2)) (fun ρ => Finset ρ.1.2) (HFinset Dot) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 ≃ ρ.2) (HPerm Dot) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty Dot) (raise pointPatch p)) (ink r) (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : PUnit.{1}) × Type)
        (fun ρ => ρ.2 ≃ ρ.2) (⟨PUnit.unit, Fin (q2 (q15.run (q21.run (q26.run (q35.run i))))) × Bool × Fin (q4 (q15.run (q21.run (q26.run (q35.run i)))))⟩) (@Equiv.Perm.viaEmbedding (Bool × Fin (q4 (q15.run (q21.run (q26.run
        (q35.run i)))))) (Fin (q2 (q15.run (q21.run (q26.run (q35.run i))))) × Bool × Fin (q4 (q15.run (q21.run (q26.run (q35.run i)))))) (q16 (q21.run (q26.run (q35.run i)))) (@Function.Embedding.mk (Bool × Fin (q4 (q15.run (q21.run
        (q26.run (q35.run i)))))) (Fin (q2 (q15.run (q21.run (q26.run (q35.run i))))) × Bool × Fin (q4 (q15.run (q21.run (q26.run (q35.run i)))))) (fun (x : Bool × Fin (q4 (q15.run (q21.run (q26.run (q35.run i)))))) => @Prod.mk (Fin (q2
        (q15.run (q21.run (q26.run (q35.run i)))))) (Bool × Fin (q4 (q15.run (q21.run (q26.run (q35.run i)))))) (@Fin.mk (q2 (q15.run (q21.run (q26.run (q35.run i))))) 0 (@first._proof_1 (@Subtype.mk ((_ : PUnit.{1}) × ℕ) (fun ρ => 0 < ρ.2)
        (@Sigma.mk (PUnit.{1}) (fun ρ => ℕ) PUnit.unit ((@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q4 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q21
        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q21) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q15) q21) q26) q35 i)))))) (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q21 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q15) q21) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q15) q21) q26) q35 i)))))) (q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q21) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q15) q21) q26) q35 i)))).1.2)) ((@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q4 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q21
        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q21) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q15) q21) q26) q35 i)))))) (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q21 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q15) q21) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q15) q21) q26) q35 i)))))) (q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q21) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q15) q21) q26) q35 i)))).2)))) x) (fun x x_1 e => (Prod.mk.inj e).right)))) (fun i =>
        Finset.map { toFun := fun u => (⟨0, ink._proof_1 ⟨⟨⟨⟨PUnit.unit, q4 (q15.run (q21.run (q26.run (q35.run i))))⟩, q2 (q15.run (q21.run (q26.run (q35.run i))))⟩, q27 (q35.run i)⟩, q36 i⟩⟩, u), inj' := ink._proof_6 ⟨⟨⟨⟨PUnit.unit, q4
        (q15.run (q21.run (q26.run (q35.run i))))⟩, q2 (q15.run (q21.run (q26.run (q35.run i))))⟩, q27 (q35.run i)⟩, q36 i⟩ } (q36 i)) q93 q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 ≃ ρ.2) (HPerm Pairing) _ p _
        (fun i => q16 (q21.run (q26.run (q35.run i)))) q49 q51 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) (HFinset Pairing) _ r _ q36 q100 q37 :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _
        (@himage._proof_1 Pairing p r) _ q101 :); have q103 := (@Transfer.Prog.models_push q35.stage ({ ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }) (fun ρ => Finset (Bool × Fin ρ.1.1.2)) Reads
        (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => 0 < ρ.2) (0 < repeats) q63 OAI.NumberTheory.RankCircuits.XTR.Player.first._proof_2) (himage p r) (fun i => ⟨⟨⟨PUnit.unit, q4 (q15.run (q21.run (q26.run
        (q35.run i))))⟩, q2 (q15.run (q21.run (q26.run (q35.run i))))⟩, q27 (q35.run i)⟩) (fun i => Finset.map (Equiv.toEmbedding (q16 (q21.run (q26.run (q35.run i))))) (q36 i)) q96 q102 :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _
        (ink._proof_3 (himage p r)) _ q103 :); have q105 := (Transfer.tr_eq _ _ (himage (raise pointPatch p) (ink r)) (ink (himage p r)) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q38 _ q99) q104 :); have q108 := (fun
        (q106 : ShelfModel.Sample) => q0 _ (q4 (q15.run (q21.run (q26.run (q35.run q106))))) (q16 (q21.run (q26.run (q35.run q106)))) (q22 (q26.run (q35.run q106))) (q27 (q35.run q106)) (q36 q106) :); (Transfer.doneBase q35.stage _
        (Transfer.finish _ _ q105 q108) :) :); (Transfer.discharge _ _ Reads _ _ q34 q110 :) :); (Transfer.dischargeProof _ _ _ (id OAI.NumberTheory.RankCircuits.XTR.Player.first._proof_2) _ q25 q111 :) :); (Transfer.dischargeProof _ _ _
        (id (id reps)) _ q20 q113 :) :); (Transfer.discharge _ _ (HPerm Pairing) _ _ q14 q115 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q117 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q119 :)
      exact Transfer.doneClose _ _ q121); clear p r; intro capture capture p capture capture r)
  rw [Finset.map_map,Finset.map_map]
  congr 1
  ext1 x; exact Equiv.Perm.viaEmbedding_apply ..

@[simp] theorem image_full (p : HPerm Pairing) : himage p full = full := by
  apply HFinset.ext; intro i; rw [mem_himage]
  simp only [mem_full,true_and,iff_true]
  (suffices q0 : ∀ (capture : ℕ) (p : Bool × Fin capture ≃ Bool × Fin capture) (i : Bool × Fin capture), ∃ i_1, DFunLike.coe p i_1 = i from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      have q51 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :); have q49 := (fun
        (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 506000000) q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bank _ (fun i => Fin (q2 i)) q5 q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q8 :);
        have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Pairing _ (fun i => Bool × Fin (q2 i)) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Pairing _ (fun i =>
        Bool × Fin (q2 i)) q10 q9 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q11 :); have q47 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → Bool × Fin (q2 (q13.run i)) ≃ Bool × Fin (q2 (q13.run i)))
        (q15 : Rep q13.stage p q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q13.stage) (@Transfer.tr_std q13.stage Type Bool) :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bank _ (fun i => Fin (q2 (q13.run i))) q16 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q13.stage) (@Rep.reidx q1 _ _ _ q2 q3 q13))) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q17 :); have q46 := (fun (q19 : Reidx q13.stage)
        (q20 : (i : ShelfModel.Sample) → Bool × Fin (q2 (q13.run (q19.run i)))) (q21 : Rep q19.stage i q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q19.stage)
        (@Transfer.tr_std q19.stage Type Bool) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q2 (q13.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q3 q13) q19) :);
        have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bank _ (fun i => Fin (q2 (q13.run (q19.run i)))) q22 q24 :);
        have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q25 :); have q40 := (fun (q27 : NSA.Obj.El Pairing) (q28 : Reidx q19.stage) (q29 : (i : ShelfModel.Sample) → Bool × Fin (q2 (q13.run (q19.run (q28.run i)))))
        (q30 : Rep q28.stage q27 q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q28.stage) (@Transfer.tr_std q28.stage Type Bool) :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bank _ (fun i => Fin (q2 (q13.run (q19.run (q28.run i))))) q31 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q28.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q13) q19) q28))) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ Pairing _ (fun i => Bool × Fin (q2 (q13.run (q19.run (q28.run i))))) (@Transfer.Prog.models_empty q28.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Pairing _ (fun i => Bool × Fin
        (q2 (q13.run (q19.run (q28.run i))))) q34 q33 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv Pairing Pairing) _ p _ (fun i => q14 (q19.run (q28.run i))) q35 (@Rep.reidx _ _ _ p _
        (@Rep.reidx _ _ _ p q14 q15 q19) q28) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Pairing _ q27 _ q29 q36 q30 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HEquiv.eval._proof_1 Pairing Pairing p q27) _ q37 :); (Transfer.tr_eq _ _ (HEquiv.eval p q27) _ _ _ q38 (Rep.reidx q21 q28) :) :); have q41 := (Transfer.tr_ex Pairing _ (fun i_1 => HEquiv.eval p i_1 = i) (fun i i_1 => DFunLike.coe
        (q14 (q19.run i)) i_1 = q20 i) q26 q40 :); have q44 := (fun (q42 : ShelfModel.Sample) => q0 (q2 (q13.run (q19.run q42))) (q14 (q19.run q42)) (q20 q42) :); (Transfer.doneBase q19.stage _ (Transfer.finish _ _ q41 q44) :) :);
        (Transfer.discharge _ _ Pairing _ _ q18 q46 :) :); (Transfer.discharge _ _ (HPerm Pairing) _ _ q12 q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q49 :)
      exact Transfer.doneClose _ _ q51); clear p i; intro capture p i); exact p.surjective _

theorem image_one (p : HPerm Pairing) (x) : himage p {x} = {p x} := by (suffices q0 : ∀ (capture : ℕ) (p : Bool × Fin capture ≃ Bool × Fin capture) (x : Bool × Fin capture), Finset.map (Equiv.toEmbedding p) {x} = {DFunLike.coe p x} from (by
                                                                           set_option backward.isDefEq.respectTransparency false in
                                                                           have q32 := @HFinset.instSingletonEl._proof_1 Pairing (HEquiv.eval p x)
                                                                           have q48 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool)
                                                                             (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :); have q46 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 506000000) q2) =>
                                                                             have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                             Fin ρ.2) _ _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bank _ (fun i => Fin (q2 i)) q4 q6 :);
                                                                             have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                             (GermKit.U.standard Type) _ Pairing _ (fun i => Bool × Fin (q2 i)) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                             (GermKit.U.standard Type) _ Pairing _ (fun i => Bool × Fin (q2 i)) q9 q8 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q10 :);
                                                                             have q44 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → Bool × Fin (q2 (q12.run i)) ≃ Bool × Fin (q2 (q12.run i))) (q14 : Rep q12.stage p q13) =>
                                                                             have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q12.stage)
                                                                             (@Transfer.tr_std q12.stage Type Bool) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bank _ (fun i => Fin (q2
                                                                             (q12.run i))) q15 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q12.stage)
                                                                             (@Rep.reidx q1 _ _ _ q2 q3 q12))) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q16 :); have q43 := (fun (q18 : Reidx q12.stage)
                                                                             (q19 : (i : ShelfModel.Sample) → Bool × Fin (q2 (q12.run (q18.run i)))) (q20 : Rep q18.stage x q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                             (GermKit.U.standard Type) _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q18.stage) (@Transfer.tr_std q18.stage Type Bool) :);
                                                                             have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q2 (q12.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx
                                                                             (Rep.reidx q3 q12) q18) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                             (GermKit.U.standard Type) _ Bank _ (fun i => Fin (q2 (q12.run (q18.run i)))) q21 q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                             ρ.1.2 × ρ.2) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Pairing _ (fun i => Bool × Fin (q2 (q12.run
                                                                             (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 ≃ ρ.2) (HPerm Pairing) _ p _ (fun i => q13
                                                                             (q18.run i)) q26 (@Rep.reidx _ _ _ p q13 q14 q18) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) Pairing _ x _ q19 q26 q20 :);
                                                                             have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSingletonEl._proof_1 Pairing x) _ q28 :); have q30 := (@Transfer.Prog.models_push q18.stage
                                                                             ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 ≃ ρ.2)) (fun ρ => Finset ρ.1.2) (HFinset Pairing) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 ≃ ρ.2)
                                                                             (HPerm Pairing) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Pairing) p) ({x}) (fun i => ⟨⟨PUnit.unit, Bool × Fin
                                                                             (q2 (q12.run (q18.run i)))⟩, q13 (q18.run i)⟩) (fun i => {q19 i}) q27 q29 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@himage._proof_1 Pairing p
                                                                             ({x})) _ q30 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Pairing _ (fun i => Bool × Fin (q2 (q12.run
                                                                             (q18.run i)))) q26 q25 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv Pairing Pairing) _ p _ (fun i => q13 (q18.run i)) q33
                                                                             (Rep.reidx q14 q18) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Pairing _ x _ q19 q34 q20 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                             (@HEquiv.eval._proof_1 Pairing Pairing p x) _ q35 :); have q37 := (@Transfer.Prog.models_push q18.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2) Pairing
                                                                             (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Pairing) (HEquiv.eval p x) (fun i => ⟨PUnit.unit, Bool × Fin (q2
                                                                             (q12.run (q18.run i)))⟩) (fun i => DFunLike.coe (q13 (q18.run i)) (q19 i)) q26 q36 :); have q38 := (Transfer.tr_eq _ _ (himage p {x}) _ _ _ q31
                                                                             (Transfer.Prog.rep_read _ _ _ _ _ q32 _ q37) :); have q41 := (fun (q39 : ShelfModel.Sample) => q0 (q2 (q12.run (q18.run q39))) (q13 (q18.run q39)) (q19 q39) :);
                                                                             (Transfer.doneBase q18.stage _ (Transfer.finish _ _ q38 q41) :) :); (Transfer.discharge _ _ Pairing _ _ q17 q43 :) :); (Transfer.discharge _ _
                                                                             (HPerm Pairing) _ _ q11 q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q46 :)
                                                                           exact Transfer.doneClose _ _ q48); clear p x; intro capture p x); simp

theorem image_compl (p : HPerm Pairing) (r : Reads) :
    himage p (oppSet r) = oppSet (himage p r) := by
  (suffices q0 : ∀ (capture : ℕ) (p : Bool × Fin capture ≃ Bool × Fin capture) (r : Finset (Bool × Fin capture)) (capture_1 : Finite (Bool × Fin capture)), Finset.map (Equiv.toEmbedding p) (Set.Finite.toFinset (oppSet._proof_1
     ⟨⟨⟨PUnit.unit, Bool × Fin capture⟩, r⟩, capture_1⟩)) = Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Bool × Fin capture⟩, Finset.map (Equiv.toEmbedding p) r⟩, capture_1⟩) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      have q24 := @instHFiniteProdObj _ _ (@instHFiniteFixedOfFinite _ Bool.instFinite) (instHFiniteHFin N)
      have q59 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :); have q57 := (fun
        (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 506000000) q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bank _ (fun i => Fin (q2 i)) q5 q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q8 :);
        have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Pairing _ (fun i => Bool × Fin (q2 i)) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Pairing _ (fun i =>
        Bool × Fin (q2 i)) q10 q9 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q11 :); have q55 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → Bool × Fin (q2 (q13.run i)) ≃ Bool × Fin (q2 (q13.run i)))
        (q15 : Rep q13.stage p q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q13.stage) (@Transfer.tr_std q13.stage Type Bool) :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bank _ (fun i => Fin (q2 (q13.run i))) q16 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q13.stage) (@Rep.reidx q1 _ _ _ q2 q3 q13))) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Pairing _
        (fun i => Bool × Fin (q2 (q13.run i))) (@Transfer.Prog.models_empty q13.stage) q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q19 :); have q54 := (fun (q21 : Reidx q13.stage)
        (q22 : (i : ShelfModel.Sample) → Finset (Bool × Fin (q2 (q13.run (q21.run i))))) (q23 : Rep q21.stage r q22) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool)
        (@Transfer.Prog.models_empty q21.stage) (@Transfer.tr_std q21.stage Type Bool) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q2 (q13.run (q21.run i))) (@Transfer.Prog.models_empty q21.stage)
        (Rep.reidx (Rep.reidx q3 q13) q21) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bank _ (fun i => Fin (q2 (q13.run
        (q21.run i)))) q25 q27 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Pairing _ (fun i => Bool × Fin (q2 (q13.run (q21.run i))))
        (@Transfer.Prog.models_empty q21.stage) q29 :); have q31 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q30 :); have q52 := (fun (q32 : Reidx q21.stage) (q33 : ∀ (i : ShelfModel.Sample), Finite (Bool × Fin (q2 (q13.run
        (q21.run (q32.run i)))))) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q32.stage) (@Transfer.tr_std q32.stage Type Bool) :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bank _ (fun i => Fin (q2 (q13.run (q21.run (q32.run i))))) q34 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q13) q21) q32))) :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ Pairing _ (fun i => Bool × Fin (q2 (q13.run (q21.run (q32.run i))))) (@Transfer.Prog.models_empty q32.stage) q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 ≃ ρ.2) (HPerm Pairing) _ p _ (fun i =>
        q14 (q21.run (q32.run i))) q37 (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p q14 q15 q21) q32) :); have q39 := (@Transfer.Prog.models_assumeProof q32.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => Finite ρ.1.2) _
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Pairing) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty Pairing) r) q24 (fun i => ⟨⟨PUnit.unit, Bool × Fin (q2 (q13.run (q21.run
        (q32.run i))))⟩, q22 (q32.run i)⟩) q33 (@Transfer.Prog.models_push _ _ _ _ _ r _ _ q37 (@Rep.reidx _ _ _ r q22 q23 q32)) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@oppSet._proof_2 _ q24 r) _ q39 :);
        have q41 := (@Transfer.Prog.models_push q32.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 ≃ ρ.2)) (fun ρ => Finset ρ.1.2) (HFinset Pairing) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 ≃ ρ.2) (HPerm Pairing)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty Pairing) p) (oppSet r) (fun i => ⟨⟨PUnit.unit, Bool × Fin (q2 (q13.run (q21.run (q32.run i))))⟩, q14 (q21.run (q32.run i))⟩) (fun i => Set.Finite.toFinset
        (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Bool × Fin (q2 (q13.run (q21.run (q32.run i))))⟩, q22 (q32.run i)⟩, q33 i⟩)) q38 q40 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@himage._proof_1 Pairing p (oppSet r)) _ q41 :);
        have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@himage._proof_1 Pairing p r) _ (@Transfer.Prog.models_push _ _ _ _ _ r _ _ q38 (@Rep.reidx _ _ _ r q22 q23 q32)) :); have q44 := (@Transfer.Prog.models_push q32.stage
        ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Pairing) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty Pairing) (himage p r) (fun i => ⟨PUnit.unit, Bool × Fin (q2 (q13.run (q21.run (q32.run i))))⟩)
        (fun i => Finset.map (Equiv.toEmbedding (q14 (q21.run (q32.run i)))) (q22 (q32.run i))) q37 q43 :); have q45 := (@Transfer.Prog.models_assumeProof q32.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => Finite ρ.1.2) _
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Pairing) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty Pairing) (himage p r)) q24 (fun i => ⟨⟨PUnit.unit, Bool × Fin (q2 (q13.run
        (q21.run (q32.run i))))⟩, Finset.map (Equiv.toEmbedding (q14 (q21.run (q32.run i)))) (q22 (q32.run i))⟩) q33 q44 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@oppSet._proof_2 _ q24 (himage p r)) _ q45 :);
        have q47 := (Transfer.tr_eq _ _ (himage p (oppSet r)) (oppSet (himage p r)) _ _ q42 q46 :); have q50 := (fun (q48 : ShelfModel.Sample) => q0 _ (q14 (q21.run (q32.run q48))) (q22 (q32.run q48)) (q33 q48) :);
        (Transfer.doneBase q32.stage _ (Transfer.finish _ _ q47 q50) :) :); (Transfer.dischargeProof _ _ _ (id q24) _ (Transfer.tr_fact (IsHFinite Pairing) _ q31) q52 :) :); (Transfer.discharge _ _ Reads _ _ q20 q54 :) :);
        (Transfer.discharge _ _ (HPerm Pairing) _ _ q12 q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q57 :)
      exact Transfer.doneClose _ _ q59); clear p r; intro capture p r capture); ext x; obtain ⟨x,rfl⟩ := p.surjective x; simp

abbrev tracks := QN 504000000

set_option maxHeartbeats 4000000 in
/-- Get scripts: Dot menu to request for `Produces`. -/
theorem compile [HFinite I] (small : accuracy.Mod (hcard I))
    (m : Menu I) (fee : accuracy.Mod (hlog (HFinset.card m + 1))) :
    ∃ menu : Menu Dot, Scripts m menu tracks := by
  apply scripts
  · have q : hlog (HFinset.card m + 1) + hcard I * hlog 2 ≤ tracks * hlog 2 := by
      (set_option backward.isDefEq.respectTransparency false in
       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q3 := hlog 2
       let q4 := hnatCast (hcard I) * q3
       let q5 := hlog (hnatCast (HFinset.card m) + 1) + q4
       let q6 : (Hy ℝ) := hnatCast tracks
       let q7 := q6 * q3
       have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
       let q10 := Tropic.Step.one q9
       have q11 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q9 q10 2) (Tropic.Op.oneRow q9)
       let q12 := Tropic.Op.inv q9 2
       let q13 := Q 504000000
       let q14 := Tropic.Step.cost q9 (Scale.v accuracy)
       let q15 := Q 503000000
       let q16 : (Tropic.Basis q9) := { base := 19, env := Tropic.fork q9 8 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => 1 / 2) fun h => q12) (Tropic.fork q9 2 (fun h => Tropic.Op.sub q9 (1 / 2) q3) fun h => q3))
                                          (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h => Tropic.Op.sub q9 q6 q13) fun h => q13) (Tropic.fork q9 6 (fun h => q6) (Tropic.fork q9 7 (fun h => q10) fun h => q14)))) (Tropic.fork q9 13
         (Tropic.fork q9 10 (Tropic.fork q9 9 (fun h => Scale.v accuracy) fun h => q7) (Tropic.fork q9 11 (fun h => hlog (hnatCast (HFinset.card m) + 1)) (Tropic.fork q9 12 (fun h => q15) fun h => 2))) (Tropic.fork q9 15 (Tropic.fork q9 14
         (fun h => Tropic.Op.sub q9 2 (Scale.v accuracy)) fun h => q4) (Tropic.fork q9 16 (fun h => q5) (Tropic.fork q9 17 (fun h => Tropic.Op.sub q9 q5 q7) fun h => hnatCast (hcard I))))) }
       have q17 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q16 0 (1 / 2) 19 rfl rfl) _ _ (Tropic.spot_intro q9 q16 1 q12 19 rfl rfl) _ _ q11
       have q18 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q9 q16 2 _ 19 rfl rfl) _ _ (Tropic.spot_intro q9 q16 3 q3 19 rfl rfl) _ _ (Tropic.spot_intro q9 q16 0 (1 / 2) 19 rfl rfl) (Tropic.Op.subRow q9 (1 / 2) q3)
       have q19 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q18)
       have q23 := fun (q21 : Tropic.Good q9 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q9 true true q15) (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) q15) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q9 q15 true q21)
       have q24 := Tropic.Step.cmp_link q9 (Scale.v accuracy) q15 q10 (@And.right _ _ (@QS_cmp _)) q23
       have q25 := Tropic.spot_intro q9 q16 18 (hnatCast (hcard I)) 19 rfl rfl
       let q27 := Tropic.Step.two q9
       have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q16 _ _ (@Tropic.spot_intro q9 q16 11 _ 19 rfl rfl) q4 _ (Tropic.spot_intro q9 q16 15 q4 19 rfl rfl) q5 _ (@Tropic.spot_intro q9 q16 16 q5 19 rfl rfl) rfl) _
         (@Tropic.Lin.rzNeg q9 q16 _ (@Tropic.Lin.radd q9 q16 _ _ (@Tropic.spot_intro q9 q16 17 _ 19 rfl rfl) q7 _ (Tropic.spot_intro q9 q16 10 q7 19 rfl rfl) q5 _ (@Tropic.spot_intro q9 q16 16 q5 19 rfl rfl) (@Tropic.Op.subRow q9 q5 q7)))
       have q30 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q16 7 q10 19 rfl rfl)
       have q32 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzNeg q9 q16 _ (@Tropic.Lin.radd q9 q16 _ _ (@Tropic.spot_intro q9 q16 4 _ 19 rfl rfl) q13 _ (Tropic.spot_intro q9 q16 5 q13 19 rfl rfl) q6 _
         (Tropic.spot_intro q9 q16 6 q6 19 rfl rfl) (@Tropic.Op.subRow q9 q6 q13)))
       have q34 := Tropic.spot_intro q9 q16 4 (Tropic.Op.sub q9 q6 q13) 19 rfl rfl
       have q35 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q9 q6 q13) (@QN_cast _))
       have q38 := fun (q31 : ¬Tropic.Cmp q9 q27 q13 q6) => have q33 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q16 6 q6 19 rfl rfl) q31 :); have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 19 6))) q33 (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q34 q35) :);
         (Tropic.Lin.finish q9 q16 true q13 true (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.spot_intro q9 q16 5 q13 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4))
            (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.spot (Nat.pow 19 4))))
            (Tropic.Lin.plus _ _ _ _ _ q32 _ q36) 0 (@Tropic.checked q9 q16 _ 19 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q9 _ q13) (@And.left _ _ (@Q_large _))) :)
       have q39 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 504000000 rfl
       have q40 := @Iff.mp _ (¬Tropic.Cmp q9 q15 q13 q10) (@Iff.refl _) (Q_gap q39)
       have q41 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) (Tropic.Step.cmp_z _ _ _ _ q40)
       have q43 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q9 2)
       have q45 := fun (q42 : Tropic.Good q9 false false q12) => Tropic.Op.scalePos _ _ _ _ q43 (Tropic.Step.of_zero _ _ true q42)
       have q49 := Tropic.Mag.ofUnit _ _ q15 _ (Tropic.Mag.negUnit _ _ _ q30)
       have q50 := Tropic.spot_intro q9 q16 9 (Scale.v accuracy) 19 rfl rfl
       have q52 := Tropic.Mag.ofUnit _ _ q27 _ (Tropic.Mag.negUnit _ _ _ q30)
       have q55 := fun (q53 : Tropic.Good q9 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q53)
       have q59 := @Iff.mp _ (¬Tropic.Cmp q9 q27 q15 q10) (@Iff.refl _) (@And.right _ _ (@Q_large _))
       have q60 := Tropic.checked q9 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 19 12))))) 19 rfl rfl
       have q62 := fun (q51 : Tropic.Cmp q9 q27 q14 q10) => have q56 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q16 8 q14 19 rfl rfl) _ _ (Tropic.spot_intro q9 q16 7 q10 19 rfl rfl) q51 q55 (Tropic.Mag.rootMark q9 q27) :);
         have q57 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q9 q16 8 q14 19 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q52 _ q56) (@Tropic.checked q9 q16 _ 19 rfl rfl) :); have q58 := (Tropic.Mag.weak _ _ _ _ _ _
         (Tropic.spot_intro q9 q16 12 q15 19 rfl rfl) _ _ (Tropic.spot_intro q9 q16 7 q10 19 rfl rfl) (@And.right _ _ (@QS_cmp _)) q23 q57 :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q16 7 q10 19 rfl rfl) _ _
         (Tropic.spot_intro q9 q16 12 q15 19 rfl rfl) q59 q24 _ q58 q60 :); (Tropic.Mag.finish _ _ q61 :)
       have q63 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q9 q16 8 q14 19 rfl rfl) _ _ q50 (Tropic.Step.cost_ub _ _ q62) q55 (Tropic.Mag.twoMark q9 q15)
       have q65 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q16 13 2 19 rfl rfl) _ _ (Tropic.spot_intro q9 q16 7 q10 19 rfl rfl) _ _ (Tropic.Op.castRow q9 2)
       have q66 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q9 q16 _ (@Tropic.Lin.rzNeg q9 q16 _ (@Tropic.Lin.rscale q9 q16 q12 _ (Tropic.spot_intro q9 q16 1 q12 19 rfl rfl) q10 _
         (Tropic.spot_intro q9 q16 7 q10 19 rfl rfl) 2 1 q43)) 2) _ (@Tropic.Lin.radd q9 q16 _ _ (@Tropic.spot_intro q9 q16 14 _ 19 rfl rfl) _ _ q50 _ _ (Tropic.spot_intro q9 q16 13 2 19 rfl rfl) (@Tropic.Op.subRow q9 _ _))
       have q67 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q65 _ q66)
       have q68 := Tropic.spot_intro q9 q16 14 (Tropic.Op.sub q9 2 (Scale.v accuracy)) 19 rfl rfl
       have q69 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 2 (Scale.v accuracy))) (Tropic.Op.leSub q9 2 (Scale.v accuracy)) (Scale.two_le (QS 503000000))
       have q72 := fun (q64 : ¬Tropic.Promo q9 true q12 (Scale.v accuracy)) => have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q50 q64) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 19 14))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q68 q69) :); (Tropic.Lin.finish q9 q16 true q12 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q9 q16 1 q12 19 rfl rfl) (Tropic.Pack.plus
                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                (Tropic.Pack.spot (Nat.pow 19 7)) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                (Tropic.Pack.spot (Nat.pow 19 1)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 7)) 1)))) 2) (Tropic.Pack.plus
                                                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))))))
                                                                                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14)))))
                                                                                                (Tropic.Lin.plus _ _ _ _ _ q67 _ q70) 3 (@Tropic.checked q9 q16 _ 19 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q43) :)
       have q73 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q72)
       have q74 := Tropic.Mag.weak _ _ _ _ _ _ q50 _ _ (Tropic.spot_intro q9 q16 7 q10 19 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q27 _ _ q73 q45) (Tropic.Mag.rootMark q9 q15)
       have q75 := Tropic.Mag.plus _ _ _ _ q49 _ (Tropic.Mag.plus _ _ _ _ q63 _ q74)
       have q76 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q9 q16 8 q14 19 rfl rfl) _ q75 (@Tropic.checked q9 q16 _ 19 rfl rfl)
       have q78 := Tropic.Mag.ofUnit _ _ q15 _ q30
       have q84 := Tropic.checked q9 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 7)) 1)))
         (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) 2)) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) 1))) 19 rfl rfl
       have q86 := fun (q80 : ¬Tropic.Cmp q9 q27 q10 q12) => have q81 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q16 1 q12 19 rfl rfl) q80 :); have q82 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 19 1))) q81 2 :); have q83 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q16 _ q10 _ (@Tropic.Lin.rscale q9 q16 q12 _ (Tropic.spot_intro q9 q16 1 q12 19 rfl rfl) q10 _
         (Tropic.spot_intro q9 q16 7 q10 19 rfl rfl) 2 1 q43)) _ q82 :); (Tropic.Lin.finish q9 q16 true q10 true (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.spot_intro q9 q16 7 q10 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 7)) 1))) (Tropic.Pack.times
                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) 2)) q83 0 q84 (Tropic.Step.pos_one q9) :)
       have q87 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q16 7 q10 19 rfl rfl) _ _ (Tropic.spot_intro q9 q16 1 q12 19 rfl rfl) (Classical.byContradiction q86) q24 (Tropic.Mag.twoMark q9 q15)
       have q91 := Tropic.checked q9 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7))
         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))))) (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 19 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))))) 19 rfl rfl
       have q121 := Tropic.checked q9 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 19 18)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot
         (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 18)))) (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))))))) 19 rfl rfl
       have q125 := Tropic.spot_intro q9 q16 2 (Tropic.Op.sub q9 (1 / 2) q3) 19 rfl rfl
       have q126 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (1 / 2) q3)) (Tropic.Op.leSub q9 (1 / 2) q3) (@And.left _ _ hlog_two)
       have q129 := fun (q1 : ¬q5 ≤ q7) => have q99 := (fun (q97 : ¬Tropic.Good q9 true false (Tropic.Op.sub q9 q5 q7)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q9 q5 q7) (@Tropic.Step.sign_cover q9 _ q97)) :);
         have q100 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q9 q16 17 _ 19 rfl rfl) (Classical.byContradiction q99) :); have q123 := (fun (q20 : Tropic.Promo q9 true q12 q3) => have q46 := (Tropic.Step.cmp_link _ q27 _ _
         (Tropic.Step.promo_cmp _ _ _ _ q20) q45 :); have q47 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q16 6 q6 19 rfl rfl) _ _ (Tropic.spot_intro q9 q16 3 q3 19 rfl rfl) _ _ (Tropic.spot_intro q9 q16 10 q7 19 rfl rfl) rfl
         (Tropic.Step.prod_nz q9 q6 q3 q7 rfl q41 q46) :); have q48 := (Tropic.Mag.ofUnit _ _ q15 _ (Tropic.Mag.negUnit _ _ _ q47) :); have q93 := (fun (q29 : Tropic.Promo q9 true q7 (hlog (hnatCast (HFinset.card m) + 1))) =>
         have q77 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q9 q16 11 _ 19 rfl rfl) _ _ (Tropic.spot_intro q9 q16 7 q10 19 rfl rfl) fee (@Tropic.Step.cmp_link q9 q27 q7 _ (@Tropic.Step.promo_cmp q9 q7 _ _ q29)
         (Tropic.Step.prod_nz q9 q6 q3 q7 rfl q41 q46)) q76 :); have q79 := (Tropic.Mag.plus _ _ _ _ q48 _ q77 :); have q88 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 q16 q15 q27 q7 _ (Tropic.spot_intro q9 q16 10 q7 19 rfl rfl) _ _
         (@Tropic.spot_intro q9 q16 11 _ 19 rfl rfl) (@Tropic.Step.promo_cmp q9 q7 _ _ q29) (Tropic.Step.prod_nz q9 q6 q3 q7 rfl q41 q46) (Tropic.Mag.twoMark q9 q15)) _ q87 :); have q89 := (Tropic.Mag.plus _ _ _ _
         (@Tropic.Mag.plus q9 q16 q15 _ (@Tropic.Mag.weak q9 q16 q15 q27 q13 _ (Tropic.spot_intro q9 q16 5 q13 19 rfl rfl) q6 _ (Tropic.spot_intro q9 q16 6 q6 19 rfl rfl) (Classical.byContradiction q38) (Tropic.Step.cmp_z _ _ _ _ q40)
         (Tropic.Mag.twoMark q9 q15)) _ (@Tropic.Mag.weak q9 q16 q15 q27 q12 _ (Tropic.spot_intro q9 q16 1 q12 19 rfl rfl) q3 _ (Tropic.spot_intro q9 q16 3 q3 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q20) q45
         (Tropic.Mag.twoMark q9 q15))) _ q88 :); have q90 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q78 _ q79) _ q89 :); have q92 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q16 7 q10 19 rfl rfl) _ _
         (Tropic.spot_intro q9 q16 5 q13 19 rfl rfl) q40 q24 _ q90 q91 :); (Tropic.Mag.finish _ _ q92 :) :); have q94 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q9 q16 11 _ 19 rfl rfl) q93 :);
         have q95 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q28) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) q94 :); have q105 := (fun (q103 : ¬Tropic.Good q9 true false q3) =>
         Tropic.Step.promo_sign _ _ _ _ q20 (Tropic.Step.sign_cover _ _ q103) :); have q106 := (Tropic.Step.prod_sign q9 q6 q3 q7 rfl false false (trop_hnatCast (QN 504000000)) (Classical.byContradiction q105) :); have q108 := (fun
         (q102 : Tropic.Good q9 true true q7) => Tropic.Step.prod_nz q9 q6 q3 q7 rfl q41 q46 (Tropic.Step.sign_zero _ _ q106 q102) :); have q110 := (fun (q26 : ¬Tropic.Cmp q9 q27 q7 q4) => have q96 := (Tropic.Lin.ofSmall _ _ true _ true _ _
         (Tropic.spot_intro q9 q16 15 q4 19 rfl rfl) q26 :); have q101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15))) q96 (Tropic.Pack.spot (Nat.pow 19 17)) q100 :); (Tropic.Lin.finish q9 q16 true q7 true
         (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.spot_intro q9 q16 10 q7 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.spot
         (Nat.pow 19 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 17)) (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 19 16)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15))) (Tropic.Pack.spot (Nat.pow 19 17))))
         (Tropic.Lin.plus _ _ _ _ _ q95 _ q101) 0 (@Tropic.checked q9 q16 _ 19 rfl rfl) q108 :) :); have q111 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q110) (Tropic.Step.prod_nz q9 q6 q3 q7 rfl q41 q46) :);
         have q112 := (Tropic.Mag.ofMul _ _ _ _ q25 _ _ (Tropic.spot_intro q9 q16 3 q3 19 rfl rfl) _ _ (Tropic.spot_intro q9 q16 15 q4 19 rfl rfl) rfl q111 :); have q113 := (Tropic.Mag.ofUnit _ _ q15 _ q112 :); have q117 := (fun
         (q114 : Tropic.Good q9 false false (hnatCast (hcard I))) => have q115 := (Tropic.Step.prod_left q9 (hnatCast (hcard I)) q3 q4 rfl q114 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q110)
         (Tropic.Step.prod_nz q9 q6 q3 q7 rfl q41 q46) q115 :) :); have q118 := (Tropic.Mag.weak _ _ _ _ _ _ q25 _ _ (Tropic.spot_intro q9 q16 7 q10 19 rfl rfl) small q117 q76 :); have q119 := (Tropic.Mag.plus _ _ _ _ q118 _
         (@Tropic.Mag.plus q9 q16 q15 _ (@Tropic.Mag.weak q9 q16 q15 q27 q13 _ (Tropic.spot_intro q9 q16 5 q13 19 rfl rfl) q6 _ (Tropic.spot_intro q9 q16 6 q6 19 rfl rfl) (Classical.byContradiction q38) (Tropic.Step.cmp_z _ _ _ _ q40)
         (Tropic.Mag.twoMark q9 q15)) _ (@Tropic.Mag.weak q9 q16 q15 q27 q7 _ (Tropic.spot_intro q9 q16 10 q7 19 rfl rfl) q4 _ (Tropic.spot_intro q9 q16 15 q4 19 rfl rfl) (Classical.byContradiction q110)
         (Tropic.Step.prod_nz q9 q6 q3 q7 rfl q41 q46) (Tropic.Mag.twoMark q9 q15))) :); have q120 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q113 _ q48) _ q119 :); have q122 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (Tropic.spot_intro q9 q16 7 q10 19 rfl rfl) _ _ (Tropic.spot_intro q9 q16 5 q13 19 rfl rfl) q40 q24 _ q120 q121 :); (Tropic.Mag.finish _ _ q122 :) :); have q124 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
         (Tropic.spot_intro q9 q16 3 q3 19 rfl rfl) q123 :); have q127 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q124 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))
         (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q125 q126) :); (Tropic.Lin.finish q9 q16 true q12 true (Tropic.Pack.spot (Nat.pow 19 1)) (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q127) 0 (@Tropic.checked q9 q16 _ 19 rfl rfl)
                                                              (Tropic.Op.scalePos _ _ _ _ q43) :)
       exact Classical.byContradiction q129)
    (suffices qqq0 : ∀ {I : Type} (m : Finset ((I → Bool) ≃ (I → Bool))) (capture : ℕ), Real.log (Nat.cast (Finset.card m) + OfNat.ofNat (nat_lit 1)) + Nat.cast (Nat.card I) * Real.log (Nat.cast (nat_lit 2)) ≤ Nat.cast capture * Real.log
       (Nat.cast (nat_lit 2)) → Finset.card m * Nat.cast (nat_lit 2) ^ Nat.card I ≤ Nat.cast (nat_lit 2) ^ capture from (by
        set_option backward.isDefEq.respectTransparency false in
        let qq4 := GermKit.U.standard Type
        let qq11 := HPerm (Packet I)
        let qq19 := fixed ℝ
        let qq20 := HFinset.card m
        let qq21 : (Hy ℝ) := hnatCast qq20 + 1
        let qq22 := hlog qq21
        have qq23 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let qq24 := hlog 2
        let qq25 := hnatCast (hcard I) * qq24
        have qq26 := @instAddHy._proof_1 ℝ Real.instAdd (hnatCast qq20) 1
        have qq43 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast (hcard I)) qq24
        have qq54 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast tracks) qq24
        let qq63 : (NSA.Obj.El (fixed ℕ)) := 2 ^ hcard I
        have qq90 := fun (qq1 : ShelfModel.Stage) => have qq88 := (fun (qq2 : ShelfModel.Sample → Type) (qq3 : Rep qq1 I qq2) => have qq5 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ qq2
          (@Transfer.Prog.models_empty qq1) qq3 :); have qq6 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ Bit _ (fun i => Bool) qq5 (@Transfer.tr_std qq1 Type Bool) :); have qq7 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ qq6 :); have qq8 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ (Packet I) _ (fun i => qq2 i → Bool) (@Transfer.Prog.models_empty qq1) qq7 :); have qq9 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _
          (Packet I) _ (fun i => qq2 i → Bool) qq8 qq7 :); have qq10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ qq9 :); have qq12 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ qq11 _ (fun i =>
          (qq2 i → Bool) ≃ (qq2 i → Bool)) (@Transfer.Prog.models_empty qq1) qq10 :); have qq13 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ qq12 :); have qq87 := (fun (qq14 : Reidx qq1)
          (qq15 : (i : ShelfModel.Sample) → Finset ((qq2 (qq14.run i) → Bool) ≃ (qq2 (qq14.run i) → Bool))) (qq16 : Rep qq14.stage m qq15) => have qq27 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ (fun i => qq2 (qq14.run i))
          (@Transfer.Prog.models_empty qq14.stage) (Rep.reidx qq3 qq14) :); have qq28 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ Bit _ (fun i => Bool) qq27 (@Transfer.tr_std qq14.stage Type Bool) :);
          have qq29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq28 :); have qq30 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ (Packet I) _ (fun i => qq2 (qq14.run i) → Bool)
          (@Transfer.Prog.models_empty qq14.stage) qq29 :); have qq31 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ (Packet I) _ (fun i => qq2 (qq14.run i) → Bool) qq30 qq29 :); have qq32 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 ≃ ρ.2) _ _ qq31 :); have qq33 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ qq11 _ (fun i => (qq2 (qq14.run i) → Bool) ≃ (qq2 (qq14.run i) → Bool)) (@Transfer.Prog.models_empty qq14.stage) qq32 :);
          have qq34 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset qq11) _ m _ qq15 qq33 qq16 :); have qq35 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 qq11 m) _ qq34 :);
          have qq36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq20 _ (fun i => Finset.card (qq15 i)) (@Transfer.Prog.models_empty qq14.stage) qq35 :); have qq37 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast qq20) _ qq36 :); have qq38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq19 _ (hnatCast qq20) _ (fun i => Nat.cast (Finset.card (qq15 i))) (@Transfer.Prog.models_empty qq14.stage) qq37 :);
          have qq39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq19 _ 1 _ (fun i => 1) qq38 (@Transfer.tr_std qq14.stage ℝ 1) :); have qq40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq19 _ qq21 _ (fun i => Nat.cast (Finset.card
          (qq15 i)) + 1) (@Transfer.Prog.models_empty qq14.stage) (Transfer.Prog.rep_read _ _ _ _ _ qq26 _ qq39) :); have qq41 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 qq21) _ qq40 :); have qq42 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) qq19 _ qq22 _ (fun i => Real.log (Nat.cast (Finset.card (qq15 i)) + 1)) (@Transfer.Prog.models_empty qq14.stage) qq41 :); have qq44 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ qq27 :);
          have qq45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard I) _ (fun i => Nat.card (qq2 (qq14.run i))) (@Transfer.Prog.models_empty qq14.stage) qq44 :); have qq46 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast (hcard I)) _ qq45 :); have qq47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq19 _ (hnatCast (hcard I)) _ (fun i => Nat.cast (Nat.card (qq2 (qq14.run i))))
          (@Transfer.Prog.models_empty qq14.stage) qq46 :); have qq48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq19 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty qq14.stage) (@Transfer.tr_std qq14.stage ℝ (Nat.cast 2)) :);
          have qq49 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 2) _ qq48 :); have qq50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq19 _ qq24 _ (fun i => Real.log (Nat.cast 2)) qq47 qq49 :);
          have qq51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq19 _ qq25 _ (fun i => Nat.cast (Nat.card (qq2 (qq14.run i))) * Real.log (Nat.cast 2)) qq42 (Transfer.Prog.rep_read _ _ _ _ _ qq43 _ qq50) :);
          have qq52 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd qq22 qq25) _ qq51 :); have qq53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq19 _ (qq22 + qq25) _ (fun i => Real.log (Nat.cast (Finset.card
          (qq15 i)) + 1) + Nat.cast (Nat.card (qq2 (qq14.run i))) * Real.log (Nat.cast 2)) (@Transfer.Prog.models_empty qq14.stage) qq52 :); have qq85 := (fun (qq17 : ShelfModel.Sample → ℕ) (qq18 : Rep qq14.stage (QN 504000000) qq17) =>
          have qq55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ tracks _ qq17 (@Transfer.Prog.models_empty qq14.stage) qq18 :); have qq56 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast tracks) _ qq55 :); have qq57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq19 _ (hnatCast tracks) _ (fun i => Nat.cast (qq17 i)) (@Transfer.Prog.models_empty qq14.stage) qq56 :);
          have qq58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq19 _ qq24 _ (fun i => Real.log (Nat.cast 2)) qq57 qq49 :); have qq59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq19 _ (hnatCast tracks * qq24) _ (fun i => Nat.cast
          (qq17 i) * Real.log (Nat.cast 2)) qq53 (Transfer.Prog.rep_read _ _ _ _ _ qq54 _ qq58) :); have qq60 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq59 :); have qq84 := (fun (qq61 : Reidx qq14.stage)
          (qq62 : ∀ (i : ShelfModel.Sample), Real.log (Nat.cast (Finset.card (qq15 (qq61.run i))) + 1) + Nat.cast (Nat.card (qq2 (qq14.run (qq61.run i)))) * Real.log (Nat.cast 2) ≤ Nat.cast (qq17 (qq61.run i)) * Real.log (Nat.cast 2)) =>
          have qq64 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ I _ (fun i => qq2 (qq14.run (qq61.run i))) (@Transfer.Prog.models_empty qq61.stage) (Rep.reidx (Rep.reidx qq3 qq14) qq61) :);
          have qq65 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ Bit _ (fun i => Bool) qq64 (@Transfer.tr_std qq61.stage Type Bool) :); have qq66 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq65 :);
          have qq67 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ (Packet I) _ (fun i => qq2 (qq14.run (qq61.run i)) → Bool) (@Transfer.Prog.models_empty qq61.stage) qq66 :); have qq68 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) qq4 _ (Packet I) _ (fun i => qq2 (qq14.run (qq61.run i)) → Bool) qq67 qq66 :); have qq69 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ qq68 :); have qq70 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) qq4 _ qq11 _ (fun i => (qq2 (qq14.run (qq61.run i)) → Bool) ≃ (qq2 (qq14.run (qq61.run i)) → Bool)) (@Transfer.Prog.models_empty qq61.stage) qq69 :); have qq71 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2)
          (HFinset qq11) _ m _ (fun i => qq15 (qq61.run i)) qq70 (@Rep.reidx _ _ _ m qq15 qq16 qq61) :); have qq72 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 qq11 m) _ qq71 :); have qq73 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ qq20 _ (fun i => Finset.card (qq15 (qq61.run i))) (@Transfer.Prog.models_empty qq61.stage) qq72 :); have qq74 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 (hcard I)) _
          (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq61.stage) (@Transfer.tr_std _ ℕ _)) (@Transfer.Prog.rep_read _ _ _ _ _ _
          (hcard._proof_1 I) _ qq64)) :); have qq75 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq63 _ ((fun i => Nat.cast 2 ^ Nat.card (qq2 (qq14.run (qq61.run i))) : (ShelfModel.Sample → ℕ)) :) qq73 qq74 :);
          have qq76 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat qq20 qq63) _ qq75 :); have qq77 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (qq20 * qq63) _ (fun i => Finset.card (qq15
          (qq61.run i)) * Nat.cast 2 ^ Nat.card (qq2 (qq14.run (qq61.run i))) :) (@Transfer.Prog.models_empty qq61.stage) qq76 :); have qq78 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 tracks) _
          (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq61.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx _ _ _ _ qq17 qq18 qq61)) :);
          have qq79 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((2 ^ tracks : (NSA.Obj.El (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ qq17 (qq61.run i) : (ShelfModel.Sample → ℕ)) :) qq77 qq78 :);
          have qq80 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq79 :); have qq82 := (fun (qq81 : ShelfModel.Sample) => qqq0 _ _ (qq62 qq81) :); (Transfer.doneBase qq61.stage _ (Transfer.finish _ _ qq80 qq82) :) :);
          (Transfer.dischargeProof _ _ _ q _ qq60 qq84 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq14.stage Type ℕ) qq85 :) :); (Transfer.discharge _ _ (Menu I) _ _ qq13 qq87 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq88 :)
        exact Transfer.doneClose _ _ qq90); rename_i qqc0; clear I compile qqc0 small m fee q; intro I m capture q)
    apply le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    rw [← Nat.cast_le (α:=ℝ)]
    push_cast
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    exact q
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 := tracks + 1
     let q3 := tracks * q2 + hcard I
     let q5 := fixed ℝ
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := NSA.Obj.El q5, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q8 := Tropic.Step.two q7
     let q9 := Q 504000000
     let q10 : (Hy ℝ) := hnatCast (QN 504000000)
     let q11 := Tropic.Step.zero q7
     let q12 := @Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q9 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7))
     have q13 := @Cash.Proof.cLeaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q14 := @Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q10 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7)))
     have q15 := @Cash.Proof.azl (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q14
     have q16 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q13 q15
     have q17 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q10 q9) (Tropic.X.NF.atom q7 q10) (Tropic.X.NF.atom q7 q9) q16
     have q18 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q10 q9) (@QN_cast _))
     have q20 := @Cash.Proof.cLeaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q10 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q21 := @Cash.Proof.cLeaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q10 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q22 := @Cash.Proof.azr (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q12)
     have q23 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q21 q22
     have q27 := fun (q4 : ¬Tropic.Cmp q7 q8 q9 q10) => have q19 := (Tropic.X.D.small q7 true q9 true q10 q14 (Tropic.X.NF.atom q7 q10) q4 :); have q24 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q19 q20)
       (Tropic.X.D.good _ _ q9 _ _ _ q17 q18) q23 :); have q25 := (Tropic.X.D.doneNeg _ _ _ _ _ q24 (Tropic.X.NF.atom q7 q9) q13 :);
       (@Iff.mp (0 < q9) (¬Tropic.Good q7 true true q9) (Tropic.Op.ltNot q7 q11 q9) (@And.left _ _ (@Q_large _)) q25 :)
     have q28 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 504000000 rfl
     let q29 := Q 503000000
     let q30 := Tropic.Step.one q7
     have q31 := @Iff.mp _ (¬Tropic.Cmp q7 q29 q9 q30) (@Iff.refl _) (Q_gap q28)
     have q32 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q31)
     have q35 := fun (q33 : ¬Tropic.Good q7 true false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q7 true true q9) (Tropic.Op.ltNot q7 q11 q9) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q33)
     let q36 := Tropic.Op.mul q7 q10 q9
     have q37 := Tropic.Step.prod_sign q7 q10 q9 q36 (@Eq.refl (NSA.Obj.El q5) q36) false false (Cash.NSARules.nat_nonneg (QN 504000000)) (Classical.byContradiction q35)
     have q41 := fun (q39 : Tropic.Good q7 false false q29) => @Iff.mp (0 < q29) (¬Tropic.Good q7 true true q29) (Tropic.Op.ltNot q7 q11 q29) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q7 q29 true q39)
     let q42 := Scale.v (QS 503000000)
     have q43 := Tropic.Step.cmp_link q7 q42 q29 q30 (@And.right _ _ (@QS_cmp _)) q41
     let q44 := Q 506000000
     let q45 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q8 q29) q9) q44
     have q46 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q45)
     have q47 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q46)
     let q48 := Q 509700000
     let q49 : (Hy ℝ) := hnatCast q2
     let q50 := hnatCast tracks * q49
     let q51 : (Hy ℝ) := hnatCast (hcard Block)
     let q52 : (Hy ℝ) := hnatCast (hcard Pairing)
     let q53 := q51 * q52
     let q54 : (Hy ℝ) := hnatCast tracks + hnatCast 1
     let q55 : (Hy ℝ) := hnatCast (QN 506000000)
     let q56 := Tropic.Step.cost q7 q42
     let q57 : (Hy ℝ) := hnatCast (hcard I)
     have q58 := Tropic.spot_intro q7 ({ base := 33, env := Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q30) fun h => q29) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q29) fun h => q9))
                                           (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q9) fun h => q44) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q44) (Tropic.fork q7 7 (fun h => q48) fun h => q10))))
                                           (Tropic.fork q7 13 (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => q49) fun h => q50) (Tropic.fork q7 11 (fun h => q51) (Tropic.fork q7 12 (fun h => q52) fun h => q53))) (Tropic.fork q7 15
       (Tropic.fork q7 14 (fun h => q54) fun h => q55) (Tropic.fork q7 16 (fun h => q56) (Tropic.fork q7 17 (fun h => q42) fun h => q57)))) }) 2 (Tropic.Step.cost q7 q29) 33 rfl rfl
     have q59 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q58 q47) _ (@Tropic.Mag.weak q7 _ q45 q8 q29 _ (@Tropic.spot_intro q7 _ 1 q29 33 rfl rfl) _ _ q58 (@Tropic.Step.cost_lb q7 q29) q41 (@Tropic.Mag.leftMark q7 q45 q8 q29
       (Tropic.Mag.leftMark _ _ _ _ q46)))
     have q60 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 0 q30 33 rfl rfl))) _ q59
     have q61 := Tropic.spot_intro q7 ({ base := 33, env := Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q30) fun h => q29) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q29) fun h => q9))
                                           (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q9) fun h => q44) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q44) (Tropic.fork q7 7 (fun h => q48) fun h => q10))))
                                           (Tropic.fork q7 13 (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => q49) fun h => q50) (Tropic.fork q7 11 (fun h => q51) (Tropic.fork q7 12 (fun h => q52) fun h => q53))) (Tropic.fork q7 15
       (Tropic.fork q7 14 (fun h => q54) fun h => q55) (Tropic.fork q7 16 (fun h => q56) (Tropic.fork q7 17 (fun h => q42) fun h => q57)))) }) 0 q30 33 rfl rfl
     have q62 := Tropic.spot_intro q7 ({ base := 33, env := Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q30) fun h => q29) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q29) fun h => q9))
                                           (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q9) fun h => q44) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q44) (Tropic.fork q7 7 (fun h => q48) fun h => q10))))
                                           (Tropic.fork q7 13 (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => q49) fun h => q50) (Tropic.fork q7 11 (fun h => q51) (Tropic.fork q7 12 (fun h => q52) fun h => q53))) (Tropic.fork q7 15
       (Tropic.fork q7 14 (fun h => q54) fun h => q55) (Tropic.fork q7 16 (fun h => q56) (Tropic.fork q7 17 (fun h => q42) fun h => q57)))) }) 1 q29 33 rfl rfl
     have q63 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q29 q30) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q64 := Tropic.checked q7 ({ base := 33, env := Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q30) fun h => q29) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q29) fun h => q9))
                                        (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q9) fun h => q44) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q44) (Tropic.fork q7 7 (fun h => q48) fun h => q10))))
                                        (Tropic.fork q7 13 (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => q49) fun h => q50) (Tropic.fork q7 11 (fun h => q51) (Tropic.fork q7 12 (fun h => q52) fun h => q53))) (Tropic.fork q7 15
       (Tropic.fork q7 14 (fun h => q54) fun h => q55) (Tropic.fork q7 16 (fun h => q56) (Tropic.fork q7 17 (fun h => q42) fun h => q57)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 33 1))))))) 33 rfl rfl
     have q65 := Tropic.Mag.forceOut _ _ _ _ _ _ q61 _ _ q62 q63 q43 _ q60 q64
     have q66 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q45 _ (@Tropic.Mag.ofOne q7 _ _ q61)) _ (@Tropic.Mag.plus q7 _ q45 _ (@Tropic.Mag.marked q7 _ q45 q9 _ (@Tropic.spot_intro q7 _ 4 _ 33 rfl rfl)
       (@Tropic.Mag.rightMark q7 q45 _ q9 q46)) _ (@Tropic.Mag.weak q7 _ q45 q8 q9 _ (@Tropic.spot_intro q7 _ 3 q9 33 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 4 _ 33 rfl rfl) (@Tropic.Step.cost_lb q7 q9) (Tropic.Step.cmp_z _ _ _ _ q31)
       (@Tropic.Mag.leftMark q7 q45 q8 q29 (Tropic.Mag.leftMark _ _ _ _ q46))))
     have q67 := Tropic.Mag.forceOut _ _ _ _ _ _ q61 _ _ (@Tropic.spot_intro q7 _ 3 q9 33 rfl rfl) q31 q43 _ q66 (@Tropic.checked q7 _ _ 33 rfl rfl)
     have q68 := @Nat.le_of_ble_eq_true (Nat.succ 504000000) 506000000 rfl
     have q69 := @Iff.mp _ (¬Tropic.Cmp q7 q9 q44 q30) (@Iff.refl _) (Q_gap q68)
     have q70 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q46)
     have q71 := Tropic.spot_intro q7 ({ base := 33, env := Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q30) fun h => q29) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q29) fun h => q9))
                                           (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q9) fun h => q44) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q44) (Tropic.fork q7 7 (fun h => q48) fun h => q10))))
                                           (Tropic.fork q7 13 (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => q49) fun h => q50) (Tropic.fork q7 11 (fun h => q51) (Tropic.fork q7 12 (fun h => q52) fun h => q53))) (Tropic.fork q7 15
       (Tropic.fork q7 14 (fun h => q54) fun h => q55) (Tropic.fork q7 16 (fun h => q56) (Tropic.fork q7 17 (fun h => q42) fun h => q57)))) }) 5 q44 33 rfl rfl
     have q72 := Tropic.spot_intro q7 ({ base := 33, env := Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q30) fun h => q29) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q29) fun h => q9))
                                           (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q9) fun h => q44) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q44) (Tropic.fork q7 7 (fun h => q48) fun h => q10))))
                                           (Tropic.fork q7 13 (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => q49) fun h => q50) (Tropic.fork q7 11 (fun h => q51) (Tropic.fork q7 12 (fun h => q52) fun h => q53))) (Tropic.fork q7 15
       (Tropic.fork q7 14 (fun h => q54) fun h => q55) (Tropic.fork q7 16 (fun h => q56) (Tropic.fork q7 17 (fun h => q42) fun h => q57)))) }) 6 (Tropic.Step.cost q7 q44) 33 rfl rfl
     have q73 := Tropic.Mag.weak _ _ _ q8 _ _ q71 _ _ q72 (Tropic.Step.cost_lb q7 q44) (Tropic.Step.cmp_z _ _ _ _ q69) q70
     have q74 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ q45 q44 _ (@Tropic.spot_intro q7 _ 6 _ 33 rfl rfl) (@Tropic.Mag.rightMark q7 q45 _ q44 (Tropic.Mag.rootMark q7 q45))) _ q73
     have q75 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q45 _ (@Tropic.Mag.ofOne q7 _ _ q61)) _ q74
     have q76 := Tropic.checked q7 ({ base := 33, env := Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q30) fun h => q29) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q29) fun h => q9))
                                        (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q9) fun h => q44) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q44) (Tropic.fork q7 7 (fun h => q48) fun h => q10))))
                                        (Tropic.fork q7 13 (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => q49) fun h => q50) (Tropic.fork q7 11 (fun h => q51) (Tropic.fork q7 12 (fun h => q52) fun h => q53))) (Tropic.fork q7 15
       (Tropic.fork q7 14 (fun h => q54) fun h => q55) (Tropic.fork q7 16 (fun h => q56) (Tropic.fork q7 17 (fun h => q42) fun h => q57)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 33 5))))))) 33 rfl rfl
     have q77 := Tropic.Mag.forceOut _ _ _ _ _ _ q61 _ _ q71 q69 q43 _ q75 q76
     have q78 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q65 q67) q77
     have q81 := @Cash.Proof.epsL (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7))
     have q82 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q81 rfl
     have q83 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q84 := Tropic.X.NF.scale q7 q30 2 (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7))) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨2, 0, 0⟩)
       (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7))) 0 2 1 0 rfl (Tropic.Op.castRow q7 2) (Tropic.X.NF.one q7) q82
     have q87 := fun (q85 : ¬Tropic.Good q7 true false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q7 2) (Tropic.Step.sign_cover _ _ q85)
     have q88 := Tropic.X.D.good _ _ q30 _ _ _ q84 (Classical.byContradiction q87)
     have q89 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q81 rfl
     have q90 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q88 q89) (Tropic.X.NF.one q7)
     have q91 := Tropic.X.D.good _ _ q9 _ q30 _ (Tropic.X.NF.one q7) q90
     let q92 := @Cash.Proof.node (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7))) q14
     have q93 := Tropic.Op.aliasEq q7 (hnatCast 1) q30 Cash.NSARules.nat_one
     have q94 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q81 rfl
     have q95 := Tropic.X.NF.scale q7 q30 (hnatCast 1) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7))) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7)
       (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7))) 0 1 0 0 rfl q93 (Tropic.X.NF.one q7) q94
     have q96 := @Cash.Proof.ajs (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q14 (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7)))
     have q97 := Tropic.X.NF.add q7 q10 (hnatCast 1) q54 q14 (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7))) q92 rfl (Tropic.X.NF.atom q7 q10) q95 q96
     have q98 := @Cash.Proof.cLeaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q99 := @Cash.Proof.azl (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.z (NSA.Obj.El q5) (Tropic.X.NF.setup q7))
     have q100 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q98 q20 q99
     have q102 := @Cash.Proof.aj (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7))) (@Cash.Proof.leaf (NSA.Obj.El q5)
       (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q12)
     have q103 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q23 q102
     have q105 := @Cash.Proof.azl (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q12)
     have q106 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q98 q105
     have q109 := fun (q80 : ¬Tropic.Cmp q7 q8 q9 q54) => have q101 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small q7 true q9 true q54 q92 q97 q80) q100 :); have q104 := (Tropic.X.D.plus _ _ _ _ _ _ q101
       (Tropic.X.D.good _ _ q9 _ _ _ q17 q18) q103 :); have q107 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q91 q104 q106) (Tropic.X.NF.atom q7 q9) q13 :);
       (@Iff.mp (0 < q9) (¬Tropic.Good q7 true true q9) (Tropic.Op.ltNot q7 q11 q9) (@And.left _ _ (@Q_large _)) q107 :)
     have q110 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q109) (Tropic.Step.cmp_z _ _ _ _ q31)
     have q111 := Tropic.Op.aliasEq q7 q49 q54 (Cash.NSARules.nat_add tracks 1)
     have q112 := @Cash.Proof.aj (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7))) q14
     have q113 := @Cash.Proof.epsL (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q10 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7)))
     have q114 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q113 (@Eq.refl Bool true)
     have q115 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q94 q114 q112
     have q116 := Tropic.X.NF.scale q7 q54 q49 q92 q92 0 1 0 0 rfl q111 q97 q115
     have q117 := Tropic.X.D.good q7 true q54 false q49 q92 q116 (trop_hnatCast q2)
     let q118 := Tropic.Op.mul q7 q54 q9
     have q119 := Tropic.Step.prod_sign _ _ _ q118 rfl _ _ (Tropic.X.D.donePos _ _ _ _ q117 q97) (Classical.byContradiction q35)
     have q121 := @Cash.Proof.cLeaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q122 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q121 q21 q99
     have q126 := fun (q79 : Tropic.Good q7 false false q49) => have q120 := (Tropic.X.D.good q7 true q54 true q49 q92 q116 (Tropic.Step.of_zero q7 q49 true q79) :); have q123 := (Tropic.X.D.doneNeg _ _ _ _ _
       (Tropic.X.D.negate _ _ _ _ _ q120 q100) q97 q122 :); have q124 := (Tropic.Step.prod_sign _ _ _ q118 rfl _ _ q123 (Classical.byContradiction q35) :);
       (Tropic.Step.prod_nz _ q54 q9 _ (@Eq.refl (NSA.Obj.El q5) q118) q110 (Tropic.Step.cmp_z _ _ _ _ q31) (Tropic.Step.sign_zero _ _ q119 q124) :)
     have q127 := Tropic.spot_intro q7 ({ base := 33, env := Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q30) fun h => q29) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q29) fun h => q9))
                                            (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q9) fun h => q44) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q44) (Tropic.fork q7 7 (fun h => q48) fun h => q10))))
                                            (Tropic.fork q7 13 (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => q49) fun h => q50) (Tropic.fork q7 11 (fun h => q51) (Tropic.fork q7 12 (fun h => q52) fun h => q53))) (Tropic.fork q7 15
       (Tropic.fork q7 14 (fun h => q54) fun h => q55) (Tropic.fork q7 16 (fun h => q56) (Tropic.fork q7 17 (fun h => q42) fun h => q57)))) }) 8 q10 33 rfl rfl
     have q128 := Tropic.spot_intro q7 ({ base := 33, env := Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q30) fun h => q29) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q29) fun h => q9))
                                            (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q9) fun h => q44) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q44) (Tropic.fork q7 7 (fun h => q48) fun h => q10))))
                                            (Tropic.fork q7 13 (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => q49) fun h => q50) (Tropic.fork q7 11 (fun h => q51) (Tropic.fork q7 12 (fun h => q52) fun h => q53))) (Tropic.fork q7 15
       (Tropic.fork q7 14 (fun h => q54) fun h => q55) (Tropic.fork q7 16 (fun h => q56) (Tropic.fork q7 17 (fun h => q42) fun h => q57)))) }) 9 q49 33 rfl rfl
     have q129 := Tropic.spot_intro q7 ({ base := 33, env := Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q30) fun h => q29) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q29) fun h => q9))
                                            (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q9) fun h => q44) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q44) (Tropic.fork q7 7 (fun h => q48) fun h => q10))))
                                            (Tropic.fork q7 13 (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => q49) fun h => q50) (Tropic.fork q7 11 (fun h => q51) (Tropic.fork q7 12 (fun h => q52) fun h => q53))) (Tropic.fork q7 15
       (Tropic.fork q7 14 (fun h => q54) fun h => q55) (Tropic.fork q7 16 (fun h => q56) (Tropic.fork q7 17 (fun h => q42) fun h => q57)))) }) 10 q50 33 rfl rfl
     have q130 := Tropic.Mag.ofMul _ _ _ _ q127 _ _ q128 _ _ q129 (@Eq.refl (NSA.Obj.El q5) q50) (Tropic.Step.prod_nz q7 q10 q49 q50 rfl q32 q126)
     have q132 := Tropic.Op.subRow q7 q51 (hnatCast (QN 509700000))
     have q133 := @Cash.Proof.cLeaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (hnatCast (QN 509700000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩)
       (⟨1, 0, 0⟩) rfl
     have q134 := @Cash.Proof.azr (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q51 (nat_lit 1) (@Cash.Proof.eps
       (NSA.Obj.El q5) (Tropic.X.NF.setup q7))))
     have q135 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q133 q134
     have q136 := Tropic.X.NF.sub _ _ _ _ _ _ _ q132 (Tropic.X.NF.atom q7 q51) (Tropic.X.NF.atom q7 (hnatCast (QN 509700000))) q135
     have q137 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q51 _) (@card_fin_cast _))
     have q138 := Tropic.Op.subRow q7 (hnatCast (QN 509700000)) q48
     have q139 := @Cash.Proof.cLeaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q48 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q140 := @Cash.Proof.azl (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (hnatCast (QN 509700000)) (nat_lit 1)
       (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7))))
     have q141 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q139 q140
     have q142 := Tropic.X.NF.sub _ _ _ _ _ _ _ q138 (Tropic.X.NF.atom q7 (hnatCast (QN 509700000))) (Tropic.X.NF.atom q7 q48) q141
     have q143 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ q48) (@QN_cast _))
     have q144 := @Cash.Proof.aj (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q48 (nat_lit 1) (@Cash.Proof.eps
       (NSA.Obj.El q5) (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q51 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q5)
       (Tropic.X.NF.setup q7))))
     have q145 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q135 q144
     have q146 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q48 _ _ _ q136 q137) (Tropic.X.D.good _ _ q48 _ _ _ q142 q143) q145
     have q147 := @Cash.Proof.cLeaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q51 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q149 := @Cash.Proof.cLeaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q51 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q150 := @Cash.Proof.azr (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q48 (nat_lit 1) (@Cash.Proof.eps
       (NSA.Obj.El q5) (Tropic.X.NF.setup q7))))
     have q151 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q149 q150
     have q155 := fun (q131 : ¬Tropic.Cmp q7 q8 q48 q51) => have q148 := (Tropic.X.D.small q7 true q48 true q51 (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q51
       (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7)))) (Tropic.X.NF.atom q7 q51) q131 :); have q152 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q148 q147) q146 q151 :);
       have q153 := (Tropic.X.D.doneNeg _ _ _ _ _ q152 (Tropic.X.NF.atom q7 q48) q139 :); (@Iff.mp (0 < q48) (¬Tropic.Good q7 true true q48) (Tropic.Op.ltNot q7 q11 q48) (@And.left _ _ (@Q_large _)) q153 :)
     have q156 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 509700000 rfl
     have q157 := @Iff.mp _ (¬Tropic.Cmp q7 q44 q48 q30) (@Iff.refl _) (Q_gap q156)
     have q158 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q155) (Tropic.Step.cmp_z _ _ _ _ q157)
     let q161 : (Hy ℝ) := hnatCast (hcard Bit)
     have q162 := @Cash.Proof.cLeaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7)) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q163 := @Cash.Proof.azl (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q161 (nat_lit 1) (@Cash.Proof.eps
       (NSA.Obj.El q5) (Tropic.X.NF.setup q7))))
     have q164 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q162 q163
     have q165 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q161 2) (Tropic.X.NF.atom q7 q161) q84 q164
     have q166 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q161 _) card_bit_cast)
     have q167 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 1⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) q81 rfl
     have q168 := @Cash.Proof.epsL (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q161 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7)))
     have q169 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q168 rfl
     have q170 := @Cash.Proof.aj (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7))) (@Cash.Proof.leaf (NSA.Obj.El q5)
       (Tropic.X.NF.setup q7) (⟨1, 0, 1⟩) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q161 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7))))
     have q171 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q167 q169 q170
     have q172 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q30 _ _ _ q165 q166) q171
     have q173 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q168 rfl
     have q175 := @Cash.Proof.cLeaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q161 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7))) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q176 := @Cash.Proof.azr (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7)))
     have q177 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q175 q176
     have q181 := fun (q160 : ¬Tropic.Cmp q7 q8 q30 q161) => have q174 := (Tropic.X.D.small q7 true q30 true q161 (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q5)
       (Tropic.X.NF.setup q7) q161 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7)))) (Tropic.X.NF.atom q7 q161) q160 :); have q178 := (Tropic.X.D.plus _ _ _ _ _ _
       (Tropic.X.D.scale _ _ _ _ _ _ _ _ q174 q173) q172 q177 :); have q179 := (Tropic.X.D.doneNeg _ _ _ _ _ q178 (Tropic.X.NF.one q7) q121 :);
       (Tropic.Step.cmp_link q7 q42 q29 q30 (@And.right _ _ (@QS_cmp _)) q41 (Tropic.Step.sign_zero _ _ q90 q179) :)
     have q182 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q181) q43
     have q184 := @Cash.Proof.cLeaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q44 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q185 := @Cash.Proof.azr (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q55 (nat_lit 1) (@Cash.Proof.eps
       (NSA.Obj.El q5) (Tropic.X.NF.setup q7))))
     have q186 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q184 q185
     have q187 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q55 q44) (Tropic.X.NF.atom q7 q55) (Tropic.X.NF.atom q7 q44) q186
     have q188 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 q55 q44)) (Tropic.Op.eqSub q7 q55 q44) (QN_cast 506000000)
     have q189 := @Cash.Proof.cLeaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q55 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q190 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q189 q184 q99
     have q191 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ false q44 true _ _ q187 q188) q190
     have q193 := @Cash.Proof.azl (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q44 (nat_lit 1) (@Cash.Proof.eps
       (NSA.Obj.El q5) (Tropic.X.NF.setup q7))))
     have q194 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q189 q193
     have q196 := fun (q183 : ¬Tropic.Cmp q7 q8 q44 q55) => have q192 := (Tropic.X.D.small q7 false q44 false q55 (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q5)
       (Tropic.X.NF.setup q7) q55 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7)))) (Tropic.X.NF.atom q7 q55) q183 :); have q195 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q192 q191 q194)
       (Tropic.X.NF.atom q7 q44) :); (Tropic.Step.cmp_z _ _ _ _ q69 q195 :)
     have q197 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q196) (Tropic.Step.cmp_z _ _ _ _ q69)
     let q198 : (Hy ℝ) := hnatCast (hcard Bank)
     let q199 := @Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q198 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7))
     have q200 := @Cash.Proof.epsL (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q199
     have q201 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q161 _ _ _ 1 q200
     have q202 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q201 rfl
     have q203 := Tropic.X.NF.mul q7 q161 q198 (q161 * q198) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q161 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q5)
       (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q199) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q161
       (nat_lit 1) q199)) (@Eq.refl (NSA.Obj.El q5) (q161 * q198)) (Tropic.X.NF.atom q7 q161) (Tropic.X.NF.atom q7 q198) q202
     have q204 := @Cash.Proof.cLeaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q161 (nat_lit 1) q199) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q205 := @Cash.Proof.azl (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q52 (nat_lit 1) (@Cash.Proof.eps
       (NSA.Obj.El q5) (Tropic.X.NF.setup q7))))
     have q206 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q204 q205
     have q207 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q52 (q161 * q198)) (Tropic.X.NF.atom q7 q52) q203 q206
     have q208 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q52 _) (@card_prod_cast _ _))
     have q209 := @Cash.Proof.epsL (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q52 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7)))
     have q210 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q209 rfl
     have q211 := @Cash.Proof.epsL (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q161 (nat_lit 1) q199)
     have q212 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q211 (@Eq.refl Bool true)
     have q213 := @Cash.Proof.aj (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨0, 1, 1⟩) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q161 (nat_lit 1) q199)) (@Cash.Proof.leaf
       (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨1, 0, 1⟩) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q52 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7))))
     have q214 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q212 q210 q213
     have q215 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q55 _ _ _ q207 q208) q214
     have q216 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q209 rfl
     have q218 := @Cash.Proof.cLeaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q52 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7))) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q219 := @Cash.Proof.azr (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨0, 1, 1⟩) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q161 (nat_lit 1) q199))
     have q220 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q218 q219
     have q222 := @Cash.Proof.cLeaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q55 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q223 := @Cash.Proof.azr (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q199)
     have q224 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q222 q223
     have q225 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q198 q55) (Tropic.X.NF.atom q7 q198) (Tropic.X.NF.atom q7 q55) q224
     have q226 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q198 q55) (@card_fin_cast _))
     have q227 := @Cash.Proof.epsR (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q199
     have q228 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q227 rfl
     have q229 := @Cash.Proof.preR _ (Tropic.X.NF.setup q7) q161 _ _ _ 1 q227
     have q230 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q229 rfl
     have q231 := @Cash.Proof.aj (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨0, 2, 0⟩) q199) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre
       (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q161 (nat_lit 1) q199))
     have q232 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q228 q230 q231
     have q233 := Tropic.X.NF.mul _ q198 _ (Tropic.Op.mul q7 q198 (Tropic.Op.sub q7 q161 2)) _ _ _ rfl (Tropic.X.NF.atom q7 q198) q165 q232
     have q234 := Tropic.Step.of_zero _ _ false (@Tropic.Step.prod_right q7 q198 _ _ rfl (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q161 _) card_bit_cast))
     have q235 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 1⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) q200 rfl
     have q236 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q211 rfl
     have q237 := @Cash.Proof.aj (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q199) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨1, 0, 1⟩) (@Cash.Proof.pre
       (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q161 (nat_lit 1) q199))
     have q238 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q235 q236 q237
     have q239 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q55 _ _ _ q233 q234) q238
     have q240 := @Cash.Proof.cLeaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q199 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q241 := @Cash.Proof.azl (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨1, 0, 1⟩) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q161 (nat_lit 1) q199))
     have q242 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q240 q241
     have q243 := @Cash.Proof.aj (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨1, 0, 1⟩) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q161 (nat_lit 1) q199)) (@Cash.Proof.leaf
       (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q55 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7))))
     have q244 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q242 q243
     have q245 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q55 _ _ _ q225 q226) q239 q244
     have q246 := @Cash.Proof.cLeaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q161 (nat_lit 1) q199) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q247 := @Cash.Proof.azl (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q55 (nat_lit 1) (@Cash.Proof.eps
       (NSA.Obj.El q5) (Tropic.X.NF.setup q7))))
     have q248 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q246 q247
     have q250 := @Eq.refl (NSA.Obj.El q5) (Tropic.Op.mul q7 q161 q55)
     have q252 := Tropic.Step.prod_sign q7 q161 q55 (Tropic.Op.mul q7 q161 q55) rfl false false (Cash.NSARules.nat_nonneg (hcard Bit)) (Cash.NSARules.nat_nonneg (QN 506000000))
     have q254 := fun (q159 : ¬Tropic.Cmp q7 q8 q55 q52) => have q217 := (Tropic.X.D.small q7 true q55 true q52 (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q52
       (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7)))) (Tropic.X.NF.atom q7 q52) q159 :); have q221 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q217 q216) q215 q220 :);
       have q249 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q221 q245 q248) (Tropic.X.NF.atom q7 q55) q222 :); have q251 := (Tropic.Step.prod_sign q7 q161 q55 (Tropic.Op.mul q7 q161 q55) q250 false true
       (Cash.NSARules.nat_nonneg (hcard Bit)) q249 :); (Tropic.Step.prod_nz _ q161 q55 _ q250 q182 q197 (Tropic.Step.sign_zero _ _ q252 q251) :)
     have q255 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q254) q197
     have q256 := Tropic.spot_intro q7 ({ base := 33, env := Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q30) fun h => q29) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q29) fun h => q9))
                                            (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q9) fun h => q44) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q44) (Tropic.fork q7 7 (fun h => q48) fun h => q10))))
                                            (Tropic.fork q7 13 (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => q49) fun h => q50) (Tropic.fork q7 11 (fun h => q51) (Tropic.fork q7 12 (fun h => q52) fun h => q53))) (Tropic.fork q7 15
       (Tropic.fork q7 14 (fun h => q54) fun h => q55) (Tropic.fork q7 16 (fun h => q56) (Tropic.fork q7 17 (fun h => q42) fun h => q57)))) }) 11 q51 33 rfl rfl
     have q257 := Tropic.spot_intro q7 ({ base := 33, env := Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q30) fun h => q29) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q29) fun h => q9))
                                            (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q9) fun h => q44) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q44) (Tropic.fork q7 7 (fun h => q48) fun h => q10))))
                                            (Tropic.fork q7 13 (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => q49) fun h => q50) (Tropic.fork q7 11 (fun h => q51) (Tropic.fork q7 12 (fun h => q52) fun h => q53))) (Tropic.fork q7 15
       (Tropic.fork q7 14 (fun h => q54) fun h => q55) (Tropic.fork q7 16 (fun h => q56) (Tropic.fork q7 17 (fun h => q42) fun h => q57)))) }) 12 q52 33 rfl rfl
     have q258 := Tropic.spot_intro q7 ({ base := 33, env := Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q30) fun h => q29) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q29) fun h => q9))
                                            (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q9) fun h => q44) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q44) (Tropic.fork q7 7 (fun h => q48) fun h => q10))))
                                            (Tropic.fork q7 13 (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => q49) fun h => q50) (Tropic.fork q7 11 (fun h => q51) (Tropic.fork q7 12 (fun h => q52) fun h => q53))) (Tropic.fork q7 15
       (Tropic.fork q7 14 (fun h => q54) fun h => q55) (Tropic.fork q7 16 (fun h => q56) (Tropic.fork q7 17 (fun h => q42) fun h => q57)))) }) 13 q53 33 rfl rfl
     have q259 := Tropic.Mag.ofMul _ _ _ _ q256 _ _ q257 _ _ q258 (@Eq.refl (NSA.Obj.El q5) q53) (Tropic.Step.prod_nz q7 q51 q52 q53 rfl q158 q255)
     have q260 := Tropic.Mag.ofUnit _ _ q45 _ (Tropic.Mag.negUnit _ _ _ q259)
     have q261 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q45 _ q130) _ q260
     have q262 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 _ q45 _ (@Tropic.Mag.ofUnit q7 _ q45 _ (@Tropic.Mag.ofOne q7 _ _ q61)) 2) _ q261
     have q263 := Tropic.spot_intro q7 ({ base := 33, env := Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q30) fun h => q29) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q29) fun h => q9))
                                            (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q9) fun h => q44) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q44) (Tropic.fork q7 7 (fun h => q48) fun h => q10))))
                                            (Tropic.fork q7 13 (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => q49) fun h => q50) (Tropic.fork q7 11 (fun h => q51) (Tropic.fork q7 12 (fun h => q52) fun h => q53))) (Tropic.fork q7 15
       (Tropic.fork q7 14 (fun h => q54) fun h => q55) (Tropic.fork q7 16 (fun h => q56) (Tropic.fork q7 17 (fun h => q42) fun h => q57)))) }) 3 q9 33 rfl rfl
     have q264 := Tropic.spot_intro q7 ({ base := 33, env := Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q30) fun h => q29) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q29) fun h => q9))
                                            (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q9) fun h => q44) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q44) (Tropic.fork q7 7 (fun h => q48) fun h => q10))))
                                            (Tropic.fork q7 13 (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => q49) fun h => q50) (Tropic.fork q7 11 (fun h => q51) (Tropic.fork q7 12 (fun h => q52) fun h => q53))) (Tropic.fork q7 15
       (Tropic.fork q7 14 (fun h => q54) fun h => q55) (Tropic.fork q7 16 (fun h => q56) (Tropic.fork q7 17 (fun h => q42) fun h => q57)))) }) 4 (Tropic.Step.cost q7 q9) 33 rfl rfl
     have q265 := Tropic.Mag.weak _ _ _ q8 _ _ q263 _ _ q264 (Tropic.Step.cost_lb q7 q9) (Tropic.Step.cmp_z _ _ _ _ q31) q70
     have q266 := Tropic.Mag.strong _ _ q45 _ _ _ q61 _ _ q71 q69 q43
     have q267 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q265 2) _ q266
     have q268 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 _ q45 _ (@Tropic.Mag.marked q7 _ q45 q9 _ (@Tropic.spot_intro q7 _ 4 _ 33 rfl rfl) (@Tropic.Mag.rightMark q7 q45 _ q9 q46)) 2) _ q267
     have q276 := fun (q269 : ¬Tropic.Cmp q7 q8 q49 q54) => have q270 := (Tropic.X.D.small q7 false q49 false q54 q92 q97 q269 :); have q271 := (Tropic.Step.of_zero q7 q49 true (Tropic.X.D.donePos _ _ _ _ q270 q116) :);
       have q272 := (Tropic.X.D.good q7 true q54 true q49 q92 q116 q271 :); have q273 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q272 q100) q97 q122 :); have q274 := (Tropic.Step.prod_sign _ _ _ q118 rfl _ _ q273
       (Classical.byContradiction q35) :); (Tropic.Step.prod_nz _ q54 q9 _ (@Eq.refl (NSA.Obj.El q5) q118) q110 (Tropic.Step.cmp_z _ _ _ _ q31) (Tropic.Step.sign_zero _ _ q119 q274) :)
     have q277 := Tropic.Mag.weak _ _ _ _ _ _ q128 _ _ (@Tropic.spot_intro q7 _ 14 q54 33 rfl rfl) (Classical.byContradiction q276) q126 q70
     have q279 := Cash.NSARules.nat_nonneg (hcard (ProdObj Bit Bank))
     have q280 := Tropic.Step.prod_sign q7 q51 q52 q53 rfl false false (Cash.NSARules.nat_nonneg (hcard (HFin repeats))) q279
     let q281 := @Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q10 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7)))
     let q282 := @Cash.Proof.node (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q281 q14
     have q283 := @Cash.Proof.ajs (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q14 q281
     have q284 := @Cash.Proof.epsR (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q10 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7)))
     have q285 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q284 (@Eq.refl Bool true)
     have q286 := @Cash.Proof.preB _ (Tropic.X.NF.setup q7) q10 _ _ _ 1 1 q81
     have q287 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q286 rfl
     have q288 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q285 q287 q283
     have q289 := Tropic.X.NF.mul q7 q10 q49 q50 q14 q92 q282 (@Eq.refl (NSA.Obj.El q5) q50) (Tropic.X.NF.atom q7 q10) q116 q288
     have q291 := @Cash.Proof.cLeaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q10 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q292 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q291 q20 q99
     have q298 := fun (q296 : Tropic.Good q7 false false q56) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q296)
     have q304 := fun (q295 : Tropic.Cmp q7 q8 q56 q30) => have q299 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 16 q56 33 rfl rfl) _ _ q61 q295 q298 (Tropic.Mag.rootMark q7 q8) :); have q300 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q7 _ q8 _ (@Tropic.Mag.negUnit q7 _ _ (@Tropic.Mag.ofOne q7 _ _ q61))) _ q299 :); have q301 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q7 _ 16 q56 33 rfl rfl) _ q300 (@Tropic.checked q7 _ _ 33 rfl
       (@Eq.refl Bool true)) :); have q302 := (Tropic.Mag.weak _ _ _ _ _ _ q62 _ _ q61 (@And.right _ _ (@QS_cmp _)) q41 q301 :); have q303 := (Tropic.Mag.forceOut _ _ _ _ _ _ q61 _ _ q62 q63 q43 _ q302 (@Tropic.checked q7 _ _ 33 rfl
       (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q303 :)
     have q305 := Tropic.spot_intro q7 ({ base := 33, env := Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q30) fun h => q29) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q29) fun h => q9))
                                            (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q9) fun h => q44) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q44) (Tropic.fork q7 7 (fun h => q48) fun h => q10))))
                                            (Tropic.fork q7 13 (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => q49) fun h => q50) (Tropic.fork q7 11 (fun h => q51) (Tropic.fork q7 12 (fun h => q52) fun h => q53))) (Tropic.fork q7 15
       (Tropic.fork q7 14 (fun h => q54) fun h => q55) (Tropic.fork q7 16 (fun h => q56) (Tropic.fork q7 17 (fun h => q42) fun h => q57)))) }) 16 q56 33 rfl rfl
     have q306 := Tropic.spot_intro q7 ({ base := 33, env := Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q30) fun h => q29) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q29) fun h => q9))
                                            (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q9) fun h => q44) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q44) (Tropic.fork q7 7 (fun h => q48) fun h => q10))))
                                            (Tropic.fork q7 13 (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => q49) fun h => q50) (Tropic.fork q7 11 (fun h => q51) (Tropic.fork q7 12 (fun h => q52) fun h => q53))) (Tropic.fork q7 15
       (Tropic.fork q7 14 (fun h => q54) fun h => q55) (Tropic.fork q7 16 (fun h => q56) (Tropic.fork q7 17 (fun h => q42) fun h => q57)))) }) 17 q42 33 rfl rfl
     have q307 := Tropic.Mag.weak _ _ _ q8 _ _ q305 _ _ q306 (Tropic.Step.cost_ub _ _ q304) q298 q70
     have q308 := Tropic.Mag.plus _ _ _ _ q307 _ (@Tropic.Mag.weak q7 _ q45 q29 q42 _ q306 q30 _ q61 (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_link q7 q8 q56 q42 (Tropic.Step.cost_ub _ _ q304) q298) q47)
     have q309 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q45 _ (@Tropic.Mag.negUnit q7 _ _ (@Tropic.Mag.ofOne q7 _ _ q61))) _ q308
     have q310 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q7 _ 16 q56 33 rfl rfl) _ q309 (@Tropic.checked q7 _ _ 33 rfl (@Eq.refl Bool true))
     have q317 := fun (q293 : Tropic.Cmp q7 q8 q53 q57) => have q294 := (Tropic.Step.cmp_link _ _ _ _ q293 (Tropic.Step.prod_nz q7 q51 q52 q53 rfl q158 q255) :); have q311 := (Tropic.Mag.weak _ _ _ _ _ _
       (@Tropic.spot_intro q7 _ 18 q57 33 rfl rfl) _ _ q61 small q294 q310 :); have q312 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q45 _ (@Tropic.Mag.ofOne q7 _ _ q61)) _ q311 :); have q313 := (Tropic.Mag.plus _ _ _ _ q312 _
       (@Tropic.Mag.plus q7 _ q45 _ q260 _ q266) :); have q314 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 _ q45 _ (@Tropic.Mag.weak q7 _ q45 q8 q48 _ (@Tropic.spot_intro q7 _ 7 q48 33 rfl rfl) q51 _ q256
       (Classical.byContradiction q155) (Tropic.Step.cmp_z _ _ _ _ q157) q70) _ (@Tropic.Mag.weak q7 _ q45 q8 q53 _ q258 q57 _ (@Tropic.spot_intro q7 _ 18 q57 33 rfl rfl) q293 (Tropic.Step.prod_nz q7 q51 q52 q53 rfl q158 q255) q70)) _
       (@Tropic.Mag.plus q7 _ q45 _ (@Tropic.Mag.weak q7 _ q45 q8 q55 _ (@Tropic.spot_intro q7 _ 15 q55 33 rfl rfl) q52 _ q257 (Classical.byContradiction q254) q197 q70) _ (@Tropic.Mag.weak q7 _ q45 q8 q44 _ q71 q55 _
       (@Tropic.spot_intro q7 _ 15 q55 33 rfl rfl) (Classical.byContradiction q196) (Tropic.Step.cmp_z _ _ _ _ q69) q70)) :); have q315 := (Tropic.Mag.forceOut _ _ _ _ _ _ q61 _ _ (@Tropic.spot_intro q7 _ 7 q48 33 rfl rfl) q157 q43 _
       (Tropic.Mag.plus _ _ _ _ q313 _ q314) (@Tropic.checked q7 _ _ 33 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q78 q315) :)
     let q318 := @Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q57 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7)))
     have q319 := Tropic.X.D.small q7 true q53 true q57 q318 (Tropic.X.NF.atom q7 q57) q317
     have q320 := @Cash.Proof.cLeaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q57 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q321 := @Cash.Proof.ajs (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q10 (nat_lit 2) (@Cash.Proof.eps
       (NSA.Obj.El q5) (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q57 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q5)
       (Tropic.X.NF.setup q7))))
     have q322 := @Cash.Proof.aj (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.node (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q5)
       (Tropic.X.NF.setup q7) q57 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q10
       (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7))))) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q10 (nat_lit 1) (@Cash.Proof.eps
       (NSA.Obj.El q5) (Tropic.X.NF.setup q7))))
     have q323 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q321 q322
     have q325 := @Cash.Proof.aj (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q281 q14
     have q326 := @Cash.Proof.epsL (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q10 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7)))
     have q327 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q326 (@Eq.refl Bool true)
     have q328 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q327 q114 q325
     let q329 : (Hy ℝ) := hnatCast (tracks * q2)
     have q330 := Tropic.X.NF.scale q7 q50 q329 q282 q282 0 1 0 0 rfl (@Tropic.Op.aliasEq q7 _ q50 (@Cash.NSARules.nat_mul _ q2)) q289 q328
     let q331 := q329 + q57
     let q332 := @Cash.Proof.node (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.node (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q318 q281) q14
     have q333 := @Cash.Proof.ajs (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q281 q318
     have q334 := @Cash.Proof.aj (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.node (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q318 q281) q14
     have q335 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q333 q334
     have q336 := Tropic.X.NF.add q7 q329 q57 q331 q282 q318 q332 (@Eq.refl (NSA.Obj.El q5) q331) q330 (Tropic.X.NF.atom q7 q57) q335
     have q337 := @Cash.Proof.epsL (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q57 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7)))
     have q338 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q337 rfl
     have q339 := @Cash.Proof.aj (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q318 q281
     have q340 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q338 q327 q339
     have q341 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q340 q114 q334
     let q342 : (Hy ℝ) := hnatCast q3
     have q343 := Tropic.X.NF.scale q7 q331 q342 q332 q332 0 1 0 0 rfl (@Tropic.Op.aliasEq q7 _ _ (@Cash.NSARules.nat_add _ _)) q336 q341
     have q344 := @Cash.Proof.cLeaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (hnatCast (hcard Dot)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩)
       (⟨1, 0, 0⟩) rfl
     have q345 := @Cash.Proof.azl (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.node (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q318 q281)
     have q346 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q344 q345
     have q347 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q346 q334
     have q348 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q342 (hnatCast (hcard Dot))) q343 (Tropic.X.NF.atom q7 (hnatCast (hcard Dot))) q347
     have q353 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q51 _ _ _ 1 q209
     have q354 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q353 rfl
     have q355 := Tropic.X.NF.mul q7 q51 q52 q53 (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q51 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q5)
       (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q52 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7))))
       (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q51 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q52 (nat_lit 1) (@Cash.Proof.eps
       (NSA.Obj.El q5) (Tropic.X.NF.setup q7))))) (@Eq.refl (NSA.Obj.El q5) q53) (Tropic.X.NF.atom q7 q51) (Tropic.X.NF.atom q7 q52) q354
     have q356 := @Cash.Proof.cLeaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q51 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q52 (nat_lit 1) (@Cash.Proof.eps
       (NSA.Obj.El q5) (Tropic.X.NF.setup q7)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q357 := @Cash.Proof.azr (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (hnatCast (hcard Dot)) (nat_lit 1)
       (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7))))
     have q358 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q356 q357
     have q359 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 (hnatCast (hcard Dot)) q53) (Tropic.X.NF.atom q7 (hnatCast (hcard Dot))) q355 q358
     have q360 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ q53) (@card_prod_cast _ _))
     have q361 := @Cash.Proof.ajs (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.node (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q318 q281) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre
       (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q51 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q52 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7)))))
     have q362 := @Cash.Proof.azl (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.node (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q5)
       (Tropic.X.NF.setup q7) q51 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q52 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7))))) (@Cash.Proof.node (NSA.Obj.El q5)
       (Tropic.X.NF.setup q7) q318 q281))
     have q363 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q344 q361 q362
     have q364 := @Cash.Proof.aj (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.node (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q5)
       (Tropic.X.NF.setup q7) q51 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q52 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7))))) (@Cash.Proof.node (NSA.Obj.El q5)
       (Tropic.X.NF.setup q7) q318 q281)) q14
     have q365 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q363 q364
     have q367 := @Cash.Proof.cLeaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q57 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q368 := @Cash.Proof.cLeaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q10 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q369 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q367 q368 q99
     have q370 := @Cash.Proof.azr (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q51 (nat_lit 1) (@Cash.Proof.pre
       (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q52 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7)))))
     have q371 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q369 q370
     have q372 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q371 q21 q370
     have q380 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ q29 _ q58 (@Tropic.Mag.rightMark q7 _ q8 q29 (@Tropic.Mag.rootMark q7 _))) _ (@Tropic.Mag.weak q7 _ _ q8 q29 _ q62 _ _ q58 (@Tropic.Step.cost_lb q7 q29) q41
       (@Tropic.Mag.leftMark q7 _ q8 q29 (@Tropic.Mag.rootMark q7 _)))
     have q381 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q61)) _ q380
     have q382 := Tropic.Mag.forceOut _ _ _ _ _ _ q61 _ _ q62 q63 q43 _ q381 q64
     have q386 := fun (q379 : Tropic.Cmp q7 q8 q54 q30) => have q383 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 _ _ q8 q9 _ q263 q54 _ (@Tropic.spot_intro q7 _ 14 q54 33 rfl rfl) (Classical.byContradiction q109)
       (Tropic.Step.cmp_z _ _ _ _ q31) (@Tropic.Mag.leftMark q7 _ q8 q29 (@Tropic.Mag.rootMark q7 _))) _ (@Tropic.Mag.weak q7 _ _ q8 q54 _ (@Tropic.spot_intro q7 _ 14 q54 33 rfl rfl) q30 _ q61 q379 q110 (@Tropic.Mag.leftMark q7 _ q8 q29
       (@Tropic.Mag.rootMark q7 _))) :); have q384 := (Tropic.Mag.forceOut _ _ _ _ _ _ q61 _ _ q263 q31 q43 _ q383 (@Tropic.checked q7 _ _ 33 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q382 q384) :)
     have q387 := Tropic.X.D.small _ true _ true q30 _ (Tropic.X.NF.one q7) q386
     have q388 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q10 q9) (@QN_cast _))
     have q389 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q13 q20 q99
     have q390 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q54 _ _ _ q17 q388) q389
     have q391 := @Cash.Proof.cLeaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q393 := @Cash.Proof.azl (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q10 (nat_lit 1) (@Cash.Proof.eps
       (NSA.Obj.El q5) (Tropic.X.NF.setup q7))))
     have q394 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q13 q393
     have q396 := @Cash.Proof.aj (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7))) (@Cash.Proof.leaf (NSA.Obj.El q5)
       (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q5) (Tropic.X.NF.setup q7) q10 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q5) (Tropic.X.NF.setup q7))))
     have q400 := fun (q378 : ¬Tropic.Cmp q7 q8 q54 q9) => have q392 := (Tropic.X.D.small q7 true q54 true q9 (@Cash.Proof.leaf (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q12) (Tropic.X.NF.atom q7 q9) q378 :);
       have q395 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q392 q391) q390 q394 :); have q397 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q387 q98) q395 q396 :);
       have q398 := (Tropic.Step.prod_sign _ _ _ q118 rfl _ _ (Tropic.X.D.doneNeg _ _ _ _ _ q397 q97 q122) (Classical.byContradiction q35) :);
       (Tropic.Step.prod_nz _ q54 q9 _ (@Eq.refl (NSA.Obj.El q5) q118) q110 (Tropic.Step.cmp_z _ _ _ _ q31) (Tropic.Step.sign_zero _ _ q119 q398) :)
     have q401 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 14 q54 33 rfl rfl) _ _ q263 (Classical.byContradiction q400) q110 q70
     have q406 := Tropic.spot_intro q7 ({ base := 33, env := Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q30) fun h => q29) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q29) fun h => q9))
                                            (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q9) fun h => q44) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q44) (Tropic.fork q7 7 (fun h => q48) fun h => q10))))
                                            (Tropic.fork q7 13 (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => q49) fun h => q50) (Tropic.fork q7 11 (fun h => q51) (Tropic.fork q7 12 (fun h => q52) fun h => q53))) (Tropic.fork q7 15
       (Tropic.fork q7 14 (fun h => q54) fun h => q55) (Tropic.fork q7 16 (fun h => q56) (Tropic.fork q7 17 (fun h => q42) fun h => q57)))) }) 7 q48 33 rfl rfl
     have q407 := Tropic.checked q7 ({ base := 33, env := Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q30) fun h => q29) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q29) fun h => q9))
                                         (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q9) fun h => q44) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q44) (Tropic.fork q7 7 (fun h => q48) fun h => q10))))
                                         (Tropic.fork q7 13 (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => q49) fun h => q50) (Tropic.fork q7 11 (fun h => q51) (Tropic.fork q7 12 (fun h => q52) fun h => q53))) (Tropic.fork q7 15
       (Tropic.fork q7 14 (fun h => q54) fun h => q55) (Tropic.fork q7 16 (fun h => q56) (Tropic.fork q7 17 (fun h => q42) fun h => q57)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 0)) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8))
       (Tropic.Pack.spot (Nat.pow 33 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 33 13))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 33 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 33 15)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 33 14)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))))))) 33 rfl rfl
     have q416 := fun (q1 : ¬q3 ≤ hcard Dot) => have q351 := (fun (q349 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q342 (hnatCast (hcard Dot)))) => q1 (@Iff.mpr _ _ (@Tropic.X.Map.weak q7 _ _ q3 _)
       (@Tropic.Step.sign_cover q7 _ q349)) :); have q352 := (Tropic.X.D.good _ _ q53 _ _ _ q348 (Classical.byContradiction q351) :); have q366 := (Tropic.X.D.plus _ _ _ _ _ _ q352 (Tropic.X.D.good _ _ q53 _ _ _ q359 q360) q365 :);
       have q375 := (fun (q278 : ¬Tropic.Cmp q7 q8 q53 q50) => have q290 := (Tropic.X.D.small q7 true q53 true q50 q282 q289 q278 :); have q324 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q290 q292)
       (Tropic.X.D.negate _ _ _ _ _ q319 q320) q323 :); have q373 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q324 q366 q372) q355 q356 :); (Tropic.Step.prod_nz q7 q51 q52 q53 rfl q158 q255
       (Tropic.Step.sign_zero _ _ q280 q373) :) :); have q376 := (Tropic.Mag.weak _ _ _ _ _ _ q258 _ _ q129 (Classical.byContradiction q375) (Tropic.Step.prod_nz q7 q51 q52 q53 rfl q158 q255) q70 :); have q377 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.weak q7 _ q45 q8 q48 _ (@Tropic.spot_intro q7 _ 7 q48 33 rfl rfl) q51 _ q256 (Classical.byContradiction q155) (Tropic.Step.cmp_z _ _ _ _ q157) q70) _ q376 :); have q410 := (fun (q38 : Tropic.Cmp q7 q8 q10 q9) =>
       have q402 := (Tropic.Mag.plus _ _ _ _ q401 _ (@Tropic.Mag.weak q7 _ q45 q8 q10 _ q127 q9 _ q263 q38 q32 q70) :); have q403 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 _ q45 _ (@Tropic.Mag.weak q7 _ q45 q8 q55 _
       (@Tropic.spot_intro q7 _ 15 q55 33 rfl rfl) q52 _ q257 (Classical.byContradiction q254) q197 q70) _ (@Tropic.Mag.weak q7 _ q45 q8 q44 _ q71 q55 _ (@Tropic.spot_intro q7 _ 15 q55 33 rfl rfl) (Classical.byContradiction q196)
       (Tropic.Step.cmp_z _ _ _ _ q69) q70)) _ q402 :); have q404 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q277 _ q377) _ q403 :); have q405 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q262 _ q268) _ q404 :);
       have q408 := (Tropic.Mag.forceOut _ _ _ _ _ _ q61 _ _ q406 q157 q43 _ q405 q407 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q78 q408) :) :); have q411 := (Tropic.X.D.small q7 true q10 true q9 (@Cash.Proof.leaf
       (NSA.Obj.El q5) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q12) (Tropic.X.NF.atom q7 q9) q410 :); have q412 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q411 q391) (@Tropic.X.D.negate q7 _ q10 _ _
       (@Tropic.X.D.good q7 _ q10 _ _ _ q17 q388) q389) q394 :); have q413 := (Tropic.X.D.doneNeg _ _ _ _ _ q412 (Tropic.X.NF.atom q7 q10) q21 :); have q414 := (Tropic.Step.prod_sign _ _ _ q36 rfl _ _ q413
       (Classical.byContradiction q35) :); (Tropic.Step.prod_nz _ q10 q9 _ (@Eq.refl (NSA.Obj.El q5) q36) q32 (Tropic.Step.cmp_z _ _ _ _ q31) (Tropic.Step.sign_zero _ _ q37 q414) :)
     exact Classical.byContradiction q416)

theorem cost (small : accuracy.Mod (hcard I)) :
    locTier.Mod (hlength tracks (hcard I)) := by
  unfold hlength; (set_option backward.isDefEq.respectTransparency false in
                   let q2 := tracks + 1
                   let q3 := q2 * (q2 + tracks)
                   let q4 : (Hy ℝ) := hnatCast (4 * hcard I * q3)
                   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                   let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                   let q8 := Q 503000000
                   have q10 := fun (q5 : Tropic.Good q7 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q7 true true q8) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q8) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q7 q8 true q5)
                   let q11 := Tropic.Step.one q7
                   have q12 := Tropic.Step.cmp_link q7 (Scale.v (QS 503000000)) q8 q11 (@And.right _ _ (@QS_cmp _)) q10
                   let q13 := Tropic.Step.cost q7 (Scale.v (QS 503000000))
                   let q14 := Q 504000000
                   let q15 : (Hy ℝ) := hnatCast q2
                   let q16 : (Hy ℝ) := hnatCast (q2 + tracks)
                   let q17 := q15 * q16
                   let q18 : (Hy ℝ) := hnatCast (4 * hcard I)
                   let q19 : (Hy ℝ) := hnatCast q3
                   let q20 := q18 * q19
                   let q21 : (Hy ℝ) := hnatCast (hcard I)
                   let q22 : (Hy ℝ) := hnatCast tracks + hnatCast 1
                   let q23 := q15 + hnatCast tracks
                   have q24 := Tropic.spot_intro q7 ({ base := 31, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q13) fun h => q11) (Tropic.fork q7 2 (fun h => Scale.v (QS 503000000)) fun h => q14))
                                                         (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q14) fun h => Q 509999900) (Tropic.fork q7 6 (fun h => q4) fun h => q15))) (Tropic.fork q7 11 (Tropic.fork q7 9
                     (Tropic.fork q7 8 (fun h => q16) fun h => q17) (Tropic.fork q7 10 (fun h => q18) fun h => q19)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q20) fun h => q21) (Tropic.fork q7 14 (fun h => q22) (Tropic.fork q7 15
                     (fun h => q23) fun h => q8)))) }) 4 (Tropic.Step.cost q7 q14) 31 rfl rfl
                   let q25 := Scale.v (QS 509999900)
                   let q26 := Tropic.Mag.join q7 (Tropic.Mag.join q7 q8 q14) q25
                   have q27 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q26)
                   have q28 := Tropic.Mag.marked _ _ _ _ _ q24 (Tropic.Mag.rightMark _ _ _ _ q27)
                   have q29 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 504000000 rfl
                   have q30 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q14 q11) (@Iff.refl _) (Q_gap q29)
                   let q31 := Tropic.Step.two q7
                   have q32 := Tropic.Mag.weak _ _ _ q31 _ _ (@Tropic.spot_intro q7 _ 3 q14 31 rfl rfl) _ _ q24 (Tropic.Step.cost_lb q7 q14) (Tropic.Step.cmp_z _ _ _ _ q30) (Tropic.Mag.twoMark q7 q26)
                   have q33 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 1 q11 31 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q28 _ q32)
                   have q34 := Tropic.spot_intro q7 ({ base := 31, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q13) fun h => q11) (Tropic.fork q7 2 (fun h => Scale.v (QS 503000000)) fun h => q14))
                                                         (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q14) fun h => Q 509999900) (Tropic.fork q7 6 (fun h => q4) fun h => q15))) (Tropic.fork q7 11 (Tropic.fork q7 9
                     (Tropic.fork q7 8 (fun h => q16) fun h => q17) (Tropic.fork q7 10 (fun h => q18) fun h => q19)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q20) fun h => q21) (Tropic.fork q7 14 (fun h => q22) (Tropic.fork q7 15
                     (fun h => q23) fun h => q8)))) }) 1 q11 31 rfl rfl
                   have q35 := Tropic.spot_intro q7 ({ base := 31, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q13) fun h => q11) (Tropic.fork q7 2 (fun h => Scale.v (QS 503000000)) fun h => q14))
                                                         (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q14) fun h => Q 509999900) (Tropic.fork q7 6 (fun h => q4) fun h => q15))) (Tropic.fork q7 11 (Tropic.fork q7 9
                     (Tropic.fork q7 8 (fun h => q16) fun h => q17) (Tropic.fork q7 10 (fun h => q18) fun h => q19)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q20) fun h => q21) (Tropic.fork q7 14 (fun h => q22) (Tropic.fork q7 15
                     (fun h => q23) fun h => q8)))) }) 3 q14 31 rfl rfl
                   have q36 := Tropic.checked q7 ({ base := 31, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q13) fun h => q11) (Tropic.fork q7 2 (fun h => Scale.v (QS 503000000)) fun h => q14))
                                                      (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q14) fun h => Q 509999900) (Tropic.fork q7 6 (fun h => q4) fun h => q15))) (Tropic.fork q7 11 (Tropic.fork q7 9
                     (Tropic.fork q7 8 (fun h => q16) fun h => q17) (Tropic.fork q7 10 (fun h => q18) fun h => q19)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q20) fun h => q21) (Tropic.fork q7 14 (fun h => q22) (Tropic.fork q7 15
                     (fun h => q23) fun h => q8)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1))
                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))))))) 31 rfl rfl
                   have q37 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q35 q30 q12 _ q33 q36
                   have q38 := @Nat.le_of_ble_eq_true (Nat.succ 504000000) 509999900 rfl
                   have q39 := @Iff.mp _ (¬Tropic.Cmp q7 q14 (Q 509999900) q11) (@Iff.refl _) (Q_gap q38)
                   have q40 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 5 _ 31 rfl rfl) _ _ q34 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q39) (@Tropic.Mag.rightMark q7 q26 _ q25 (Tropic.Mag.rootMark q7 q26))
                   have q41 := Tropic.spot_intro q7 ({ base := 31, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q13) fun h => q11) (Tropic.fork q7 2 (fun h => Scale.v (QS 503000000)) fun h => q14))
                                                         (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q14) fun h => Q 509999900) (Tropic.fork q7 6 (fun h => q4) fun h => q15))) (Tropic.fork q7 11 (Tropic.fork q7 9
                     (Tropic.fork q7 8 (fun h => q16) fun h => q17) (Tropic.fork q7 10 (fun h => q18) fun h => q19)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q20) fun h => q21) (Tropic.fork q7 14 (fun h => q22) (Tropic.fork q7 15
                     (fun h => q23) fun h => q8)))) }) 5 (Q 509999900) 31 rfl rfl
                   have q42 := Tropic.checked q7 ({ base := 31, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q13) fun h => q11) (Tropic.fork q7 2 (fun h => Scale.v (QS 503000000)) fun h => q14))
                                                      (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q14) fun h => Q 509999900) (Tropic.fork q7 6 (fun h => q4) fun h => q15))) (Tropic.fork q7 11 (Tropic.fork q7 9
                     (Tropic.fork q7 8 (fun h => q16) fun h => q17) (Tropic.fork q7 10 (fun h => q18) fun h => q19)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q20) fun h => q21) (Tropic.fork q7 14 (fun h => q22) (Tropic.fork q7 15
                     (fun h => q23) fun h => q8)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1))
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))))) 31 rfl rfl
                   have q43 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q41 q39 q12 _ q40 q42
                   let q45 : (Hy ℝ) := hnatCast 4
                   have q46 := Tropic.Op.aliasEq q7 q45 4 (@Cash.NSARules.nat_num _ hlength._proof_1)
                   have q47 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))
                   have q48 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q47 rfl
                   let q49 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))
                   let q50 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨4, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))
                   have q51 := Tropic.X.NF.scale q7 q11 4 q49 q50 0 4 3 0 rfl (Tropic.Op.castRow q7 4) (Tropic.X.NF.one q7) q48
                   have q52 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) q47 rfl
                   have q53 := Tropic.X.NF.scale q7 4 q45 q50 q50 0 1 0 0 rfl q46 q51 q52
                   let q54 := @Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q21 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))
                   have q55 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q54
                   have q56 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q55 rfl
                   let q57 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨4, 0, 0⟩) q54
                   have q58 := Tropic.X.NF.mul q7 q45 q21 (q45 * q21) q50 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q54) q57 rfl q53 (Tropic.X.NF.atom q7 q21) q56
                   have q59 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) q55 rfl
                   have q60 := Tropic.X.NF.scale q7 (q45 * q21) q18 q57 q57 0 1 0 0 rfl (@Tropic.Op.aliasEq q7 q18 _ (@Cash.NSARules.nat_mul _ _)) q58 q59
                   have q61 := Tropic.Op.aliasEq q7 q19 q17 (@Cash.NSARules.nat_mul q2 _)
                   have q62 := Tropic.Op.aliasEq q7 q15 q22 (Cash.NSARules.nat_add tracks 1)
                   let q63 : (Hy ℝ) := hnatCast (QN 504000000)
                   let q64 := @Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q63 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))
                   let q65 := @Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q49 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q64)
                   have q66 := Tropic.Op.aliasEq q7 (hnatCast 1) q11 Cash.NSARules.nat_one
                   have q67 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q47 rfl
                   have q68 := Tropic.X.NF.scale q7 q11 (hnatCast 1) q49 q49 0 1 0 0 rfl q66 (Tropic.X.NF.one q7) q67
                   have q69 := @Cash.Proof.ajs (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q64) q49
                   have q70 := Tropic.X.NF.add q7 q63 (hnatCast 1) q22 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q64) q49 q65 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q22) (Tropic.X.NF.atom q7 q63) q68 q69
                   have q71 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q64
                   have q72 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q71 rfl
                   have q73 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q49 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q64)
                   have q74 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q67 q72 q73
                   have q75 := Tropic.X.NF.scale q7 q22 q15 q65 q65 0 1 0 0 (@Eq.refl Bool true) q62 q70 q74
                   have q76 := Tropic.Op.aliasEq q7 q16 q23 (Cash.NSARules.nat_add q2 tracks)
                   let q77 := @Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q49 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨2, 0, 0⟩) q64)
                   have q78 := @Cash.Proof.aLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q64 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                   have q79 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q49 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨2, 0, 0⟩) q64)
                   have q80 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q78 q79
                   have q81 := Tropic.X.NF.add q7 q15 q63 q23 q65 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q64) q77 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q23) q75 (Tropic.X.NF.atom q7 q63) q80
                   have q82 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q71 rfl
                   have q83 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q67 q82 q79
                   have q84 := Tropic.X.NF.scale q7 q23 q16 q77 q77 0 1 0 0 (@Eq.refl Bool true) q76 q81 q83
                   have q85 := @Cash.Proof.epsR (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q64
                   have q86 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q85 rfl
                   have q87 := @Cash.Proof.preB _ (Tropic.X.NF.setup q7) q63 _ _ _ 1 1 q47
                   have q88 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q87 rfl
                   have q89 := @Cash.Proof.ajs (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q64) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)
                     (⟨2, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q63 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))))
                   have q90 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q86 q88 q89
                   have q91 := @Cash.Proof.aLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q64 (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                   have q92 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q49 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨2, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q63
                     (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))))
                   have q93 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q49 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨2, 0, 0⟩)
                     (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q63 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)
                     (⟨3, 0, 0⟩) q64)
                   have q94 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q92 q91 q93
                   have q95 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q83 q90 q94
                   let q96 := @Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q49 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨2, 0, 0⟩)
                     (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q63 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)
                     (⟨3, 0, 0⟩) q64)
                   have q97 := Tropic.X.NF.mul q7 q15 q16 q17 q65 q77 q96 rfl q75 q84 q95
                   have q98 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) q71 rfl
                   have q99 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q63 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))
                   have q100 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q99 (@Eq.refl Bool true)
                   have q101 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q67 q100 q92
                   have q102 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q101 q98 q93
                   have q103 := Tropic.X.NF.scale q7 q17 q19 q96 q96 0 1 0 0 rfl q61 q97 q102
                   have q104 := @Cash.Proof.epsR (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q54
                   have q105 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q104 rfl
                   have q106 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q21 _ _ _ 1 q99
                   have q107 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q106 (@Eq.refl Bool true)
                   have q108 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q57 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨8, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q21
                     (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q63 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))))
                   have q109 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q105 q107 q108
                   have q110 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q21 _ _ _ 1 q71
                   have q111 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨4, 0, 0⟩) (⟨3, 0, 0⟩) (⟨12, 0, 0⟩) q110 rfl
                   have q112 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q57 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨8, 0, 0⟩)
                     (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q21 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q63 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                     (Tropic.X.NF.setup q7)))))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨12, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q21 (nat_lit 1) q64))
                   have q113 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q109 q111 q112
                   let q114 := @Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q57 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨8, 0, 0⟩)
                     (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q21 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q63 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                     (Tropic.X.NF.setup q7)))))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨12, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q21 (nat_lit 1) q64))
                   have q115 := Tropic.X.NF.mul q7 q18 q19 q20 q57 q96 q114 rfl q60 q103 q113
                   have q116 := Tropic.X.D.good q7 true q18 false q21 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q54) (Tropic.X.NF.atom q7 q21) (Cash.NSARules.nat_nonneg (hcard I))
                   have q117 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q116 q56) q60
                   have q118 := Tropic.Step.prod_sign q7 q15 q16 q17 rfl false false (trop_hnatCast q2) (@trop_hnatCast _)
                   have q119 := Tropic.X.D.good q7 true q19 false q17 q96 q97 q118
                   have q120 := Tropic.Step.prod_sign q7 q18 q19 q20 rfl false false q117 (Tropic.X.D.donePos _ _ _ _ q119 q103)
                   have q121 := Tropic.X.D.good q7 true q4 false q20 q114 q115 q120
                   have q122 := Tropic.Op.aliasEq q7 q4 q20 (Cash.NSARules.nat_mul (4 * hcard I) q3)
                   have q123 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q21 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q63
                     (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))))
                   have q124 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) q123 (@Eq.refl Bool true)
                   have q125 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q59 q124 q108
                   have q126 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q21 (nat_lit 1) q64)
                   have q127 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨12, 0, 0⟩) (⟨12, 0, 0⟩) q126 (@Eq.refl Bool true)
                   have q128 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q125 q127 q112
                   have q129 := Tropic.X.NF.scale q7 q20 q4 q114 q114 0 1 0 0 rfl q122 q115 q128
                   have q134 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))
                   have q135 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q54 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                   have q136 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q21 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                     (Tropic.X.NF.setup q7) q63 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                   have q137 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q135 q136 q134
                   have q138 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q21 (nat_lit 1) q64) (⟨12, 0, 0⟩) (⟨0, 12, 0⟩) rfl
                   have q139 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q137 q138 q134
                   have q140 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q54 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                   have q141 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q21 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                     (Tropic.X.NF.setup q7) q63 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))) (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                   have q142 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q140 q141 q134
                   have q143 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q21 (nat_lit 1) q64) (⟨0, 12, 0⟩) (⟨12, 0, 0⟩) rfl
                   have q144 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q142 q143 q134
                   have q155 := Tropic.spot_intro q7 ({ base := 31, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q13) fun h => q11) (Tropic.fork q7 2 (fun h => Scale.v (QS 503000000)) fun h =>
                                                          q14)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q14) fun h => Q 509999900) (Tropic.fork q7 6 (fun h => q4) fun h => q15))) (Tropic.fork q7 11
                     (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => q16) fun h => q17) (Tropic.fork q7 10 (fun h => q18) fun h => q19)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q20) fun h => q21) (Tropic.fork q7 14 (fun h => q22)
                     (Tropic.fork q7 15 (fun h => q23) fun h => q8)))) }) 7 q15 31 rfl rfl
                   have q156 := Tropic.spot_intro q7 ({ base := 31, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q13) fun h => q11) (Tropic.fork q7 2 (fun h => Scale.v (QS 503000000)) fun h =>
                                                          q14)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q14) fun h => Q 509999900) (Tropic.fork q7 6 (fun h => q4) fun h => q15))) (Tropic.fork q7 11
                     (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => q16) fun h => q17) (Tropic.fork q7 10 (fun h => q18) fun h => q19)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q20) fun h => q21) (Tropic.fork q7 14 (fun h => q22)
                     (Tropic.fork q7 15 (fun h => q23) fun h => q8)))) }) 8 q16 31 rfl rfl
                   have q157 := Tropic.spot_intro q7 ({ base := 31, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q13) fun h => q11) (Tropic.fork q7 2 (fun h => Scale.v (QS 503000000)) fun h =>
                                                          q14)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q14) fun h => Q 509999900) (Tropic.fork q7 6 (fun h => q4) fun h => q15))) (Tropic.fork q7 11
                     (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => q16) fun h => q17) (Tropic.fork q7 10 (fun h => q18) fun h => q19)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q20) fun h => q21) (Tropic.fork q7 14 (fun h => q22)
                     (Tropic.fork q7 15 (fun h => q23) fun h => q8)))) }) 9 q17 31 rfl rfl
                   have q165 := Tropic.spot_intro q7 ({ base := 31, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q13) fun h => q11) (Tropic.fork q7 2 (fun h => Scale.v (QS 503000000)) fun h =>
                                                          q14)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q14) fun h => Q 509999900) (Tropic.fork q7 6 (fun h => q4) fun h => q15))) (Tropic.fork q7 11
                     (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => q16) fun h => q17) (Tropic.fork q7 10 (fun h => q18) fun h => q19)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q20) fun h => q21) (Tropic.fork q7 14 (fun h => q22)
                     (Tropic.fork q7 15 (fun h => q23) fun h => q8)))) }) 10 q18 31 rfl rfl
                   have q166 := Tropic.spot_intro q7 ({ base := 31, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q13) fun h => q11) (Tropic.fork q7 2 (fun h => Scale.v (QS 503000000)) fun h =>
                                                          q14)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q14) fun h => Q 509999900) (Tropic.fork q7 6 (fun h => q4) fun h => q15))) (Tropic.fork q7 11
                     (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => q16) fun h => q17) (Tropic.fork q7 10 (fun h => q18) fun h => q19)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q20) fun h => q21) (Tropic.fork q7 14 (fun h => q22)
                     (Tropic.fork q7 15 (fun h => q23) fun h => q8)))) }) 11 q19 31 rfl rfl
                   have q167 := Tropic.spot_intro q7 ({ base := 31, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q13) fun h => q11) (Tropic.fork q7 2 (fun h => Scale.v (QS 503000000)) fun h =>
                                                          q14)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q14) fun h => Q 509999900) (Tropic.fork q7 6 (fun h => q4) fun h => q15))) (Tropic.fork q7 11
                     (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => q16) fun h => q17) (Tropic.fork q7 10 (fun h => q18) fun h => q19)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q20) fun h => q21) (Tropic.fork q7 14 (fun h => q22)
                     (Tropic.fork q7 15 (fun h => q23) fun h => q8)))) }) 12 q20 31 rfl rfl
                   have q181 := fun (q179 : Tropic.Good q7 false false q13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q179)
                   have q186 := Tropic.spot_intro q7 ({ base := 31, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q13) fun h => q11) (Tropic.fork q7 2 (fun h => Scale.v (QS 503000000)) fun h =>
                                                          q14)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q14) fun h => Q 509999900) (Tropic.fork q7 6 (fun h => q4) fun h => q15))) (Tropic.fork q7 11
                     (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => q16) fun h => q17) (Tropic.fork q7 10 (fun h => q18) fun h => q19)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q20) fun h => q21) (Tropic.fork q7 14 (fun h => q22)
                     (Tropic.fork q7 15 (fun h => q23) fun h => q8)))) }) 16 q8 31 rfl rfl
                   have q187 := @Iff.mp _ (¬Tropic.Cmp q7 q31 q8 q11) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                   have q188 := Tropic.checked q7 ({ base := 31, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q13) fun h => q11) (Tropic.fork q7 2 (fun h => Scale.v (QS 503000000)) fun h => q14))
                                                       (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q14) fun h => Q 509999900) (Tropic.fork q7 6 (fun h => q4) fun h => q15))) (Tropic.fork q7 11 (Tropic.fork q7 9
                     (Tropic.fork q7 8 (fun h => q16) fun h => q17) (Tropic.fork q7 10 (fun h => q18) fun h => q19)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q20) fun h => q21) (Tropic.fork q7 14 (fun h => q22) (Tropic.fork q7 15
                     (fun h => q23) fun h => q8)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1))
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16))))) 31 rfl rfl
                   have q190 := fun (q178 : Tropic.Cmp q7 q31 q13 q11) => have q182 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 0 q13 31 rfl rfl) _ _ q34 q178 q181 (Tropic.Mag.rootMark q7 q31) :);
                     have q183 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q31 _ (@Tropic.Mag.negUnit q7 _ _ (@Tropic.Mag.ofOne q7 _ _ q34))) _ q182 :); have q184 := (Tropic.Mag.forceMark _ _ _ _ _
                     (@Tropic.spot_intro q7 _ 0 q13 31 rfl rfl) _ q183 (@Tropic.checked q7 _ _ 31 rfl (@Eq.refl Bool true)) :); have q185 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 16 q8 31 rfl rfl) _ _ q34 (@And.right _ _
                     (@QS_cmp _)) q10 q184 :); have q189 := (Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q186 q187 q12 _ q185 q188 :); (Tropic.Mag.finish _ _ q189 :)
                   have q191 := Tropic.spot_intro q7 ({ base := 31, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q13) fun h => q11) (Tropic.fork q7 2 (fun h => Scale.v (QS 503000000)) fun h =>
                                                          q14)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q14) fun h => Q 509999900) (Tropic.fork q7 6 (fun h => q4) fun h => q15))) (Tropic.fork q7 11
                     (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => q16) fun h => q17) (Tropic.fork q7 10 (fun h => q18) fun h => q19)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q20) fun h => q21) (Tropic.fork q7 14 (fun h => q22)
                     (Tropic.fork q7 15 (fun h => q23) fun h => q8)))) }) 0 q13 31 rfl rfl
                   have q192 := Tropic.spot_intro q7 ({ base := 31, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q13) fun h => q11) (Tropic.fork q7 2 (fun h => Scale.v (QS 503000000)) fun h =>
                                                          q14)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q14) fun h => Q 509999900) (Tropic.fork q7 6 (fun h => q4) fun h => q15))) (Tropic.fork q7 11
                     (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => q16) fun h => q17) (Tropic.fork q7 10 (fun h => q18) fun h => q19)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q20) fun h => q21) (Tropic.fork q7 14 (fun h => q22)
                     (Tropic.fork q7 15 (fun h => q23) fun h => q8)))) }) 2 (Scale.v (QS 503000000)) 31 rfl rfl
                   have q193 := Tropic.Mag.weak _ _ _ q31 _ _ q191 _ _ q192 (Tropic.Step.cost_ub _ _ q190) q181 (Tropic.Mag.twoMark q7 q26)
                   have q194 := Tropic.Mag.plus _ _ _ _ q193 _ (@Tropic.Mag.weak q7 _ q26 q8 _ _ q192 q11 _ q34 (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_link q7 q31 q13 _ (Tropic.Step.cost_ub _ _ q190) q181)
                     (@Tropic.Mag.leftMark q7 q26 q8 q14 q27))
                   have q195 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q26 _ (@Tropic.Mag.negUnit q7 _ _ (@Tropic.Mag.ofOne q7 _ _ q34))) _ q194
                   have q196 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q7 _ 0 q13 31 rfl rfl) _ q195 (@Tropic.checked q7 _ _ 31 rfl (@Eq.refl Bool true))
                   have q231 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q232 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q64 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                   have q233 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q231 q232 q134
                   have q234 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q235 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q64 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                   have q236 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q234 q235 q134
                   have q244 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q26 _ (@Tropic.Mag.negUnit q7 _ _ (@Tropic.Mag.ofOne q7 _ _ q34))) 2
                   have q249 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q250 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q231 q249 q134
                   have q251 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q64 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q252 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q234 q251 q134
                   have q265 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q14 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))
                     (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q266 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q64)
                   have q267 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q265 q266
                   have q268 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q63 q14) (Tropic.X.NF.atom q7 q63) (Tropic.X.NF.atom q7 q14) q267
                   have q269 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q63 q14) (@QN_cast _))
                   have q270 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q265 q249 q134
                   have q271 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q22 _ _ _ q268 q269) q270
                   have q272 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q14 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))
                     (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q274 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q64)
                   have q275 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q265 q274
                   have q277 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))
                     (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q64)
                   have q291 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q14 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))
                   have q292 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q291 rfl
                   have q293 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q71 rfl
                   have q294 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨2, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q14
                     (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨0, 2, 0⟩) q64)
                   have q295 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q292 q293 q294
                   have q296 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q23 _ _ _ q268 q269) q295
                   have q297 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q291 rfl
                   have q299 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q14 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))
                     (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                   have q300 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨0, 2, 0⟩) q64)
                   have q301 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q299 q300
                   have q303 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))
                     (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨0, 2, 0⟩) q64)
                   have q331 := fun (q1 : ¬Scale.Mod locTier q4) => have q147 := (fun (q44 : ¬Tropic.Cmp q7 q31 q19 q17) => have q130 := (Tropic.X.D.small q7 false q19 false q17 q96 q97 q44 :); have q131 := (Tropic.Step.of_zero q7 q19 true
                     (Tropic.X.D.donePos _ _ _ _ q130 q103) :); have q132 := (Tropic.Step.prod_sign q7 q18 q19 q20 rfl false true q117 q131 :); have q133 := (Tropic.X.D.good q7 true q4 true q20 q114 q115 q132 :);
                     have q145 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q133 q139) q129 q144 :); have q146 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q121 q129) q145 :);
                     (Tropic.Step.cmp_z q7 q25 q4 q11 q1 q146 :) :); have q153 := (fun (q148 : Tropic.Good q7 false false q19) => have q149 := (Tropic.Step.prod_sign q7 q18 q19 q20 rfl false true q117
                     (Tropic.Step.of_zero q7 q19 true q148) :); have q150 := (Tropic.X.D.good q7 true q4 true q20 q114 q115 q149 :); have q151 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q150 q139) q129 q144 :);
                     have q152 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q121 q129) q151 :); (Tropic.Step.cmp_z q7 q25 q4 q11 q1 q152 :) :); have q154 := (Tropic.Step.cmp_link _ _ _ _
                     (Classical.byContradiction q147) q153 :); have q158 := (Tropic.Mag.ofMul _ _ _ _ q155 _ _ q156 _ _ q157 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q17) q154 :); have q164 := (fun (q159 : Tropic.Good q7 false false q18) =>
                     have q160 := (Tropic.Step.prod_sign q7 q18 q19 q20 rfl true false (Tropic.Step.of_zero q7 q18 true q159) (Tropic.X.D.donePos _ _ _ _ q119 q103) :); have q161 := (Tropic.X.D.good q7 true q4 true q20 q114 q115 q160 :);
                     have q162 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q161 q139) q129 q144 :); have q163 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q121 q129) q162 :);
                     (Tropic.Step.cmp_z q7 q25 q4 q11 q1 q163 :) :); have q168 := (Tropic.Mag.ofMul _ _ _ _ q165 _ _ q166 _ _ q167 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q20) (Tropic.Step.prod_nz q7 q18 q19 q20 rfl q164 q153) :);
                     have q176 := (fun (q169 : ¬Tropic.Cmp q7 q31 q18 q21) => have q170 := (Tropic.X.D.small q7 false q18 false q21 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q54)
                     (Tropic.X.NF.atom q7 q21) q169 :); have q171 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q170 q56) q60 :); have q172 := (Tropic.Step.prod_sign q7 q18 q19 q20 rfl true false
                     (Tropic.Step.of_zero q7 q18 true q171) (Tropic.X.D.donePos _ _ _ _ q119 q103) :); have q173 := (Tropic.X.D.good q7 true q4 true q20 q114 q115 q172 :); have q174 := (Tropic.X.D.doneNeg _ _ _ _ _
                     (Tropic.X.D.negate _ _ _ _ _ q173 q139) q129 q144 :); have q175 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q121 q129) q174 :); (Tropic.Step.cmp_z q7 q25 q4 q11 q1 q175 :) :);
                     have q177 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q176) q164 :); have q197 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 13 q21 31 rfl rfl) _ _ q34 small q177 q196 :);
                     have q198 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q26 _ q168) _ q197 :); have q199 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q26 _ q158) _ q198 :); have q200 := (Tropic.Mag.plus _ _ _ _
                     (@Tropic.Mag.times q7 _ q26 _ q28 2) _ (@Tropic.Mag.plus q7 _ q26 _ (@Tropic.Mag.times q7 _ q26 _ q32 2) _ (@Tropic.Mag.weak q7 _ q26 q31 q18 _ q165 q21 _ (@Tropic.spot_intro q7 _ 13 q21 31 rfl rfl)
                     (Classical.byContradiction q176) q164 (Tropic.Mag.twoMark q7 q26))) :); have q205 := (fun (q201 : ¬Tropic.Cmp q7 q31 q15 q22) => have q202 := (Tropic.X.D.small q7 false q15 false q22 q65 q70 q201 :);
                     have q203 := (Tropic.Step.prod_left q7 q15 q16 q17 rfl (Tropic.X.D.donePos _ _ _ _ q202 q75) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q147) q153 q203 :) :); have q208 := (fun
                     (q206 : Tropic.Good q7 false false q15) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q147) q153 (Tropic.Step.prod_left q7 q15 q16 q17 rfl q206) :); have q209 := (Tropic.Mag.weak _ _ _ _ _ _ q155 _ _
                     (@Tropic.spot_intro q7 _ 14 q22 31 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q22) rfl) (Classical.byContradiction q205) q208 (Tropic.Mag.twoMark q7 q26) :); have q214 := (fun (q210 : ¬Tropic.Cmp q7 q31 q16 q23) =>
                     have q211 := (Tropic.X.D.small q7 false q16 false q23 q77 q81 q210 :); have q212 := (Tropic.Step.prod_right q7 q15 q16 q17 rfl (Tropic.X.D.donePos _ _ _ _ q211 q84) :); (Tropic.Step.cmp_link _ _ _ _
                     (Classical.byContradiction q147) q153 q212 :) :); have q217 := (fun (q215 : Tropic.Good q7 false false q16) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q147) q153
                     (Tropic.Step.prod_right q7 q15 q16 q17 rfl q215) :); have q218 := (Tropic.Mag.weak _ _ _ _ _ _ q156 _ _ (@Tropic.spot_intro q7 _ 15 q23 31 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q23) rfl) (Classical.byContradiction q214) q217
                     (Tropic.Mag.twoMark q7 q26) :); have q219 := (Tropic.Mag.plus _ _ _ _ q218 _ (@Tropic.Mag.weak q7 _ q26 q31 q19 _ q166 q17 _ q157 (Classical.byContradiction q147) q153 (Tropic.Mag.twoMark q7 q26)) :); have q223 := (fun
                     (q220 : ¬Tropic.Cmp q7 q31 q4 q20) => have q221 := (Tropic.X.D.small q7 false q4 false q20 q114 q115 q220 :); (Tropic.Step.cmp_z q7 q25 q4 q11 q1 (Tropic.X.D.donePos _ _ _ _ q221 q129) :) :);
                     have q224 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 6 q4 31 rfl rfl) _ _ q167 (Classical.byContradiction q223) (Tropic.Step.cmp_z q7 q25 q4 q11 q1) (Tropic.Mag.twoMark q7 q26) :);
                     have q227 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q26 _ (@Tropic.Mag.negUnit q7 _ _ (@Tropic.Mag.ofOne q7 _ _ q34))) _ (@Tropic.Mag.plus q7 _ q26 _ (Tropic.Mag.ofUnit _ _ q26 _ q158) _
                     (Tropic.Mag.ofUnit _ _ q26 _ q168)) :); have q228 := (Tropic.Mag.plus _ _ _ _ q227 _ (@Tropic.Mag.plus q7 _ q26 _ q197 _ (Tropic.Mag.plus _ _ _ _ q28 _ q32)) :); have q240 := (fun
                     (q229 : Tropic.Good q7 false false q23) => have q230 := (Tropic.X.D.good q7 true q16 true q23 q77 q81 (Tropic.Step.of_zero q7 q23 true q229) :); have q237 := (Tropic.X.D.doneNeg _ _ _ _ _
                     (Tropic.X.D.negate _ _ _ _ _ q230 q233) q84 q236 :); have q238 := (Tropic.Step.sign_zero q7 q16 (@trop_hnatCast _) q237 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q147) q153
                     (Tropic.Step.prod_right q7 q15 q16 q17 rfl q238) :) :); have q245 := (Tropic.Mag.plus _ _ _ _ q244 _ (Tropic.Mag.ofUnit _ _ q26 _ q158) :); have q246 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q26 _ q168) _
                     (@Tropic.Mag.plus q7 _ q26 _ q197 _ (@Tropic.Mag.weak q7 _ q26 q31 q18 _ q165 q21 _ (@Tropic.spot_intro q7 _ 13 q21 31 rfl rfl) (Classical.byContradiction q176) q164 (Tropic.Mag.twoMark q7 q26))) :); have q256 := (fun
                     (q247 : Tropic.Good q7 false false q22) => have q248 := (Tropic.X.D.good q7 true q15 true q22 q65 q70 (Tropic.Step.of_zero q7 q22 true q247) :); have q253 := (Tropic.X.D.doneNeg _ _ _ _ _
                     (Tropic.X.D.negate _ _ _ _ _ q248 q250) q75 q252 :); have q254 := (Tropic.Step.sign_zero q7 q15 (trop_hnatCast q2) q253 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q147) q153
                     (Tropic.Step.prod_left q7 q15 q16 q17 rfl q254) :) :); have q289 := (fun (q226 : Tropic.Cmp q7 q31 q23 q11) => have q241 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 15 q23 31 (@Eq.refl (NSA.Obj.El
                     (fixed ℝ)) q23) rfl) _ _ q34 q226 q240 (Tropic.Mag.twoMark q7 q26) :); have q263 := (fun (q243 : Tropic.Cmp q7 q31 q22 q11) => have q257 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 14 q22 31 (@Eq.refl
                     (NSA.Obj.El (fixed ℝ)) q22) rfl) _ _ q34 q243 q256 (Tropic.Mag.twoMark q7 q26) :); have q258 := (Tropic.Mag.plus _ _ _ _ q224 _ (Tropic.Mag.plus _ _ _ _ q241 _ q257) :); have q259 := (Tropic.Mag.plus _ _ _ _
                     (Tropic.Mag.plus _ _ _ _ q209 _ q219) _ q258 :); have q260 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q245 _ q246) _ q259 :); have q261 := (Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _
                     (@Tropic.spot_intro q7 _ 6 q4 31 rfl rfl) q1 q12 _ q260 (@Tropic.checked q7 _ _ 31 rfl (@Eq.refl Bool true)) :); have q262 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q37 q43) q261 :);
                     (Tropic.Mag.finish _ _ q262 :) :); have q264 := (Tropic.X.D.small _ true _ true q11 _ (Tropic.X.NF.one q7) q263 :); have q283 := (fun (q242 : ¬Tropic.Cmp q7 q31 q22 q14) =>
                     have q273 := (Tropic.X.D.small q7 true q22 true q14 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q14 (nat_lit 1)
                     (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))) (Tropic.X.NF.atom q7 q14) q242 :); have q276 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q273 q272) q271 q275 :);
                     have q278 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q264 q231) q276 q277 :); have q279 := (Tropic.X.D.good q7 true q15 true q22 q65 q70 (Tropic.X.D.doneNeg _ _ _ _ _ q278 q70 q252) :);
                     have q280 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q279 q250) q75 q252 :); have q281 := (Tropic.Step.sign_zero q7 q15 (trop_hnatCast q2) q280 :); (Tropic.Step.cmp_link _ _ _ _
                     (Classical.byContradiction q147) q153 (Tropic.Step.prod_left q7 q15 q16 q17 rfl q281) :) :); have q284 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 14 q22 31 (@Eq.refl (NSA.Obj.El
                     (fixed ℝ)) q22) rfl) _ _ q35 (Classical.byContradiction q283) q256 (Tropic.Mag.twoMark q7 q26) :); have q285 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 _ q26 _ (@Tropic.Mag.weak q7 _ q26 q31 q19 _ q166 q17 _ q157
                     (Classical.byContradiction q147) q153 (Tropic.Mag.twoMark q7 q26)) _ q224) _ (Tropic.Mag.plus _ _ _ _ q241 _ q284) :); have q286 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 _ q26 _
                     (@Tropic.Mag.weak q7 _ q26 q31 q18 _ q165 q21 _ (@Tropic.spot_intro q7 _ 13 q21 31 rfl rfl) (Classical.byContradiction q176) q164 (Tropic.Mag.twoMark q7 q26)) _ (@Tropic.Mag.plus q7 _ q26 _ q209 _ q218)) _ q285 :);
                     have q287 := (Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ (@Tropic.spot_intro q7 _ 6 q4 31 rfl rfl) q1 q12 _ (Tropic.Mag.plus _ _ _ _ q228 _ q286) (@Tropic.checked q7 _ _ 31 rfl (@Eq.refl Bool true)) :);
                     have q288 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q37 q43) q287 :); (Tropic.Mag.finish _ _ q288 :) :); have q290 := (Tropic.X.D.small _ true _ true q11 _ (Tropic.X.NF.one q7) q289 :);
                     have q309 := (fun (q225 : ¬Tropic.Cmp q7 q31 q23 q14) => have q298 := (Tropic.X.D.small q7 true q23 true q14 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El
                     (fixed ℝ)) (Tropic.X.NF.setup q7) q14 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))) (Tropic.X.NF.atom q7 q14) q225 :); have q302 := (Tropic.X.D.plus _ _ _ _ _ _
                     (Tropic.X.D.scale _ _ _ _ _ _ _ _ q298 q297) q296 q301 :); have q304 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q290 q231) q302 q303 :); have q305 := (Tropic.X.D.good q7 true q16 true q23 q77 q81
                     (Tropic.X.D.doneNeg _ _ _ _ _ q304 q81 q236) :); have q306 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q305 q233) q84 q236 :); have q307 := (Tropic.Step.sign_zero q7 q16 (@trop_hnatCast _) q306 :);
                     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q147) q153 (Tropic.Step.prod_right q7 q15 q16 q17 rfl q307) :) :); have q310 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 15 q23 31 (@Eq.refl
                     (NSA.Obj.El (fixed ℝ)) q23) rfl) _ _ q35 (Classical.byContradiction q309) q240 (Tropic.Mag.twoMark q7 q26) :); have q317 := (fun (q312 : Tropic.Cmp q7 q31 q22 q11) => have q313 := (Tropic.Mag.plus _ _ _ _
                     (@Tropic.Mag.plus q7 _ q26 _ (@Tropic.Mag.weak q7 _ q26 q31 q19 _ q166 q17 _ q157 (Classical.byContradiction q147) q153 (Tropic.Mag.twoMark q7 q26)) _ q224) _ (@Tropic.Mag.plus q7 _ q26 _ q310 _
                     (@Tropic.Mag.weak q7 _ q26 q31 q22 _ (@Tropic.spot_intro q7 _ 14 q22 31 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q22) rfl) q11 _ q34 q312 q256 (Tropic.Mag.twoMark q7 q26))) :); have q314 := (Tropic.Mag.plus _ _ _ _
                     (@Tropic.Mag.plus q7 _ q26 _ (@Tropic.Mag.weak q7 _ q26 q31 q18 _ q165 q21 _ (@Tropic.spot_intro q7 _ 13 q21 31 rfl rfl) (Classical.byContradiction q176) q164 (Tropic.Mag.twoMark q7 q26)) _
                     (@Tropic.Mag.plus q7 _ q26 _ q209 _ q218)) _ q313 :); have q315 := (Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ (@Tropic.spot_intro q7 _ 6 q4 31 rfl rfl) q1 q12 _ (Tropic.Mag.plus _ _ _ _ q228 _ q314)
                     (@Tropic.checked q7 _ _ 31 rfl (@Eq.refl Bool true)) :); have q316 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q37 q43) q315 :); (Tropic.Mag.finish _ _ q316 :) :);
                     have q318 := (Tropic.X.D.small _ true _ true q11 _ (Tropic.X.NF.one q7) q317 :); have q324 := (fun (q311 : ¬Tropic.Cmp q7 q31 q22 q14) => have q319 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q318 q231)
                     (@Tropic.X.D.plus q7 _ q22 _ _ _ (@Tropic.X.D.negate q7 _ q22 _ _ (@Tropic.X.D.small q7 _ q22 _ q14 _ (Tropic.X.NF.atom q7 q14) q311) q272) q271 q275) q277 :); have q320 := (Tropic.X.D.good q7 true q15 true q22 q65 q70
                     (Tropic.X.D.doneNeg _ _ _ _ _ q319 q70 q252) :); have q321 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q320 q250) q75 q252 :); have q322 := (Tropic.Step.sign_zero q7 q15 (trop_hnatCast q2) q321 :);
                     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q147) q153 (Tropic.Step.prod_left q7 q15 q16 q17 rfl q322) :) :); have q325 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 14 q22 31 (@Eq.refl
                     (NSA.Obj.El (fixed ℝ)) q22) rfl) _ _ q35 (Classical.byContradiction q324) q256 (Tropic.Mag.twoMark q7 q26) :); have q326 := (Tropic.Mag.plus _ _ _ _ q224 _ (Tropic.Mag.plus _ _ _ _ q310 _ q325) :);
                     have q327 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q209 _ q219) _ q326 :); have q328 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q199 _ q200) _ q327 :);
                     have q329 := (Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ (@Tropic.spot_intro q7 _ 6 q4 31 rfl rfl) q1 q12 _ q328 (@Tropic.checked q7 _ _ 31 rfl (@Eq.refl Bool true)) :); have q330 := (Tropic.Mag.joinOut _ _ _ _
                     (Tropic.Mag.joinOut _ _ _ _ q37 q43) q329 :); (Tropic.Mag.finish _ _ q330 :)
                   exact Classical.byContradiction q331)
