-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.HX.Join
public import OAI.NumberTheory.RankCircuits.NSA.IPredTelescope

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace NSA
open IPred

variable {I : Obj} {G : Scale} [G.Small I]

/-- Grow an internal subset paying a cost per step in decreasing score order. -/
theorem peel_chain (w : I → ℝˢ) (Y : IPred I → G.R) (r : I → G.R)
    (h : ∀ i p, i ∉ p → (∀ j ∈ p, w i ≤ w j) →
      r i ≤ Y (plus i p) - Y p)
    (hw : Legal w) (hY : Legal Y) (hr : Legal r) :
    Scale.sum r ≤ Y fullP - Y emptyP := by
  obtain ⟨w,rfl⟩ := hw.internal
  have := G.small_hFinite I
  obtain ⟨p,ir,tr,tot,ord⟩ :
      ∃ p : I ⟶ᵢ IPred I, (∀ i, i ∉ p i) ∧
        (∀ i j k, i ∈ p j → j ∈ p k → i ∈ p k) ∧
        (∀ i j, i ∉ p j → j ∉ p i → i = j) ∧
        (∀ i, ∀ j ∈ p i, w i ≤ w j) := by
    (suffices q0 : ∀ {I : Type u_1}, Finite I → ∀ (w : I → ℝ), ∃ (p : I → I → Prop), (∀ (i : I), ¬p i i) ∧ (∀ (i j k : I), p j i → p k j → p k i) ∧ (∀ (i j : I), ¬p j i → ¬p i j → i = j) ∧ ∀ (i j : I), p i j → w i ≤ w j from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := GermKit.U.standard (Type u_1)
        let q9 := fixed ℝ
        let q19 := Arr I (IPred I)
        let q27 := fixed Prop
        let q36 := Arr I q27
        let q37 := Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) q27
        have q168 := fun (q1 : ShelfModel.Stage) => have q166 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q5 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _
          (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q165 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), Finite (q2 (q6.run i))) =>
          have q8 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ q9 _ (fun i => ℝ) q8 (@Transfer.tr_std q6.stage Type ℝ) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q164 := (fun (q12 : Reidx q6.stage)
          (q13 : (i : ShelfModel.Sample) → q2 (q6.run (q12.run i)) → ℝ) (q14 : Rep q12.stage w q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q6.run (q12.run i)))
          (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q6) q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ (IPred I) _ (fun i => q2 (q6.run (q12.run i)) → Prop) q15
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q15 (@Transfer.tr_std _ Type Prop))) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q159 := (fun
          (q18 : Obj.El q19) (q20 : Reidx q12.stage) (q21 : (i : ShelfModel.Sample) → q2 (q6.run (q12.run (q20.run i))) → q2 (q6.run (q12.run (q20.run i))) → Prop) (q22 : Rep q20.stage q18 q21) => have q43 := (fun (q23 : Obj.El I)
          (q24 : Reidx q20.stage) (q25 : (i : ShelfModel.Sample) → q2 (q6.run (q12.run (q20.run (q24.run i))))) (q26 : Rep q24.stage q23 q25) => have q28 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q12) q20) q24 :);
          have q29 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q6.run (q12.run (q20.run (q24.run i))))) (@Transfer.Prog.models_empty q24.stage) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ q27 _ (fun i => Prop) q29 (@Transfer.tr_std q24.stage Type Prop) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
          Type u_1) q4 _ (IPred I) _ (fun i => q2 (q6.run (q12.run (q20.run (q24.run i)))) → Prop) q29 q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q19 _ q18 _ (fun i => q21 (q24.run i)) q32
          (@Rep.reidx _ q19 _ q18 q21 q22 q24) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q23 _ q25 q33 q26 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (IPred I) q18 q23) _ q34 :);
          have q38 := (@Transfer.Prog.models_push q24.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) q36 q37 (ieval q18 q23) (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q12.run (q20.run (q24.run i))))⟩, Prop⟩) (fun i => q21
          (q24.run i) (q25 i)) q30 q35 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q23 _ q25 q38 q26 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q27 (ieval q18 q23) q23) _ q39 :);
          have q41 := (Transfer.Prog.models_push _ (fun ρ => Prop) q27 _ (ieval (ieval q18 q23) q23) _ (fun i => q21 (q24.run i) (q25 i) (q25 i)) (@Transfer.Prog.models_empty q24.stage) q40 :); have q42 := (Transfer.Prog.tr_readProp _
          (fun ρ => ρ.2) _ _ q41 :); (Transfer.tr_not (q23 ∈ ieval q18 q23) _ q42 :) :); have q44 := (@Transfer.tr_all q20.stage I (fun i => q2 (q6.run (q12.run (q20.run i)))) (fun i => i ∉ ieval q18 i) (fun i i_1 => ¬q21 i i_1 i_1)
          (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q12) q20) q43 :); have q87 := (fun (q45 : Obj.El I) (q46 : Reidx q20.stage) (q47 : (i : ShelfModel.Sample) → q2 (q6.run (q12.run (q20.run (q46.run i))))) (q48 : Rep q46.stage q45 q47) =>
          have q49 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q12) q20) q46 :); have q85 := (fun (q50 : Obj.El I) (q51 : Reidx q46.stage) (q52 : (i : ShelfModel.Sample) → q2 (q6.run (q12.run (q20.run (q46.run (q51.run i))))))
          (q53 : Rep q51.stage q50 q52) => have q83 : (∀ (q54 : Obj.El I) (q55 : Reidx q51.stage) (q56 : (i : ShelfModel.Sample) → q2 (q6.run (q12.run (q20.run (q46.run (q51.run (q55.run i))))))), Rep q55.stage (α := fun
                                             (i : ShelfModel.Sample) => q2 (q6.run (q12.run (q20.run (q46.run (q51.run (q55.run i))))))) q54 q56 → Transfer.Tr q55.stage (q45 ∈ ieval q18 q50 → q50 ∈ ieval q18 q54 → q45 ∈ ieval q18 q54) fun
                                             (i : ShelfModel.Sample) => Sigma.snd (β := fun (ρ : Unit) => Prop) (Sigma.mk (β := fun (ρ : Unit) => Prop) () (q21 (q46.run (q51.run (q55.run i))) (q52 (q55.run i)) (q47 (q51.run
                                             (q55.run i))))) → Sigma.snd (β := fun (ρ : Unit) => Prop) (Sigma.mk (β := fun (ρ : Unit) => Prop) () (q21 (q46.run (q51.run (q55.run i))) (q56 i) (q52 (q55.run i)))) → Sigma.snd (β := fun
                                             (ρ : Unit) => Prop) (Sigma.mk (β := fun (ρ : Unit) => Prop) () (q21 (q46.run (q51.run (q55.run i))) (q56 i) (q47 (q51.run (q55.run i)))))) := (fun (q54 : Obj.El I) (q55 : Reidx q51.stage)
          (q56 : (i : ShelfModel.Sample) → q2 (q6.run (q12.run (q20.run (q46.run (q51.run (q55.run i))))))) (q57 : Rep q55.stage q54 q56) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q6.run (q12.run
          (q20.run (q46.run (q51.run (q55.run i))))))) (@Transfer.Prog.models_empty q55.stage) (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ q49 q51) q55) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ q27 _ (fun i => Prop) q58 (@Transfer.tr_std q55.stage Type Prop) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ (IPred I) _ (fun i => q2 (q6.run (q12.run (q20.run (q46.run
          (q51.run (q55.run i)))))) → Prop) q58 (@Transfer.Prog.rep_readType _ _ _ q37 _ q59) :); have q61 := (Rep.reidx (@Rep.reidx _ q19 _ q18 _ (@Rep.reidx _ q19 _ q18 q21 q22 q46) q51) q55 :); have q62 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.2 → ρ.2) q19 _ q18 _ (fun i => q21 (q46.run (q51.run (q55.run i)))) q60 q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q50 _ (fun i => q52 (q55.run i)) q62
          (@Rep.reidx _ I _ q50 q52 q53 q55) :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (IPred I) q18 q50) _ q63 :); have q65 := (@Transfer.Prog.models_push q55.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type)
          (fun ρ => ρ.1.2 → ρ.2) q36 q37 (ieval q18 q50) (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q12.run (q20.run (q46.run (q51.run (q55.run i))))))⟩, Prop⟩) (fun i => q21 (q46.run (q51.run (q55.run i))) (q52 (q55.run i))) q59 q64 :);
          have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q45 _ (fun i => q47 (q51.run (q55.run i))) q65 (@Rep.reidx _ I _ q45 _ (@Rep.reidx _ I _ q45 q47 q48 q51) q55) :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 I q27 (ieval q18 q50) q45) _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Prop) q27 _ (ieval (ieval q18 q50) q45) _ (fun i => q21 (q46.run (q51.run (q55.run i))) (q52 (q55.run i)) (q47 (q51.run
          (q55.run i)))) (@Transfer.Prog.models_empty q55.stage) q67 :); have q69 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q68 :); let q70 := (ieval q18 q54 :); have q71 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) I _ q54 _ q56 q62 q57 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (IPred I) q18 q54) _ q71 :); have q73 := (@Transfer.Prog.models_push q55.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ =>
          ρ.1.2 → ρ.2) q36 q37 q70 (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q12.run (q20.run (q46.run (q51.run (q55.run i))))))⟩, Prop⟩) (fun i => q21 (q46.run (q51.run (q55.run i))) (q56 i)) q59 q72 :); have q74 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.1.2) I _ q50 _ (fun i => q52 (q55.run i)) q73 (@Rep.reidx _ I _ q50 q52 q53 q55) :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q27 q70 q50) _ q74 :); have q76 := (Transfer.Prog.models_push _
          (fun ρ => Prop) q27 _ (ieval q70 q50) _ (fun i => q21 (q46.run (q51.run (q55.run i))) (q56 i) (q52 (q55.run i))) (@Transfer.Prog.models_empty q55.stage) q75 :); have q77 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q76 :);
          have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q27 q70 q45) _ (@Transfer.Prog.models_push _ _ _ I _ q45 _ _ q73 (@Rep.reidx _ I _ q45 _ (@Rep.reidx _ I _ q45 q47 q48 q51) q55)) :);
          have q79 := (Transfer.Prog.models_push _ (fun ρ => Prop) q27 _ (ieval q70 q45) _ (fun i => q21 (q46.run (q51.run (q55.run i))) (q56 i) (q47 (q51.run (q55.run i)))) (@Transfer.Prog.models_empty q55.stage) q78 :);
          have q80 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q79 :); have q81 := (Transfer.tr_arrow (q50 ∈ q70) (q45 ∈ q70) _ _ q77 q80 :); (Transfer.tr_arrow (q45 ∈ ieval q18 q50) _ _ _ q69 q81 :) :); (Transfer.tr_all _ _
          (fun k => q45 ∈ ieval q18 q50 → q50 ∈ ieval q18 k → q45 ∈ ieval q18 k) (fun i k => q21 (q46.run (q51.run i)) (q52 i) (q47 (q51.run i)) → q21 (q46.run (q51.run i)) k (q52 i) → q21 (q46.run (q51.run i)) k (q47 (q51.run i)))
          (@Rep.reidx _ q4 _ I _ q49 q51) q83 :) :); (Transfer.tr_all _ _ (fun j => ∀ (k : Obj.El I), q45 ∈ ieval q18 j → j ∈ ieval q18 k → q45 ∈ ieval q18 k) (fun i j => ∀ (k : q2 (q6.run (q12.run (q20.run (q46.run i))))), q21
          (q46.run i) j (q47 i) → q21 (q46.run i) k j → q21 (q46.run i) k (q47 i)) q49 q85 :) :); have q88 := (Transfer.tr_all _ _ (fun i => ∀ (j k : Obj.El I), i ∈ ieval q18 j → j ∈ ieval q18 k → i ∈ ieval q18 k) (fun i i_1 => ∀ (j k : q2
          (q6.run (q12.run (q20.run i)))), q21 i j i_1 → q21 i k j → q21 i k i_1) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q12) q20) q87 :); have q120 := (fun (q89 : Obj.El I) (q90 : Reidx q20.stage) (q91 : (i : ShelfModel.Sample) → q2
          (q6.run (q12.run (q20.run (q90.run i))))) (q92 : Rep q90.stage q89 q91) => have q93 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q12) q20) q90 :); have q118 := (fun (q94 : Obj.El I) (q95 : Reidx q90.stage)
          (q96 : (i : ShelfModel.Sample) → q2 (q6.run (q12.run (q20.run (q90.run (q95.run i)))))) (q97 : Rep q95.stage q94 q96) => have q98 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q6.run (q12.run (q20.run
          (q90.run (q95.run i)))))) (@Transfer.Prog.models_empty q95.stage) (@Rep.reidx _ q4 _ I _ q93 q95) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q27 _ (fun i => Prop) q98
          (@Transfer.tr_std q95.stage Type Prop) :); have q100 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ (IPred I) _ (fun i => q2 (q6.run (q12.run
          (q20.run (q90.run (q95.run i))))) → Prop) q98 q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q19 _ q18 _ (fun i => q21 (q90.run (q95.run i))) q101 (@Rep.reidx _ q19 _ q18 _
          (@Rep.reidx _ q19 _ q18 q21 q22 q90) q95) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q94 _ q96 q102 q97 :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (IPred I) q18 q94) _ q103 :);
          have q105 := (@Transfer.Prog.models_push q95.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) q36 q37 (ieval q18 q94) (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q12.run (q20.run (q90.run (q95.run i)))))⟩, Prop⟩)
          (fun i => q21 (q90.run (q95.run i)) (q96 i)) q99 q104 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q89 _ (fun i => q91 (q95.run i)) q105 (@Rep.reidx _ I _ q89 q91 q92 q95) :);
          have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q27 (ieval q18 q94) q89) _ q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Prop) q27 _ (ieval (ieval q18 q94) q89) _ (fun i => q21 (q90.run
          (q95.run i)) (q96 i) (q91 (q95.run i))) (@Transfer.Prog.models_empty q95.stage) q107 :); have q109 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q108 :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I
          (IPred I) q18 q89) _ (@Transfer.Prog.models_push _ _ _ I _ q89 _ _ q102 (@Rep.reidx _ I _ q89 q91 q92 q95)) :); have q111 := (@Transfer.Prog.models_push q95.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ =>
          ρ.1.2 → ρ.2) q36 q37 (ieval q18 q89) (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q12.run (q20.run (q90.run (q95.run i)))))⟩, Prop⟩) (fun i => q21 (q90.run (q95.run i)) (q91 (q95.run i))) q99 q110 :);
          have q112 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q94 _ q96 q111 q97 :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q27 (ieval q18 q89) q94) _ q112 :);
          have q114 := (Transfer.Prog.models_push _ (fun ρ => Prop) q27 _ (ieval (ieval q18 q89) q94) _ (fun i => q21 (q90.run (q95.run i)) (q91 (q95.run i)) (q96 i)) (@Transfer.Prog.models_empty q95.stage) q113 :);
          have q115 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q114 :); have q116 := (Transfer.tr_arrow _ _ _ _ (Transfer.tr_not (q94 ∈ ieval q18 q89) _ q115) (@Transfer.tr_eq _ I _ q89 q94 _ q96
          (@Rep.reidx _ I _ q89 q91 q92 q95) q97) :); (Transfer.tr_arrow _ _ _ _ (Transfer.tr_not (q89 ∈ ieval q18 q94) _ q109) q116 :) :); (Transfer.tr_all _ _ (fun j => q89 ∉ ieval q18 j → j ∉ ieval q18 q89 → q89 = j) (fun i j => ¬q21
          (q90.run i) j (q91 i) → ¬q21 (q90.run i) (q91 i) j → q91 i = j) q93 q118 :) :); have q121 := (Transfer.tr_all _ _ (fun i => ∀ (j : Obj.El I), i ∉ ieval q18 j → j ∉ ieval q18 i → i = j) (fun i i_1 => ∀ (j : q2 (q6.run (q12.run
          (q20.run i)))), ¬q21 i j i_1 → ¬q21 i i_1 j → i_1 = j) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q12) q20) q120 :); have q156 := (fun (q122 : Obj.El I) (q123 : Reidx q20.stage) (q124 : (i : ShelfModel.Sample) → q2 (q6.run (q12.run
          (q20.run (q123.run i))))) (q125 : Rep q123.stage q122 q124) => have q126 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q12) q20) q123 :); have q154 := (fun (q127 : Obj.El I) (q128 : Reidx q123.stage)
          (q129 : (i : ShelfModel.Sample) → q2 (q6.run (q12.run (q20.run (q123.run (q128.run i)))))) (q130 : Rep q128.stage q127 q129) => have q131 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q6.run (q12.run
          (q20.run (q123.run (q128.run i)))))) (@Transfer.Prog.models_empty q128.stage) (@Rep.reidx _ q4 _ I _ q126 q128) :); have q132 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q27 _ (fun i => Prop) q131
          (@Transfer.tr_std q128.stage Type Prop) :); have q133 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q132 :); have q134 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ (IPred I) _ (fun i => q2 (q6.run
          (q12.run (q20.run (q123.run (q128.run i))))) → Prop) q131 q133 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q19 _ q18 _ (fun i => q21 (q123.run (q128.run i))) q134 (@Rep.reidx _ q19 _ q18 _
          (@Rep.reidx _ q19 _ q18 q21 q22 q123) q128) :); have q136 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q122 _ (fun i => q124 (q128.run i)) q135 (@Rep.reidx _ I _ q122 q124 q125 q128) :);
          have q137 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (IPred I) q18 q122) _ q136 :); have q138 := (@Transfer.Prog.models_push q128.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) q36 q37
          (ieval q18 q122) (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q12.run (q20.run (q123.run (q128.run i)))))⟩, Prop⟩) (fun i => q21 (q123.run (q128.run i)) (q124 (q128.run i))) q132 q137 :); have q139 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) I _ q127 _ q129 q138 q130 :); have q140 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q27 (ieval q18 q122) q127) _ q139 :); have q141 := (Transfer.Prog.models_push _ (fun ρ => Prop) q27 _ (ieval
          (ieval q18 q122) q127) _ (fun i => q21 (q123.run (q128.run i)) (q124 (q128.run i)) (q129 i)) (@Transfer.Prog.models_empty q128.stage) q140 :); have q142 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q141 :);
          have q143 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q9 _ (fun i => ℝ) q131 (@Transfer.tr_std q128.stage Type ℝ) :); have q144 := (Rep.reidx (@Rep.reidx _ _ _ w _
          (@Rep.reidx _ _ _ w q13 q14 q20) q123) q128 :); have q145 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I q9) _ w _ (fun i => q13 (q20.run (q123.run (q128.run i)))) q143 q144 :);
          have q146 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q122 _ (fun i => q124 (q128.run i)) q145 (@Rep.reidx _ I _ q122 q124 q125 q128) :); have q147 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 I q9 w q122) _ q146 :); have q148 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (ieval w q122) _ (fun i => q13 (q20.run (q123.run (q128.run i))) (q124 (q128.run i)))
          (@Transfer.Prog.models_empty q128.stage) q147 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q127 _ q129 q145 q130 :); have q150 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q9 w q127) _ q149 :);
          have q151 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (ieval w q127) _ (fun i => q13 (q20.run (q123.run (q128.run i))) (q129 i)) q148 q150 :); have q152 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q151 :);
          (Transfer.tr_arrow (q127 ∈ ieval q18 q122) _ _ _ q142 q152 :) :); (Transfer.tr_all _ _ (fun j => j ∈ ieval q18 q122 → ieval w q122 ≤ ieval w j) (fun i j => q21 (q123.run i) (q124 i) j → q13 (q20.run (q123.run i)) (q124 i) ≤ q13
          (q20.run (q123.run i)) j) q126 q154 :) :); have q157 := (Transfer.tr_all _ _ (fun i => ∀ j ∈ ieval q18 i, ieval w i ≤ ieval w j) (fun i i_1 => ∀ (j : q2 (q6.run (q12.run (q20.run i)))), q21 i i_1 j → q13 (q20.run i) i_1 ≤ q13
          (q20.run i) j) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q12) q20) q156 :); have q158 := (Transfer.tr_and _ _ _ _ q88 (Transfer.tr_and _ _ _ _ q121 q157) :); (Transfer.tr_and _ _ _ _ q44 q158 :) :);
          have q160 := (@Transfer.tr_ex q12.stage q19 (fun i => q2 (q6.run (q12.run i)) → q2 (q6.run (q12.run i)) → Prop) (fun p =>
          (∀ (i : Obj.El I), i ∉ ieval p i) ∧ (∀ (i j k : Obj.El I), i ∈ ieval p j → j ∈ ieval p k → i ∈ ieval p k) ∧ (∀ (i j : Obj.El I), i ∉ ieval p j → j ∉ ieval p i → i = j) ∧ ∀ (i j : Obj.El I), j ∈ ieval p i → ieval w i ≤ ieval w j)
          (fun i p => (∀ (i : q2 (q6.run (q12.run i))), ¬p i i) ∧ (∀ (i_1 j k : q2 (q6.run (q12.run i))), p j i_1 → p k j → p k i_1) ∧ (∀ (i_1 j : q2 (q6.run (q12.run i))), ¬p j i_1 → ¬p i_1 j → i_1 = j) ∧ ∀ (i_1 j : q2 (q6.run
          (q12.run i))), p i_1 j → q13 i i_1 ≤ q13 i j) q17 q159 :); have q162 := (fun (q161 : ShelfModel.Sample) => q0 (q7 (q12.run q161)) (q13 q161) :); (Transfer.doneBase q12.stage _ (Transfer.finish _ _ q160 q162) :) :);
          (Transfer.discharge _ _ (Arr I q9) _ _ q11 q164 :) :); (Transfer.dischargeProof _ _ _ this _ q5 q165 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q166 :)
        exact Transfer.doneClose _ _ q168); rename_i qc0; clear I qc0 peel_chain Y r hY hr w h hw this; intro I this w)
    let e := Finite.equivFin I
    refine ⟨fun i j => w i < w j ∨ (w i ≤ w j ∧ e i < e j), ?_, ?_, ?_, ?_⟩
    · simp
    · grind
    · intro i j _ _
      apply e.injective; grind
    · grind
  rw [← sum_chain (lp := by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_ieval_const p J) ‹Plot x›) (lf := by exact fun I => hY I) (fun i => p i) ir tr tot Y]
  exact Scale.sum_mono hr (by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (hY J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type u_1) × ρ.2) × (ρ.1.2 → Prop)) (fun ρ =>
                                ρ.1.1.2 → Prop) (fun ρ j => j = ρ.1.2 ∨ ρ.2 j) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type u_1) × ρ.2) (fun ρ => ρ.1.2 → Prop) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2)
                                (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) J) ‹Plot x›) (Plot.app (legal_ieval_const p J) ‹Plot x›))))) (Plot.app (hY J) (Plot.app
    (legal_ieval_const p J) ‹Plot x›))) (fun i => h i _ (ir i) (ord i))

end NSA
namespace HX
open NSA Obj IPred
open scoped Classical

variable {G : Scale} {kx : Sig G} {C : HX G kx} {X : C.Obj}
  {I : NSA.Obj.{0}} [G.Small I]

namespace Obj.Sub

/-- Given cuts of X and scores, suppose for each i a map killing all
later cuts takes the i-th cut to an image of dimension at least rᵢ. -/
theorem peel (w : I → ℝˢ) (U : I → X.Sub) (r : I → G.R)
    (h : ∀ i, ∃ (Y : C.Obj) (f : X ⟶ₕ Y),
      (∀ j, i ≠ j → w i ≤ w j → U j ≤ f.ker) ∧
      r i ≤ (f.image (U i)).dim)
    (hw : Legal w) (hU : Legal U) (hr : Legal r) :
    Scale.sum r ≤ (⋁ₕ i, U i).dim := by
  let J (p : IPred I) := ⋁ₕ i, if i ∈ p then U i else ⊥
  have lJ : Legal J := by unfold J; exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_join J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (legal_auto X J)) (plot_fun fun J_1 r x_1 a =>
    plot_ite (Plot.app (legal_truth J_1) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J_1) (legal_auto I J_1)) (legal_auto (fixed Prop) J_1)) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
    (plot_id J_1)))) ‹Plot x_1›)) (Plot.app (hU J_1) ‹Plot x_1›) (legal_auto ⊥ J_1))

  apply (peel_chain (hw := by exact fun I => hw I) (hY := by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (legal_dim J_1) (legal_auto X J_1)) (Plot.app (lJ J_1) ‹Plot x›)) (hr := by exact fun I => hr I) w (fun p =>
    (J p).dim) r ?_).trans
  · have e : J fullP = ⋁ₕ i, U i := by simp [J]
    rw [e]; exact sub_le_self _ (dim_nonneg _)
  intro i p hi hp
  obtain ⟨Y,f,kill,rank⟩ := h i
  let q := plus i p
  have le (j : I) (hj : j ∈ q) : U j ≤ J q := by
    simpa only [if_pos hj] using le_join (fun j => if j ∈ q then U j else ⊥) j
  have ker : J p ≤ J q ⊓ f.ker := by
    refine join_le (hU := by exact fun I_1 => plot_fun fun J r x a => plot_ite (Plot.app (legal_truth J) (Plot.app (legal_ieval_const p J) ‹Plot x›)) (Plot.app (hU J) ‹Plot x›) (legal_auto ⊥ J)) ?_
    intro j; split
    · next hj =>
      exact le_inf (le _ (mem_plus.mpr (.inr hj)))
        (kill _ (by rintro rfl; contradiction) (hp _ hj))
    · exact bot_le
  have e := f.dim_inf_ker_add_image (J q)
  have r := dim_mono (f.image_mono (le i (mem_plus.mpr (.inl rfl))))
  change _ ≤ (J q).dim - (J p).dim
  linarith only [r,e,rank,dim_mono ker]

end Obj.Sub

namespace Obj.Sub

/-- Triangular layout in Z, on specified input cuts. -/
theorem triangular (w : I → ℝˢ) (Z : X.Sub) {A B : I → C.Obj}
    (U : ∀ i, (A i).Sub)
    (a : ∀ i, A i ⟶ₕ X) (b : ∀ i, X ⟶ₕ B i)
    (inZ : ∀ i, (a i).image (U i) ≤ Z)
    (off : ∀ i j, i ≠ j → w i ≤ w j →
      U j ≤ ((b i).comp (a j)).ker)
    (hw : Legal w) (hA : Legal A) (hB : Legal B)
    (hU : Legal U) (ha : Legal a) (hb : Legal b) :
    (Scale.sum fun i => (((b i).comp (a i)).image (U i)).dim) ≤ Z.dim := by
  have le : (⋁ₕ i, (a i).image (U i)) ≤ Z := join_le (hU := by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (Plot.app (hA J) ‹Plot x›)) (legal_auto X J)) (Plot.app (ha J) ‹Plot x›))
                                                                 (Plot.app (hU J) ‹Plot x›)) inZ
  refine le_trans (peel (hw := by exact fun I => hw I) (hU := by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (Plot.app (hA J) ‹Plot x›)) (legal_auto X J)) (Plot.app (ha J) ‹Plot x›))
                                                                   (Plot.app (hU J) ‹Plot x›)) (hr := by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Plot.app (legal_dim J) (Plot.app (hB J) ‹Plot x›)) (Plot.app (Plot.app (Plot.app
    (Plot.app (Hom.legal_image J) (Plot.app (hA J) ‹Plot x›)) (Plot.app (hB J) ‹Plot x›)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J) (Plot.app (hA J) ‹Plot x›)) (legal_auto X J)) (Plot.app (hB J) ‹Plot x›))
    (Plot.app (hb J) ‹Plot x›)) (Plot.app (ha J) ‹Plot x›))) (Plot.app (hU J) ‹Plot x›))) w (fun i => (a i).image (U i)) _ ?_) (dim_mono le)
  intro i
  refine ⟨_,b i, ?_, ?_⟩
  · intro j ne le
    simpa only [Hom.image_le, Hom.ker, Hom.preimage_comp] using off i j ne le
  · simp [Hom.image_comp]

/-- Triangular layout in Z. -/
theorem triangular_rank (w : I → ℝˢ) (Z : X.Sub) {A B : I → C.Obj}
    (a : ∀ i, A i ⟶ₕ X) (b : ∀ i, X ⟶ₕ B i)
    (inZ : ∀ i, (a i).range ≤ Z)
    (off : ∀ i j, i ≠ j → w i ≤ w j → (b i).comp (a j) = 0)
    (hw : Legal w) (hA : Legal A) (hB : Legal B)
    (ha : Legal a) (hb : Legal b) :
    (Scale.sum fun i => ((b i).comp (a i)).rank) ≤ Z.dim := by
  refine triangular (hw := by exact fun I => hw I) (hA := by exact fun I => hA I) (hB := by exact fun I => hB I) (hU := by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_top J) (Plot.app (hA J) ‹Plot x›))
    (ha := by exact fun I => ha I) (hb := by exact fun I => hb I) w Z (fun _ => ⊤) a b inZ ?_
  intro i j ne le; rw [off i j ne le]; simp; ext; simp

end Obj.Sub
end HX
end OAI.NumberTheory.RankCircuits
