-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Oracle.Spec

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth

namespace Oracle

/-!
## Defining a weak oracle before obtaining a full one

See Spec on the fallback. Just evaluate on the empty world when not Ready.
-/

theorem approx_exists {ι : Type u} (p : ι → Prop) (f : ι → ℝ)
    {ε : ℝ} (he : 0 < ε) (h : ∃ x, p x) (b : ∃ y, ∀ x, p x → f x ≤ y) :
    ∃ x, p x ∧ ∀ y, p y → f y ≤ f x + ε := by
  let s := {r | ∃ x, p x ∧ f x = r}
  have h₁ : s.Nonempty :=
    let ⟨x,hx⟩ := h
    ⟨f x, x,hx,rfl⟩
  have h₂ : BddAbove s := by
    obtain ⟨y,hy⟩ := b
    refine ⟨y,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact hy t ht
  obtain ⟨r,⟨x,hx,rfl⟩,hx'⟩ := exists_lt_of_lt_csSup h₁ (sub_lt_self (sSup s) he)
  exact ⟨x,hx,fun y hy => (le_csSup h₂ ⟨y,hy,rfl⟩).trans (sub_lt_iff_lt_add.mp hx').le⟩

def blank : Worlds := std ∅

theorem optimizeBlank (ε : ℝˢ) (he : 0 < ε) :
    ∃ p : Menu ⟶ᵢ Read,
      ∀ m : Menu, (∃ f, f ∈ m) → (∃ y, ∀ f ∈ m, f blank ≤ y) →
        p m ∈ m ∧ ∀ f ∈ m, f blank ≤ p m blank + ε := by

  unfold blank
  (suffices q0 : ∀ (ε : ℝ), OfNat.ofNat (nat_lit 0) < ε → ∃ (p : ((World → ℝ) → Prop) → World → ℝ), ∀ (m : (World → ℝ) → Prop), (∃ (f : World → ℝ), m f) → (∃ (y : ℝ), ∀ (f : World → ℝ), m f → f ∅ ≤ y) → m
     (p m) ∧ ∀ (f : World → ℝ), m f → f ∅ ≤ p m ∅ + ε from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed ℝ
      let q10 := GermKit.U.standard Type
      let q15 := fixed Prop
      let q22 := Arr Menu Read
      let q76 : (Hy World) := std ∅
      have q142 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q140 := (fun (q2 : ShelfModel.Sample → ℝ)
        (q3 : Rep q1 ε q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ ε _ q2 q5 q3 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q6 :); have q139 := (fun (q8 : Reidx q1)
        (q9 : ∀ (i : ShelfModel.Sample), 0 < q2 (q8.run i)) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q8.stage) (@Transfer.tr_std q8.stage Type World) :);
        have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q4 _ (fun i => ℝ) q11 (@Transfer.tr_std q8.stage Type ℝ) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :);
        have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q8.stage) q13 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q15 _ (fun i => Prop) q14
        (@Transfer.tr_std q8.stage Type Prop) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Menu _ (fun i => (World → ℝ) → Prop)
        (@Transfer.Prog.models_empty q8.stage) q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Read _ (fun i => World → ℝ) q18 q13 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :);
        have q135 := (fun (q21 : Obj.El q22) (q23 : Reidx q8.stage) (q24 : ShelfModel.Sample → ((World → ℝ) → Prop) → World → ℝ) (q25 : Rep q23.stage q21 q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Worlds _
        (fun i => World) (@Transfer.Prog.models_empty q23.stage) (@Transfer.tr_std q23.stage Type World) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q4 _ (fun i => ℝ) q26 (@Transfer.tr_std q23.stage Type ℝ) :);
        have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q23.stage) q28 :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q15 _ (fun i => Prop) q29 (@Transfer.tr_std q23.stage Type Prop) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :);
        have q133 : (∀ (q32 : Obj.El Menu) (q33 : Reidx q23.stage) (q34 : ShelfModel.Sample → (World → ℝ) → Prop), Rep q33.stage (α := fun (i : ShelfModel.Sample) => (World → ℝ) → Prop) q32 q34 → Transfer.Tr q33.stage
          ((∃ (x : Obj.El Read), x ∈ q32) → (∃ (x : Obj.El q4), ∀ f ∈ q32, ieval f q76 ≤ x) → ieval q21 q32 ∈ q32 ∧ ∀ x ∈ q32, ieval x q76 ≤ ieval (ieval q21 q32) q76 + ε) fun (i : ShelfModel.Sample) => (∃ (y : Sigma.snd (β := fun
          (ρ : Unit) => Type) (Sigma.fst (β := fun (ρ : (_ : Unit) × Type) => Type) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Type) (Sigma.mk (β := fun (ρ : Unit) => Type) () World) ℝ)) → Sigma.snd (β := fun (ρ : (_ : Unit) × Type) =>
          Type) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Type) (Sigma.mk (β := fun (ρ : Unit) => Type) () World) ℝ)), q34 i y) → (∃ (y : ℝ), ∀ (f : World → ℝ), q34 i f → f ∅ ≤ y) → Sigma.snd (β := fun (ρ : Unit) => Prop) (Sigma.mk
          (β := fun (ρ : Unit) => Prop) () (q34 i (q24 (q33.run i) (q34 i)))) ∧ ∀ (y : World → ℝ), q34 i y → y ∅ ≤ q24 (q33.run i) (q34 i) ∅ + q2 (q8.run (q23.run (q33.run i)))) := (fun (q32 : Obj.El Menu) (q33 : Reidx q23.stage)
        (q34 : ShelfModel.Sample → (World → ℝ) → Prop) (q35 : Rep q33.stage q32 q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q33.stage)
        (@Transfer.tr_std q33.stage Type World) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q4 _ (fun i => ℝ) q36 (@Transfer.tr_std q33.stage Type ℝ) :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q37 :); have q53 := (fun (q39 : Obj.El Read) (q40 : Reidx q33.stage) (q41 : ShelfModel.Sample → World → ℝ) (q42 : Rep q40.stage q39 q41) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Worlds _
        (fun i => World) (@Transfer.Prog.models_empty q40.stage) (@Transfer.tr_std q40.stage Type World) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q4 _ (fun i => ℝ) q43 (@Transfer.tr_std q40.stage Type ℝ) :);
        have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q40.stage) q45 :);
        have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q15 _ (fun i => Prop) q46 (@Transfer.tr_std q40.stage Type Prop) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Read q15) _ q32 _ (fun i => q34
        (q40.run i)) q47 (Rep.reidx q35 q40) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Read _ q39 _ q41 q48 q42 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Read q15 q32 q39) _ q49 :);
        have q51 := (Transfer.Prog.models_push _ (fun ρ => Prop) q15 _ (ieval q32 q39) _ (fun i => q34 (q40.run i) (q41 i)) (@Transfer.Prog.models_empty q40.stage) q50 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q51 :) :);
        have q54 := (Transfer.tr_ex Read _ (fun f => f ∈ q32) _ q38 q53 :); have q83 := (fun (q55 : Obj.El q4) (q56 : Reidx q33.stage) (q57 : ShelfModel.Sample → ℝ) (q58 : Rep q56.stage q55 q57) => have q59 := (Transfer.Prog.models_push _
        (fun ρ => Type) q10 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q56.stage) (@Transfer.tr_std q56.stage Type World) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q4 _ (fun i => ℝ) q59
        (@Transfer.tr_std q56.stage Type ℝ) :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q60 :); have q81 := (fun (q62 : Obj.El Read) (q63 : Reidx q56.stage) (q64 : ShelfModel.Sample → World → ℝ)
        (q65 : Rep q63.stage q62 q64) => have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q63.stage) (@Transfer.tr_std q63.stage Type World) :);
        have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q4 _ (fun i => ℝ) q66 (@Transfer.tr_std q63.stage Type ℝ) :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q67 :);
        have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q63.stage) q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q15 _ (fun i => Prop) q69
        (@Transfer.tr_std q63.stage Type Prop) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Read q15) _ q32 _ (fun i => q34 (q56.run (q63.run i))) q70 (Rep.reidx (Rep.reidx q35 q56) q63) :);
        have q72 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Read _ q62 _ q64 q71 q65 :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Read q15 q32 q62) _ q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ =>
        Prop) q15 _ (ieval q32 q62) _ (fun i => q34 (q56.run (q63.run i)) (q64 i)) (@Transfer.Prog.models_empty q63.stage) q73 :); have q75 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q74 :);
        have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Worlds q4 q62 q76) _ (@Transfer.Prog.models_push _ _ _ _ _ q76 _ _ (@Transfer.Prog.models_push _ _ _ _ _ q62 _ q64 q67 q65) (@Transfer.tr_std _ _ _)) :);
        have q78 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (ieval q62 q76) _ (fun i => q64 i ∅) (@Transfer.Prog.models_empty q63.stage) q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q55 _ (fun i => q57
        (q63.run i)) q78 (Rep.reidx q58 q63) :); have q80 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q79 :); (Transfer.tr_arrow (q62 ∈ q32) _ _ _ q75 q80 :) :); (Transfer.tr_all Read _ (fun f => f ∈ q32 → ieval f q76 ≤ q55)
        (fun i f => q34 (q56.run i) f → f ∅ ≤ q57 i) q61 q81 :) :); have q84 := (Transfer.tr_ex _ _ (fun y => ∀ f ∈ q32, ieval f q76 ≤ y) (fun i y => ∀ (f : World → ℝ), q34 i f → f ∅ ≤ y) (@Transfer.tr_std q33.stage Type ℝ) q83 :);
        let q85 := (ieval q21 q32 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Menu _ (fun i => (World → ℝ) → Prop) (@Transfer.Prog.models_empty q33.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ _ _ q10 _ q15 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q10 _ _ _ _ (@Transfer.Prog.models_empty q33.stage) q38) (@Transfer.tr_std _ Type Prop))) :); have q87 := (Transfer.Prog.models_push _
        (fun ρ => Type) q10 _ Read _ (fun i => World → ℝ) q86 q38 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q22 _ q21 _ (fun i => q24 (q33.run i)) q87 (@Rep.reidx _ q22 _ q21 q24 q25 q33) :);
        have q89 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Menu _ q32 _ q34 q88 q35 :); have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Menu Read q21 q32) _ q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q10 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q33.stage) q38 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q15 _ (fun i => Prop) q91 (@Transfer.tr_std q33.stage Type Prop) :);
        have q93 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Read q15) _ q32 _ q34 q92 q35 :); have q94 := (@Transfer.Prog.models_push q33.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ =>
        ρ.1.1.2) Read (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Read q15) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q10 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q10 Transfer.Prog.empty Read) q15) q32) q85 (fun i => ⟨⟨⟨PUnit.unit, World → ℝ⟩, Prop⟩, q34 i⟩) (fun i => q24 (q33.run i) (q34 i)) q93 q90 :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 Read q15 q32 q85) _ q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Prop) q15 _ (ieval q32 q85) _ (fun i => q34 i (q24 (q33.run i) (q34 i))) (@Transfer.Prog.models_empty q33.stage) q95 :);
        have q97 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q96 :); let q114 := (ieval q85 q76 :); have q130 := (fun (q98 : Obj.El Read) (q99 : Reidx q33.stage) (q100 : ShelfModel.Sample → World → ℝ)
        (q101 : Rep q99.stage q98 q100) => have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q99.stage) (@Transfer.tr_std q99.stage Type World) :);
        have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q4 _ (fun i => ℝ) q102 (@Transfer.tr_std q99.stage Type ℝ) :); have q104 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q103 :);
        have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q99.stage) q104 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q15 _ (fun i => Prop) q105
        (@Transfer.tr_std q99.stage Type Prop) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Read q15) _ q32 _ (fun i => q34 (q99.run i)) q106 (Rep.reidx q35 q99) :); have q108 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) Read _ q98 _ q100 q107 q101 :); have q109 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Read q15 q32 q98) _ q108 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Prop) q15 _ (ieval q32 q98) _
        (fun i => q34 (q99.run i) (q100 i)) (@Transfer.Prog.models_empty q99.stage) q109 :); have q111 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q110 :); have q112 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 Worlds q4 q98 q76) _ (@Transfer.Prog.models_push _ _ _ _ _ q76 _ _ (@Transfer.Prog.models_push _ _ _ _ _ q98 _ q100 q103 q101) (@Transfer.tr_std _ _ _)) :); have q113 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q4 _ (ieval q98 q76) _ (fun i => q100 i ∅) (@Transfer.Prog.models_empty q99.stage) q112 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Menu _ (fun i => (World → ℝ) → Prop)
        (@Transfer.Prog.models_empty q99.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q106) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Read _ (fun i => World → ℝ) q115 q104 :); have q117 := (Rep.reidx
        (@Rep.reidx _ q22 _ q21 q24 q25 q33) q99 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q22 _ q21 _ (fun i => q24 (q33.run (q99.run i))) q116 q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) Menu _ q32 _ (fun i => q34 (q99.run i)) q118 (Rep.reidx q35 q99) :); have q120 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Menu Read q21 q32) _ q119 :); have q121 := (@Transfer.Prog.models_push q99.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Worlds q4) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q10 Transfer.Prog.empty Worlds) q4) q85
        (fun i => ⟨⟨PUnit.unit, World⟩, ℝ⟩) (fun i => q24 (q33.run (q99.run i)) (q34 (q99.run i))) q103 q120 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Worlds _ q76 _ (fun i => ∅) q121
        (@Transfer.tr_std q99.stage World ∅) :); have q123 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Worlds q4 q85 q76) _ q122 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q114 _ (fun i => q24 (q33.run
        (q99.run i)) (q34 (q99.run i)) ∅) (@Transfer.Prog.models_empty q99.stage) q123 :); have q125 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q23) q33) q99 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ ε _
        (fun i => q2 (q8.run (q23.run (q33.run (q99.run i))))) q124 q125 :); have q127 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q114 ε) _ q126 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _
        (q114 + ε) _ (fun i => q24 (q33.run (q99.run i)) (q34 (q99.run i)) ∅ + q2 (q8.run (q23.run (q33.run (q99.run i))))) q113 q127 :); have q129 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q128 :); (Transfer.tr_arrow
        (q98 ∈ q32) _ _ _ q111 q129 :) :); have q131 := (Transfer.tr_all Read _ (fun f => f ∈ q32 → ieval f q76 ≤ q114 + ε) (fun i f => q34 i f → f ∅ ≤ q24 (q33.run i) (q34 i) ∅ + q2 (q8.run (q23.run (q33.run i)))) q38 q130 :);
        have q132 := (Transfer.tr_arrow _ _ _ _ q84 (Transfer.tr_and (q85 ∈ q32) _ _ _ q97 q131) :); (Transfer.tr_arrow _ _ _ _ q54 q132 :) :); (@Transfer.tr_all q23.stage Menu (fun i => (World → ℝ) → Prop) (fun m =>
        (∃ f, f ∈ m) → (∃ y, ∀ f ∈ m, ieval f q76 ≤ y) → ieval q21 m ∈ m ∧ ∀ f ∈ m, ieval f q76 ≤ ieval (ieval q21 m) q76 + ε) (fun i m => (∃ f, m f) → (∃ y, ∀ (f : World → ℝ), m f → f ∅ ≤ y) → m
        (q24 i m) ∧ ∀ (f : World → ℝ), m f → f ∅ ≤ q24 i m ∅ + q2 (q8.run (q23.run i))) q31 q133 :) :); have q136 := (@Transfer.tr_ex q8.stage q22 (fun i => ((World → ℝ) → Prop) → World → ℝ) (fun p =>
        ∀ (m : Obj.El Menu), (∃ f, f ∈ m) → (∃ y, ∀ f ∈ m, ieval f q76 ≤ y) → ieval p m ∈ m ∧ ∀ f ∈ m, ieval f q76 ≤ ieval (ieval p m) q76 + ε) (fun i p => ∀ (m : (World → ℝ) → Prop), (∃ f, m f) → (∃ y, ∀ (f : World → ℝ), m f → f ∅ ≤ y) → m
        (p m) ∧ ∀ (f : World → ℝ), m f → f ∅ ≤ p m ∅ + q2 (q8.run i)) q20 q135 :); have q138 := (Transfer.finish _ _ q136 (fun (q137 : ShelfModel.Sample) => q0 _ (q9 q137)) :); (Transfer.doneBase q8.stage _ q138 :) :);
        (Transfer.dischargeProof _ _ _ he _ q7 q139 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q140 :)
      exact Transfer.doneClose _ _ q142); clear ε he; intro ε he)
  classical
  have h (m : Reader → Prop) :
      ∃ g : Reader, (∃ f, m f) → (∃ y, ∀ f, m f → f ∅ ≤ y) →
        m g ∧ ∀ f, m f → f ∅ ≤ g ∅ + ε := by
    by_cases a : (∃ f, m f) ∧ (∃ y, ∀ f, m f → f ∅ ≤ y)
    · obtain ⟨x,h⟩ := approx_exists _ (fun f => f ∅) he a.1 a.2
      exact ⟨x,fun _ _ => h⟩
    exact ⟨0,fun h g => (a ⟨h,g⟩).elim⟩
  exact Classical.skolem.mp h

private def fallback (n : ¬Ready) : Observer Ready where
  eval f := f blank
  realize s _ _ _ := by
    obtain ⟨σ,hσ,e⟩ : ∃ σ : Hy Form,
        (Transfer.Prog.readProp ((_ : PUnit.{1}) × Form) (fun ρ => Supports (delta% ρ.2) fun x => True) (Transfer.Prog.push PUnit.{1} (fun ρ => Form) (fixed Form) Transfer.Prog.empty σ)) ∧ ∀ f : Read, f blank = 
                                                              (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Form) × (World → ℝ)) (fun ρ => ℝ) (fun ρ => DFunLike.coe (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
                                                                 ((_ : PUnit.{1}) × Form) (fun ρ => World → ℝ) Read (Transfer.Prog.push PUnit.{1} (fun ρ => Form) (fixed Form) Transfer.Prog.empty σ) f) (fixed ℝ) (by
                                                                  (set_option backward.isDefEq.respectTransparency false in
                                                                   have q15 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World)
                                                                     (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type World) :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _
                                                                     (fun i => ℝ) q4 (@Transfer.tr_std q1 Type ℝ) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q13 := (fun
                                                                     (q2 : ShelfModel.Sample → Form) (q3 : Rep q1 σ q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Form) (fixed Form) _ σ _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                     have q12 := (fun (q7 : ShelfModel.Sample → World → ℝ) (q8 : Rep q1 f q7) => have q10 := (Transfer.Prog.models_push _ (fun ρ => World → ℝ) Read _ f _ q7 q9 q8 :);
                                                                     have q11 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => DFunLike.coe ρ.1.2 ρ.2) _ (fixed ℝ) _ q10 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q11 :) :);
                                                                     (Transfer.dischargeFixed _ _ Read _ _ q6 q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Form) q13 :)
                                                                   exact Transfer.doneClose _ _ q15))) := by
      (suffices q0 : ∀ (capture : World), ∃ σ, (Supports σ fun x => True) ∧ ∀ (f : World → ℝ), f capture = DFunLike.coe σ f from (by
          set_option backward.isDefEq.respectTransparency false in
          have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → World) (q3 : Rep q1 blank q2) => have q41 := (fun (q4 : Hy Form) (q5 : Reidx q1) (q6 : ShelfModel.Sample → Form) (q7 : Rep q5.stage q4 q6) =>
            have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q5.stage) (@Transfer.tr_std q5.stage Type World) :);
            have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q8 (@Transfer.tr_std q5.stage Type ℝ) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :);
            have q37 := (fun (q11 : Obj.El Read) (q12 : Reidx q5.stage) (q13 : ShelfModel.Sample → World → ℝ) (q14 : Rep q12.stage q11 q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _
            (fun i => World) (@Transfer.Prog.models_empty q12.stage) (@Transfer.tr_std q12.stage Type World) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q15
            (@Transfer.tr_std q12.stage Type ℝ) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Worlds (fixed ℝ)) _ q11 _ q13 q16 q14 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Worlds _ blank _
            (fun i => q2 (q5.run (q12.run i))) q17 (Rep.reidx (Rep.reidx q3 q5) q12) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Worlds (fixed ℝ) q11 blank) _ q18 :); have q34 := (fun (q20 : ShelfModel.Stage) =>
            have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q20) (@Transfer.tr_std q20 Type World) :); have q24 := (Transfer.Prog.models_push _
            (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q23 (@Transfer.tr_std q20 Type ℝ) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q32 := (fun
            (q21 : ShelfModel.Sample → Form) (q22 : Rep q20 q4 q21) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Form) (fixed Form) _ q4 _ q21 (@Transfer.Prog.models_empty q20) q22 :); have q31 := (fun
            (q26 : ShelfModel.Sample → World → ℝ) (q27 : Rep q20 q11 q26) => have q29 := (Transfer.Prog.models_push _ (fun ρ => World → ℝ) Read _ q11 _ q26 q28 q27 :); have q30 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
            DFunLike.coe ρ.1.2 ρ.2) _ (fixed ℝ) _ q29 (@Transfer.tr_std q20 Type ℝ) :); (Transfer.doneBase q20 _ q30 :) :); (Transfer.dischargeFixed _ _ Read _ _ q25 q31 :) :); (Transfer.dischargeFixed _ _ _ _ _
            (@Transfer.tr_std q20 Type Form) q32 :) :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q34) _ (@Transfer.Prog.models_push _ _ _ _ _ q11 _ q13 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _
            (@Transfer.Prog.models_empty q12.stage) (@Rep.reidx _ _ _ q4 q6 q7 q12)) q14) :); (Transfer.tr_eq _ _ (ieval q11 blank) _ _ _ q19 q35 :) :); have q38 := (@Transfer.tr_all q5.stage Read (fun i => World → ℝ) (fun f =>
            ieval f blank = Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Form) × (World → ℝ)) (fun ρ => ℝ) (fun ρ => DFunLike.coe ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Form) (fun ρ => World → ℝ) Read
            (Transfer.Prog.push PUnit.{1} (fun ρ => Form) (fixed Form) Transfer.Prog.empty q4) f) (fixed ℝ) (Transfer.doneClose (Transfer.charge (Transfer.charge ShelfModel.Stage.first Read f) (fixed Form) q4) (Transfer.Prog.Fits
            ((_ : (_ : PUnit.{1}) × Form) × (World → ℝ)) (fun ρ => ℝ) (fun ρ => DFunLike.coe ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Form) (fun ρ => World → ℝ) Read (Transfer.Prog.push PUnit.{1} (fun ρ => Form)
            (fixed Form) Transfer.Prog.empty q4) f) (fixed ℝ)) fun j => Transfer.dischargeFixed (Transfer.charge ShelfModel.Stage.first Read f) (Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × Form) × (World → ℝ)) (fun ρ => ℝ) (fun ρ =>
            DFunLike.coe ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Form) (fun ρ => World → ℝ) Read (Transfer.Prog.push PUnit.{1} (fun ρ => Form) (fixed Form) Transfer.Prog.empty q4) f) (fixed ℝ)) (fixed Form) q4 Form
            (Transfer.tr_std Type Form) fun y h => Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × Form) × (World → ℝ)) (fun ρ => ℝ) (fun ρ => DFunLike.coe ρ.1.2 ρ.2) (Transfer.Prog.push
            ((_ : PUnit.{1}) × Form) (fun ρ => World → ℝ) Read (Transfer.Prog.push PUnit.{1} (fun ρ => Form) (fixed Form) Transfer.Prog.empty q4) f) (fixed ℝ)) Read f (World → ℝ) (Transfer.Prog.rep_readType
            ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
            (GermKit.U.standard Type) Transfer.Prog.empty Worlds) (fixed ℝ)) (fun i => ⟨⟨PUnit.unit, World⟩, ℝ⟩) (Transfer.Prog.models_push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
            (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Worlds) (fixed ℝ) (fun i => ⟨PUnit.unit, World⟩) (fun i => ℝ) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Type)
            (GermKit.U.standard Type) Transfer.Prog.empty Worlds (fun i => PUnit.unit) (fun i => World) Transfer.Prog.models_empty (Transfer.tr_std Type World)) (Transfer.tr_std Type ℝ))) fun y_1 h_1 => Transfer.doneBase j
            (Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × Form) × (World → ℝ)) (fun ρ => ℝ) (fun ρ => DFunLike.coe ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Form) (fun ρ => World → ℝ) Read (Transfer.Prog.push PUnit.{1} (fun ρ => Form)
            (fixed Form) Transfer.Prog.empty q4) f) (fixed ℝ)) (Transfer.Prog.fits ((_ : (_ : PUnit.{1}) × Form) × (World → ℝ)) (fun ρ => ℝ) (fun ρ => DFunLike.coe ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Form) (fun ρ =>
            World → ℝ) Read (Transfer.Prog.push PUnit.{1} (fun ρ => Form) (fixed Form) Transfer.Prog.empty q4) f) (fixed ℝ) (fun i => ⟨⟨PUnit.unit, y i⟩, y_1 i⟩) (Transfer.Prog.models_push ((_ : PUnit.{1}) × Form) (fun ρ => World → ℝ) Read
            (Transfer.Prog.push PUnit.{1} (fun ρ => Form) (fixed Form) Transfer.Prog.empty q4) f (fun i => ⟨PUnit.unit, y i⟩) y_1 (Transfer.Prog.models_push PUnit.{1} (fun ρ => Form) (fixed Form) Transfer.Prog.empty q4 (fun i =>
            PUnit.unit) y Transfer.Prog.models_empty h) h_1) (Transfer.tr_std Type ℝ)))) (fun i f => f (q2 (q5.run i)) = DFunLike.coe (q6 i) f) q10 q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Form) (fixed Form) _ q4 _ q6
            (@Transfer.Prog.models_empty q5.stage) q7 :); have q40 := (Transfer.Prog.tr_readProp _ (fun ρ => Supports ρ.2 fun x => True) _ _ q39 :); (Transfer.tr_and _ _ _ _ q40 q38 :) :); have q42 := (Transfer.tr_ex _ _ (fun σ =>
            Transfer.Prog.readProp ((_ : PUnit.{1}) × Form) (fun ρ => Supports ρ.2 fun x => True) (Transfer.Prog.push PUnit.{1} (fun ρ => Form) (fixed Form) Transfer.Prog.empty σ) ∧ ∀ (f : Obj.El Read), ieval f blank = Transfer.Prog.read
            ((_ : (_ : PUnit.{1}) × Form) × (World → ℝ)) (fun ρ => ℝ) (fun ρ => DFunLike.coe ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Form) (fun ρ => World → ℝ) Read (Transfer.Prog.push PUnit.{1} (fun ρ => Form)
            (fixed Form) Transfer.Prog.empty σ) f) (fixed ℝ) (Transfer.doneClose (Transfer.charge (Transfer.charge ShelfModel.Stage.first Read f) (fixed Form) σ) (Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × Form) × (World → ℝ)) (fun ρ => ℝ)
            (fun ρ => DFunLike.coe ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Form) (fun ρ => World → ℝ) Read (Transfer.Prog.push PUnit.{1} (fun ρ => Form) (fixed Form) Transfer.Prog.empty σ) f) (fixed ℝ)) fun j =>
            Transfer.dischargeFixed (Transfer.charge ShelfModel.Stage.first Read f) (Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × Form) × (World → ℝ)) (fun ρ => ℝ) (fun ρ => DFunLike.coe ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Form)
            (fun ρ => World → ℝ) Read (Transfer.Prog.push PUnit.{1} (fun ρ => Form) (fixed Form) Transfer.Prog.empty σ) f) (fixed ℝ)) (fixed Form) σ Form (Transfer.tr_std Type Form) fun y h => Transfer.dischargeFixed ShelfModel.Stage.first
            (Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × Form) × (World → ℝ)) (fun ρ => ℝ) (fun ρ => DFunLike.coe ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Form) (fun ρ => World → ℝ) Read (Transfer.Prog.push PUnit.{1} (fun ρ => Form)
            (fixed Form) Transfer.Prog.empty σ) f) (fixed ℝ)) Read f (World → ℝ) (Transfer.Prog.rep_readType ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
            (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Worlds) (fixed ℝ)) (fun i => ⟨⟨PUnit.unit, World⟩, ℝ⟩) (Transfer.Prog.models_push ((_ : PUnit.{1}) × Type)
            (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Worlds) (fixed ℝ) (fun i => ⟨PUnit.unit, World⟩) (fun i => ℝ)
            (Transfer.Prog.models_push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Worlds (fun i => PUnit.unit) (fun i => World) Transfer.Prog.models_empty (Transfer.tr_std Type World)) (Transfer.tr_std Type ℝ)))
            fun y_1 h_1 => Transfer.doneBase j (Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × Form) × (World → ℝ)) (fun ρ => ℝ) (fun ρ => DFunLike.coe ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Form) (fun ρ => World → ℝ) Read
            (Transfer.Prog.push PUnit.{1} (fun ρ => Form) (fixed Form) Transfer.Prog.empty σ) f) (fixed ℝ)) (Transfer.Prog.fits ((_ : (_ : PUnit.{1}) × Form) × (World → ℝ)) (fun ρ => ℝ) (fun ρ => DFunLike.coe ρ.1.2 ρ.2) (Transfer.Prog.push
            ((_ : PUnit.{1}) × Form) (fun ρ => World → ℝ) Read (Transfer.Prog.push PUnit.{1} (fun ρ => Form) (fixed Form) Transfer.Prog.empty σ) f) (fixed ℝ) (fun i => ⟨⟨PUnit.unit, y i⟩, y_1 i⟩) (Transfer.Prog.models_push
            ((_ : PUnit.{1}) × Form) (fun ρ => World → ℝ) Read (Transfer.Prog.push PUnit.{1} (fun ρ => Form) (fixed Form) Transfer.Prog.empty σ) f (fun i => ⟨PUnit.unit, y i⟩) y_1 (Transfer.Prog.models_push PUnit.{1} (fun ρ => Form)
            (fixed Form) Transfer.Prog.empty σ (fun i => PUnit.unit) y Transfer.Prog.models_empty h) h_1) (Transfer.tr_std Type ℝ)))) (fun i σ => (Supports σ fun x => True) ∧ ∀ (f : World → ℝ), f (q2 i) = DFunLike.coe σ f)
            (@Transfer.tr_std q1 Type Form) q41 :); have q44 := (Transfer.finish _ _ q42 (fun (q43 : ShelfModel.Sample) => q0 (q2 q43)) :); (Transfer.doneBase q1 _ q44 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type World) q45 :)
          exact Transfer.doneClose _ _ q47); intro capture)
      exact ⟨LinearMap.proj _, ⟨fun _ => rfl, fun _ _ _ h => h _ trivial⟩, fun _ => rfl⟩
    exact ⟨σ,hσ,fun h => (n h).elim,fun f _ => e f⟩

private theorem fallback_spec (n : ¬Ready) : Spec (fallback n) where
  opt s _ h := by
    have hp : 0 < precision := by unfold precision; dsimp only; (set_option backward.isDefEq.respectTransparency false in
                                                                 let q2 := max 2 (hexp (hlog (hlog horizonH) / hlog (hlog (hlog (hlog horizonH)))))
                                                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                 let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                 let q5 := Tropic.Step.one q4
                                                                 have q6 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => q5) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 q2 2) fun h =>
                                                                   q2) }) 0 2 11 rfl rfl
                                                                 have q7 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => q5) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 q2 2) fun h =>
                                                                   q2) }) 1 q5 11 rfl rfl
                                                                 have q8 := Tropic.Lin.rscale _ _ _ _ q6 _ _ q7 _ _ (Tropic.Op.castRow q4 2)
                                                                 have q9 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 2 _ 11 rfl rfl) _ _ q6 q2 _ (@Tropic.spot_intro q4 _ 3 q2 11 rfl rfl)
                                                                   (@Tropic.Op.subRow q4 q2 _))
                                                                 have q10 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q8 _ q9)
                                                                 have q13 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => q5) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 q2 2) fun h =>
                                                                   q2) }) 3 q2 11 rfl rfl
                                                                 have q15 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => q5) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 q2 2) fun h =>
                                                                   q2) }) 2 (Tropic.Op.sub q4 q2 2) 11 rfl rfl
                                                                 have q16 := Tropic.Op.maxX q4 2 (hexp (hlog (hlog horizonH) / hlog (hlog (hlog (hlog horizonH)))))
                                                                 have q19 := fun (q1 : ¬0 < q2) => have q12 := (fun (q11 : ¬Tropic.Good q4 true true q2) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 _ q2) q11) :);
                                                                   have q14 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q13 (Classical.byContradiction q12) :); have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                   (Nat.pow 11 3))) q14 (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Lin.ofGood _ _ true q5 false _ _ q15 q16) :);
                                                                   (Tropic.Lin.finish q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => q5) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 q2 2) fun h =>
                                                                      q2) }) true q5 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                                      (Tropic.Pack.spot (Nat.pow 11 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                      (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Lin.plus _ _ _ _ _ q10 _ q17) 1 (@Tropic.checked q4 _ _ 11 rfl rfl)
                                                                      (Tropic.Step.pos_one q4) :)
                                                                 exact Classical.byContradiction q19)
    have he : 0 < 1/precision^2 := by (set_option backward.isDefEq.respectTransparency false in
                                       let q2 := precision ^ 2
                                       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                       let q5 := Tropic.Op.inv q4 q2
                                       have q6 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => 1 / q2) fun h => q5 }) 0 (1 / q2) 5 rfl rfl
                                       have q7 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => 1 / q2) fun h => q5 }) 1 q5 5 rfl rfl
                                       have q8 := Tropic.Op.scaleMul _ _ _ (1 / q2) _ _ (Tropic.Op.divRow q4 (Tropic.Step.one q4) q2) (Tropic.Op.oneRow q4)
                                       have q9 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rscale _ _ _ _ q6 _ _ q7 _ _ q8)
                                       have q15 := Tropic.Op.ltNot q4 (Tropic.Step.zero q4) precision
                                       have q16 := Iff.mpr (Tropic.Step.inv_good q4 q2 q5 rfl true false) (Tropic.Step.pow_even q4 precision q2 1 rfl)
                                       have q20 := fun (q14 : Tropic.Good q4 true true q5) => have q17 := (Iff.mp (Tropic.Step.inv_good q4 q2 q5 rfl false false) (Tropic.Step.sign_zero _ _ q16 q14) :); have q18 := (@Iff.mp
                                         (Tropic.Good q4 false false q2) (Tropic.Good q4 false false precision) (Tropic.Step.pow_zero_link q4 precision q2 1 rfl) q17 :);
                                         (@Iff.mp (0 < precision) (¬Tropic.Good q4 true true precision) q15 hp (Tropic.Step.of_zero q4 precision true q18) :)
                                       have q22 := fun (q1 : ¬0 < 1 / q2) => have q11 := (fun (q10 : ¬Tropic.Good q4 true true (1 / q2)) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 _ _) q10) :); have q12 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q6
                                         (Classical.byContradiction q11) :); have q13 := (Tropic.Lin.plus _ _ _ _ _ q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0))) q12 :);
                                         (Tropic.Lin.finish q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => 1 / q2) fun h => q5 }) true q5 true (Tropic.Pack.spot (Nat.pow 5 1)) (@Tropic.spot_intro _ _ 1 _ 5 rfl rfl) (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 5 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 5 1)) 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 5 0)))) q13 0 (@Tropic.checked q4 _ _ 5 rfl rfl) q20 :)
                                       exact Classical.byContradiction q22)
    obtain ⟨p,hp⟩ := optimizeBlank _ he
    refine ⟨p, fun m hm => ?_⟩
    have hh := Observer.of_around h m hm
    change (∃ f, f ∈ m) ∧ ∀ f ∈ m, Box (f blank) at hh
    have u := hp m hh.1 ⟨precision, fun f hf => by linarith [(hh.2 f hf).1]⟩

    refine ⟨u.1, fun f hf => ?_⟩
    change Wins (p m blank) (f blank)
    unfold Wins
    linarith [u.2 f hf, mul_le_mul_of_nonneg_left (hh.2 f hf).1.le he.le]

theorem has : ∃ ω : Observer Ready, Spec ω := by
  by_cases h : Ready
  · rw [eq_true h]; exact h
  · exact ⟨_,fallback_spec h⟩

end Oracle
end OAI.NumberTheory.RankCircuits.NSA
