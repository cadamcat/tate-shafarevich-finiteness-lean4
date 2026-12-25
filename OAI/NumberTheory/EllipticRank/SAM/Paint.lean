-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Mask
public import OAI.NumberTheory.EllipticRank.SAM.Return

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}
variable {A : NSA.Obj.{0}}
open Mask Flag IPred
namespace Screen
variable (s : Screen A V)

def high (f : A ⟶ᵢ fixed ℝ) (t : ℝˢ) : IPred A := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℝ) × ((delta% (delta% ρ.1).2) → ℝ)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → Prop) (fun ρ a =>
  (delta% (delta% ρ.1).2) ≤ (delta% ρ.2) a) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℝ) (fun ρ => (delta% (delta% ρ.1).2) → ℝ) (Arr A (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℝ) (fixed ℝ)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) t) f) (IPred A) (by
                                                      (set_option backward.isDefEq.respectTransparency false in
                                                       have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : NSA.Rep q1 t q2) => have q20 := (fun (q4 : ShelfModel.Sample → Type)
                                                         (q5 : NSA.Rep q1 A q4) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q4 (@Transfer.Prog.models_empty q1) q5 :);
                                                         have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q6 (@Transfer.tr_std q1 Type ℝ) :);
                                                         have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q18 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q4 (q9.run i) → ℝ)
                                                         (q11 : NSA.Rep q9.stage f q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4 (q9.run i))
                                                         (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ t _ (fun i => q2 (q9.run i)) q12 (Rep.reidx q3 q9) :);
                                                         have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr A (fixed ℝ)) _ f _ q10 q13 q11 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                         (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q12 (@Transfer.tr_std q9.stage Type Prop) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :);
                                                         have q17 := (@Transfer.Prog.fits q9.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℝ) × (ρ.1.2 → ℝ)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ a => ρ.1.2 ≤ ρ.2 a) (Transfer.Prog.push
                                                         ((_ : (_ : PUnit.{1}) × Type) × ℝ) (fun ρ => ρ.1.2 → ℝ) (Arr A (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                         Type) (GermKit.U.standard Type) Transfer.Prog.empty A) t) f) (IPred A) (fun i => ⟨⟨⟨PUnit.unit, q4 (q9.run i)⟩, q2 (q9.run i)⟩, q10 i⟩) q14 q16 :);
                                                         (Transfer.doneBase q9.stage _ q17 :) :); (Transfer.discharge _ _ (Arr A (fixed ℝ)) _ _ q8 q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q20 :) :);
                                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q22 :)
                                                       exact Transfer.doneClose _ _ q24))
@[simp] theorem mem_high {f : A ⟶ᵢ fixed ℝ} {t : ℝˢ} {a : A} :
    a ∈ high f t ↔ t ≤ f a := by (suffices q0 : ∀ {A : Type} {t : ℝ} {f : A → ℝ} {a : A}, (fun a => t ≤ f a) a ↔ t ≤ f a from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     let q4 := GermKit.U.standard Type
                                     let q7 := fixed ℝ
                                     let q14 := Arr A q7
                                     have q40 := fun (q18 : ShelfModel.Stage) => have q38 := (fun (q19 : ShelfModel.Sample → ℝ) (q20 : NSA.Rep q18 t q19) => have q36 := (fun (q21 : ShelfModel.Sample → Type) (q22 : NSA.Rep q18 A q21) =>
                                       have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q21 (@Transfer.Prog.models_empty q18) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => ℝ) q23
                                       (@Transfer.tr_std q18 Type ℝ) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q35 := (fun (q26 : Reidx q18) (q27 : (i : ShelfModel.Sample) → q21 (q26.run i) → ℝ)
                                       (q28 : NSA.Rep q26.stage f q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q21 (q26.run i)) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx q22 q26) :);
                                       have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ t _ (fun i => q19 (q26.run i)) q29 (Rep.reidx q20 q26) :); have q31 := (Transfer.Prog.models_push _ (fun ρ =>
                                       ρ.1.2 → ℝ) q14 _ f _ q27 q30 q28 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q29 (@Transfer.tr_std q26.stage Type Prop) :);
                                       have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q32 :); have q34 := (@Transfer.Prog.fits q26.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℝ) × (ρ.1.2 → ℝ)) (fun ρ => ρ.1.1.2 → Prop)
                                       (fun ρ a => ρ.1.2 ≤ ρ.2 a) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℝ) (fun ρ => ρ.1.2 → ℝ) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℝ) q7
                                       (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) t) f) (IPred A) (fun i => ⟨⟨⟨PUnit.unit, q21 (q26.run i)⟩, q19 (q26.run i)⟩, q27 i⟩) q31 q33 :);
                                       (Transfer.doneBase q26.stage _ q34 :) :); (Transfer.discharge _ _ q14 _ _ q25 q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 (Type 1) Type) q36 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type ℝ) q38 :)
                                     have q69 := fun (q1 : ShelfModel.Stage) => have q67 := (fun (q2 : ShelfModel.Sample → Type) (q3 : NSA.Rep q1 A q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q2
                                       (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => ℝ) q8 (@Transfer.tr_std q1 Type ℝ) :); have q10 := (Transfer.Prog.rep_readType _
                                       (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q65 := (fun (q5 : ShelfModel.Sample → ℝ) (q6 : NSA.Rep q1 t q5) => have q64 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → q2 (q11.run i) → ℝ)
                                       (q13 : NSA.Rep q11.stage f q12) => have q62 := (fun (q15 : Reidx q11.stage) (q16 : (i : ShelfModel.Sample) → q2 (q11.run (q15.run i))) (q17 : NSA.Rep q15.stage a q16) =>
                                       have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q11.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q11) q15) :);
                                       have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ t _ (fun i => q5 (q11.run (q15.run i))) q41 (Rep.reidx (Rep.reidx q6 q11) q15) :); have q43 := (Transfer.Prog.models_push _ (fun ρ =>
                                       ρ.1.2 → ℝ) q14 _ f _ (fun i => q12 (q15.run i)) q42 (Rep.reidx q13 q15) :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q40) _ q43 :); have q45 := (Transfer.Prog.models_push _
                                       (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q41 (@Transfer.tr_std q15.stage Type Prop) :); have q46 := (@Transfer.Prog.models_push q15.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                       ρ.1.2 → ρ.2) (Arr A (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) (fixed Prop)) (high f t)
                                       (fun i => ⟨⟨PUnit.unit, q2 (q11.run (q15.run i))⟩, Prop⟩) (fun i a => q5 (q11.run (q15.run i)) ≤ q12 (q15.run i) a) q45 q44 :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
                                       ρ.1.1.2) A _ a _ q16 q46 q17 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A (fixed Prop) (high f t) a) _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Prop)
                                       (fixed Prop) _ (ieval (high f t) a) _ (fun i => q5 (q11.run (q15.run i)) ≤ q12 (q15.run i) (q16 i)) (@Transfer.Prog.models_empty q15.stage) q48 :); have q50 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                       ρ.2) _ _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ t _ (fun i => q5 (q11.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q6 q11) q15) :);
                                       have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => ℝ) q41 (@Transfer.tr_std q15.stage Type ℝ) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q14 _ f _
                                       (fun i => q12 (q15.run i)) q52 (Rep.reidx q13 q15) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ a _ q16 q53 q17 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _
                                       (@ieval._proof_1 A q7 f a) _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ (ieval f a) _ (fun i => q12 (q15.run i) (q16 i)) q51 q55 :); have q57 := (Transfer.Prog.tr_readProp _
                                       (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q56 :); have q60 := (fun (q58 : ShelfModel.Sample) => @q0 (q2 (q11.run (q15.run q58))) (q5 (q11.run (q15.run q58))) (q12 (q15.run q58)) (q16 q58) :);
                                       have q61 := (Transfer.finish _ _ (Transfer.tr_iff (a ∈ high f t) _ _ _ q50 q57) q60 :); (Transfer.doneBase q15.stage _ q61 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q11) q62 :) :);
                                       (Transfer.discharge _ _ q14 _ _ q10 q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q65 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q67 :)
                                     exact Transfer.doneClose _ _ q69); clear A mem_high f t a; intro A t f a); rfl

/-- Realize internal label weights as a flag. Upper cuts are the
corresponding masks. Adding agrees with pointwise adding (see `Paint.add`). -/
structure Paint (x : A → ℝˢ) (X : V.Flag) : Prop where
  grain : ∃ g : Grain G, ∀ a, x a ∈ g
  coeff : ∃ f : A ⟶ᵢ fixed ℝ, (fun a => f a) = x
  cut (t) : ∃ p, X.cut t = s.atSet p ∧ ∀ a, a ∈ p ↔ t ≤ x a

def canvas (f : A ⟶ᵢ fixed ℝ) (g : Grain G) (h : ∀ a, f a ∈ g) : V.Flag :=
  .make (l := by exact fun I => plot_fun fun J r x a => Plot.app (s.legal_atSet J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℝ) × (ρ.1.2 → ℝ)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ a => ρ.1.2 ≤ ρ.2 a) (Transfer.Prog.plot_push
    ((_ : (_ : PUnit.{1}) × Type) × ℝ) (fun ρ => ρ.1.2 → ℝ) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) J) a)
    (legal_auto f J)))) g (fun t => s.atSet (high f t)) {
    le w := s.mono fun a => by simp only [mem_high]; exact w _ (h a)
    full w := s.all fun a => mem_high.mpr (w _ (h a))
    empty w := s.none fun a h' => (w _ (h a)).not_ge (mem_high.mp h')
  }

set_option maxRecDepth 100000 in
theorem legal_canvas : Legal s.canvas := by unfold canvas; (set_option backward.isDefEq.respectTransparency false in
                                                                     let q5 := fixed ℝ
                                                                     let q6 := Arr A q5
                                                                     let q8 := internalSpace Dyn
                                                                     let q30 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 → ρ.2
                                                                     let q35 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℝ) => ρ.1.2 → ℝ
                                                                     let q38 := fun (ρ : Sigma q35) (a : ρ.1.1.2) => ρ.1.2 ≤ ρ.2 a
                                                                     let q39 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A
                                                                     have q48 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Type)))
                                                                     have q143 := fun (q120 : NSA.Obj.El q6) (q121 : Grain G) (q122 : ∀ (a : NSA.Obj.El A), ieval q120 a ∈ q121) =>
                                                                       have q129 := (fun {q123 : NSA.Obj.El q5} {q124 : NSA.Obj.El q5} (q125 : ∀ x ∈ q121, q123 ≤ x → q124 ≤ x) => have q128 := (fun (q126 : NSA.Obj.El A) =>
                                                                       have q127 := (implies_congr (propext (@mem_high A q120 q123 q126)) (propext (@mem_high A q120 q124 q126)) :); (Eq.mpr (id q127) (q125 _ (q122 q126)) :) :);
                                                                       (@mono G kx C V _ s _ _ q128 :) :); have q135 := (fun {q130 : NSA.Obj.El q5} (q131 : ∀ x ∈ q121, q130 ≤ x) => have q134 := (fun (q132 : NSA.Obj.El A) => Iff.mpr
                                                                       (@mem_high A q120 q130 q132) (q131 _ (q122 q132)) :); (@all G kx C V _ s _ q134 :) :); have q142 := (fun {q136 : NSA.Obj.El q5} (q137 : ∀ x ∈ q121, x < q136) =>
                                                                       have q141 := (fun (q138 : NSA.Obj.El A) (q139 : q138 ∈ high q120 q136) => LT.lt.not_ge (q137 _ (q122 q138)) (Iff.mp (@mem_high A q120 q136 q138) q139) :);
                                                                       (@none G kx C V _ s _ q141 :) :); (Grained.mk @q129 @q135 @q142 :)
                                                                     have q178 := fun (q144 : NSA.Obj.El q6) (q145 : Probe) => have q176 := (fun (q146 : Probe) (q147 : NSA.Obj.El (Arr q146.obj q145.obj))
                                                                       (q148 : NSA.Obj.El q146.obj → NSA.Obj.El q5) (q149 : Plot q148) => have q171 := (fun (q150 : NSA.Obj.El q146.obj) => have q170 := (fun (q151 : ShelfModel.Stage) =>
                                                                       have q168 := (fun (q152 : ShelfModel.Sample → ℝ) (q153 : NSA.Rep q151 (q148 q150) q152) => have q166 := (fun (q154 : ShelfModel.Sample → Type)
                                                                       (q155 : NSA.Rep q151 A q154) => have q156 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q154
                                                                       (@Transfer.Prog.models_empty q151) q155 :); have q157 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => ℝ) q156
                                                                       (@Transfer.tr_std q151 Type ℝ) :); have q164 := (fun (q158 : Reidx q151) (q159 : (i : ShelfModel.Sample) → q154 (q158.run i) → ℝ)
                                                                       (q160 : NSA.Rep q158.stage q144 q159) => have q161 := (Transfer.Prog.models_push _ q35 q6 _ q144 _ q159 (@Transfer.Prog.models_push _ _ _ q5 q39 _ _ _
                                                                       (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ A _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q151 _ _ A q154 q155 q158))
                                                                       (@Rep.reidx q151 q5 _ _ q152 q153 q158)) q160 :); have q162 := (Transfer.Prog.rep_readType _ q30 _ _ (@Transfer.Prog.models_push _ _ _ _ q39 _ _ _
                                                                       (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ A _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q151 _ _ A q154 q155 q158)) (@Transfer.tr_std _ Type Prop)) :);
                                                                       have q163 := (@Transfer.Prog.fits q158.stage (Sigma q35) (fun ρ => ρ.1.1.2 → Prop) q38 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℝ) q35 q6 (Transfer.Prog.push
                                                                       ((_ : PUnit.{1}) × Type) (fun ρ => ℝ) q5 q39 (q148 q150)) q144) (IPred A) (fun i => ⟨⟨⟨PUnit.unit, (fun i => q154 (q158.run i)) i⟩, (fun i => q152
                                                                       (q158.run i)) i⟩, q159 i⟩) q161 q162 :); (Transfer.doneBase q158.stage _ q163 :) :); (Transfer.discharge _ _ q6 _ _
                                                                       (Transfer.Prog.rep_readType _ q30 _ _ q157) q164 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q151 (Type 1) Type) q166 :) :);
                                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q151 Type ℝ) q168 :) :); (Transfer.doneClose _ _ q170 :) :); have q172 := (Transfer.Prog.plot_push _ (fun ρ => ℝ)
                                                                       (@legal_auto _ _ _ q48 q39 q146) q149 :); have q173 := (@legal_auto _ _ _ (NSA.instAllLegalEl q6) q144 q146 :); have q174 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q171
                                                                       (Transfer.Prog.plot_push _ q35 q172 q173) :); (@Plot.app _ _ _ _ _ _ _ _ (@legal_atSet G kx C A V s q146) (fun i => high q144 (q148 i)) q174 :) :);
                                                                       (@plot_fun q145 (fun i => NSA.Obj.El q5) (fun i x => Obj.Sub V) q8 C.zoneSpace (fun i => instLawElInternalSpaceDyn q5) (fun i x => Sub.instLawZoneSpace) (fun i t =>
                                                                          s.atSet (high q144 t)) q176 :)
                                                                     exact fun (q1 : Probe) => have q182 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El q6) (q7 : Plot q4) => have q180 := (fun
                                                                       (q9 : Probe) (q10 : NSA.Obj.El (Arr q9.obj q2.obj)) (q11 : NSA.Obj.El q9.obj → Grain G) (q12 : Plot q11) => have q119 := (fun (q13 : Probe) (q14 : NSA.Obj.El
                                                                       (Arr q13.obj q9.obj)) (q15 : ∀ (j : NSA.Obj.El q13.obj) (a : NSA.Obj.El A), ieval (q4 (ieval q10 (ieval q14 j))) a ∈ q11 (ieval q14 j)) (q16 : Plot q15) =>
                                                                       have q17 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q13 :); have q18 := (Plot.app (@legal_ieval_const q13.obj q9.obj q14 q13) (plot_id q13) :);
                                                                       have q19 := (Plot.app (Plot.app (@legal_make G kx C q13) q17) (Plot.app (Plot.asLegal q12 q13) q18) :); have q55 := (fun (q20 : Probe) (q21 : NSA.Obj.El
                                                                       (Arr q20.obj q13.obj)) (q22 : NSA.Obj.El q20.obj → NSA.Obj.El q5) (q23 : Plot q22) => have q47 := (fun (q24 : NSA.Obj.El q20.obj) => have q46 := (fun
                                                                       (q25 : ShelfModel.Stage) => have q44 := (fun (q26 : ShelfModel.Sample → ℝ) (q27 : NSA.Rep q25 (q22 q24) q26) => have q42 := (fun (q28 : ShelfModel.Sample → Type)
                                                                       (q29 : NSA.Rep q25 A q28) => have q31 := (Transfer.Prog.rep_readType _ q30 _ _ (@Transfer.Prog.models_push q25 _ _ _ _ q5 _ _ (@Transfer.Prog.models_push q25
                                                                       (PUnit.{1}) _ _ _ A _ q28 (@Transfer.Prog.models_empty q25) q29) (@Transfer.tr_std q25 Type ℝ)) :); have q41 := (fun (q32 : Reidx q25)
                                                                       (q33 : (i : ShelfModel.Sample) → q28 (q32.run i) → ℝ) (q34 : NSA.Rep q32.stage (q4 (ieval q10 (ieval q14 (ieval q21 q24)))) q33) =>
                                                                       have q36 := (Transfer.Prog.models_push _ q35 q6 _ (q4 (ieval q10 (ieval q14 (ieval q21 q24)))) _ q33 (@Transfer.Prog.models_push _ _ _ q5 _ _ _ _
                                                                       (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ A _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q25 _ _ A q28 q29 q32)) (@Rep.reidx q25 q5 _ _ q26 q27 q32)) q34 :);
                                                                       have q37 := (Transfer.Prog.rep_readType _ q30 _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ A _ _
                                                                       (@Transfer.Prog.models_empty _) (@Rep.reidx q25 _ _ A q28 q29 q32)) (@Transfer.tr_std _ Type Prop)) :); have q40 := (@Transfer.Prog.fits q32.stage (Sigma q35) (fun ρ =>
                                                                       ρ.1.1.2 → Prop) q38 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℝ) q35 q6 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℝ) q5 q39 (q22 q24)) (q4
                                                                       (ieval q10 (ieval q14 (ieval q21 q24))))) (IPred A) (fun i => ⟨⟨⟨PUnit.unit, (fun i => q28 (q32.run i)) i⟩, (fun i => q26 (q32.run i)) i⟩, q33 i⟩) q36 q37 :);
                                                                       (Transfer.doneBase q32.stage _ q40 :) :); (Transfer.discharge _ _ q6 _ _ q31 q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25
                                                                       (Type 1) Type) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 Type ℝ) q44 :) :); (Transfer.doneClose _ _ q46 :) :);
                                                                       have q49 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (@legal_auto _ _ _ q48 q39 q20) q23 :); have q50 := (Plot.app (@legal_ieval_const q20.obj q13.obj q21 q20)
                                                                       (plot_id q20) :); have q51 := (Plot.app (@legal_ieval_const q13.obj q9.obj q14 q20) q50 :); have q52 := (Plot.app (@legal_ieval_const q9.obj q2.obj q10 q20) q51 :);
                                                                       have q53 := (Transfer.Prog.plot_push _ q35 q49 (Plot.app (Plot.asLegal q7 q20) q52) :); (@Plot.app _ _ _ _ _ _ _ _ (@legal_atSet G kx C A V s q20) (fun i => high (q4
                                                                       (ieval q10 (ieval q14 (ieval q21 i)))) (q22 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q47 q53) :) :); have q56 := (@plot_fun q13 (fun i => NSA.Obj.El q5) (fun i x =>
                                                                       Obj.Sub V) q8 C.zoneSpace (fun i => instLawElInternalSpaceDyn q5) (fun i x => Sub.instLawZoneSpace) (fun i t => s.atSet (high (q4 (ieval q10 (ieval q14 i))) t)) q55 :);
                                                                       have q79 : (∀ (q57 : NSA.Obj.El q13.obj), Grained (fun t => s.atSet (high (q4 (ieval q10 (ieval q14 q57))) t)) (q11 (ieval q14 q57))) := (fun
                                                                       (q57 : NSA.Obj.El q13.obj) => let q62 := (q4 (ieval q10 (ieval q14 q57)) :); have q65 := (fun {q58 : NSA.Obj.El q5} {q59 : NSA.Obj.El q5} (q60 : ∀ x ∈ q11
                                                                       (ieval q14 q57), q58 ≤ x → q59 ≤ x) => have q64 := (fun (q61 : NSA.Obj.El A) => have q63 := (implies_congr (propext (@mem_high A q62 q58 q61)) (propext
                                                                       (@mem_high A q62 q59 q61)) :); (Eq.mpr (id q63) (q60 _ (q15 q57 q61)) :) :); (@mono G kx C V _ s _ _ q64 :) :); have q71 := (fun {q66 : NSA.Obj.El q5} (q67 : ∀ x ∈ q11
                                                                       (ieval q14 q57), q66 ≤ x) => have q70 := (fun (q68 : NSA.Obj.El A) => Iff.mpr (@mem_high A q62 q66 q68) (q67 _ (q15 q57 q68)) :); (@all G kx C V _ s _ q70 :) :);
                                                                       have q78 := (fun {q72 : NSA.Obj.El q5} (q73 : ∀ x ∈ q11 (ieval q14 q57), x < q72) => have q77 := (fun (q74 : NSA.Obj.El A) (q75 : q74 ∈ high q62 q72) => LT.lt.not_ge
                                                                       (q73 _ (q15 q57 q74)) (@Iff.mp _ _ (@mem_high A q62 q72 q74) q75) :); (@none G kx C V _ s _ q77 :) :); (Grained.mk @q65 @q71 @q78 :) :);
                                                                       have q80 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q19 q56) q79 (@plot_proof q13 _ q79) :);
                                                                       have q117 : (∀ (q81 : NSA.Obj.El q13.obj) (q82 : Probe), Plot fun (i : NSA.Obj.El q82.obj) (t : NSA.Obj.El q5) => s.atSet (high (q4 (ieval q10
                                                                         (ieval q14 q81))) t)) := (fun (q81 : NSA.Obj.El q13.obj) => let q98 := (q4 (ieval q10 (ieval q14 q81)) :); (fun (q82 : Probe) => have q114 := (fun (q83 : Probe)
                                                                       (q84 : NSA.Obj.El (Arr q83.obj q82.obj)) (q85 : NSA.Obj.El q83.obj → NSA.Obj.El q5) (q86 : Plot q85) => have q109 := (fun (q87 : NSA.Obj.El q83.obj) => have q108 := (fun
                                                                       (q88 : ShelfModel.Stage) => have q106 := (fun (q89 : ShelfModel.Sample → ℝ) (q90 : NSA.Rep q88 (q85 q87) q89) => have q104 := (fun (q91 : ShelfModel.Sample → Type)
                                                                       (q92 : NSA.Rep q88 A q91) => have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q91 (@Transfer.Prog.models_empty q88) q92 :);
                                                                       have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => ℝ) q93 (@Transfer.tr_std q88 Type ℝ) :); have q102 := (fun
                                                                       (q95 : Reidx q88) (q96 : (i : ShelfModel.Sample) → q91 (q95.run i) → ℝ) (q97 : NSA.Rep q95.stage q98 q96) => have q99 := (Transfer.Prog.models_push _ q35 q6 _ q98 _ q96
                                                                       (@Transfer.Prog.models_push _ _ _ q5 q39 _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ A _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q88 _ _ A q91 q92 q95))
                                                                       (@Rep.reidx q88 q5 _ _ q89 q90 q95)) q97 :); have q100 := (Transfer.Prog.rep_readType _ q30 _ _ (@Transfer.Prog.models_push _ _ _ _ q39 _ _ _
                                                                       (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ A _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q88 _ _ A q91 q92 q95)) (@Transfer.tr_std _ Type Prop)) :);
                                                                       have q101 := (@Transfer.Prog.fits q95.stage (Sigma q35) (fun ρ => ρ.1.1.2 → Prop) q38 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℝ) q35 q6 (Transfer.Prog.push
                                                                       ((_ : PUnit.{1}) × Type) (fun ρ => ℝ) q5 q39 (q85 q87)) q98) (IPred A) (fun i => ⟨⟨⟨PUnit.unit, (fun i => q91 (q95.run i)) i⟩, (fun i => q89
                                                                       (q95.run i)) i⟩, q96 i⟩) q99 q100 :); (Transfer.doneBase q95.stage _ q101 :) :); (Transfer.discharge _ _ q6 _ _ (Transfer.Prog.rep_readType _ q30 _ _ q94) q102 :) :);
                                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q88 (Type 1) Type) q104 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q88 Type ℝ) q106 :) :);
                                                                       (Transfer.doneClose _ _ q108 :) :); have q110 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (@legal_auto _ _ _ q48 q39 q83) q86 :); have q111 := (@legal_auto _ _ _
                                                                       (NSA.instAllLegalEl q6) q98 q83 :); have q112 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q109 (Transfer.Prog.plot_push _ q35 q110 q111) :); (@Plot.app _ _ _ _ _ _ _ _
                                                                       (@legal_atSet G kx C A V s q83) (fun i => high q98 (q85 i)) q112 :) :); (@plot_fun q82 (fun i => NSA.Obj.El q5) (fun i x => Obj.Sub V) q8 C.zoneSpace (fun i =>
                                                                       instLawElInternalSpaceDyn q5) (fun i x => Sub.instLawZoneSpace) (fun i t => s.atSet (high q98 t)) q114 :) :) :); (@Plot.app _ _ _ _ _ _ _ _ q80 q117
                                                                       (@plot_proof q13 _ q117) :) :); (@plot_fun q9 (fun i => ∀ (a : NSA.Obj.El A), ieval (q4 (ieval q10 i)) a ∈ q11 i) (fun i x => Obj.Flag V) (trivialSpace Unit) (space C)
                                                                       (fun i => instLawTrivialSpaceUnit (∀ (a : NSA.Obj.El A), ieval (q4 (ieval q10 i)) a ∈ q11 i)) (fun i x => instLawSpace) (fun i h => make (q11 i) (fun t => s.atSet (high
                                                                       (q4 (ieval q10 i)) t)) (q143 (q4 (ieval q10 i)) (q11 i) h) (q178 (q4 (ieval q10 i)))) q119 :) :); (@plot_fun q2 (fun i => Grain G) (fun i x =>
                                                                       (∀ (a : NSA.Obj.El A), ieval (q4 i) a ∈ x) → Obj.Flag V) q8 (Space.hom (trivialSpace Unit) (space C)) (fun i => Grain.instLawInternalSpaceDyn) (fun i x =>
                                                                       instLawForallHom) (fun i g h => make g (fun t => s.atSet (high (q4 i) t)) (q143 (q4 i) g h) (q178 (q4 i))) q180 :) :);
                                                                       (@plot_fun q1 (fun i => NSA.Obj.El q6) (fun i x => (g : Grain G) → (∀ (a : NSA.Obj.El A), ieval x a ∈ g) → Obj.Flag V) q8 (Space.hom q8 (Space.hom (trivialSpace Unit)
                                                                          (space C))) (fun i => instLawElInternalSpaceDyn q6) (fun i x => instLawForallHom) (fun i f g h => make g (fun t => s.atSet (high f t)) (q143 f g h) (q178 f)) q182 :))

theorem paint_canvas (f g h) : s.Paint (fun a => f a) (s.canvas f g h) :=
  ⟨⟨g,h⟩,⟨f,rfl⟩,fun _ => ⟨_,rfl,fun _ => mem_high⟩⟩

theorem paint_const (b mb) : s.Paint (fun _ => b) (V.const b mb) := by
  refine ⟨⟨.single b mb,by simp⟩,?_, fun t => ?_⟩
  · refine ⟨iconst _ b, ?_⟩; funext; (suffices q0 : ∀ {A : Type} (b : ℝ) (x : A), (fun x => b) x = b from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         rename_i qi1
                                         have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → Type) (q3 : NSA.Rep q1 A q2) => have q21 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : NSA.Rep q1 b q4) =>
                                           have q20 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → q2 (q6.run i)) (q8 : NSA.Rep q6.stage qi1 q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                           (GermKit.U.standard Type) _ A _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                           (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q9 (@Transfer.tr_std q6.stage Type ℝ) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) (fixed ℝ) _ b _ (fun i => q4 (q6.run i)) q10
                                           (Rep.reidx q5 q6) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@iconst._proof_1 (fixed ℝ) A b) _ q11 :); have q13 := (@Transfer.Prog.models_push q6.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
                                           (fun ρ => ρ.1.2 → ρ.2) (Arr A (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                           (GermKit.U.standard Type) Transfer.Prog.empty A) (fixed ℝ)) (iconst A b) (fun i => ⟨⟨PUnit.unit, q2 (q6.run i)⟩, ℝ⟩) (fun i x => q4 (q6.run i)) q10 q12 :); have q14 := (Transfer.Prog.models_push _
                                           (fun ρ => ρ.1.1.2) A _ qi1 _ q7 q13 q8 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A (fixed ℝ) (iconst A b) qi1) _ q14 :); have q16 := (Transfer.tr_eq _ _ (ieval
                                           (iconst A b) qi1) _ _ _ q15 (Rep.reidx q5 q6) :); have q18 := (fun (q17 : ShelfModel.Sample) => @q0 (q2 (q6.run q17)) (q4 (q6.run q17)) (q7 q17) :); (Transfer.doneBase q6.stage _
                                           (Transfer.finish _ _ q16 q18) :) :); (Transfer.discharge _ _ _ _ _ q3 q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q21 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q23 :)
                                         exact Transfer.doneClose _ _ q25); rename_i qc0; clear A s paint_const b mb qc0; intro A b _); rfl
  · rw [cut_const]; split
    · exact ⟨_,s.full.symm,by simp [*]⟩
    · exact ⟨_,s.empty.symm,by simp [*]⟩

theorem paint_zero : s.Paint (fun _ => 0) 0 := s.paint_const _ _

open scoped Classical
theorem paint_flag (p : IPred A) :
    s.Paint (fun a => if a ∈ p then 1 else 0) (s.atSet p).flag := by
  refine ⟨⟨Grain.single 0 G.mod_zero ∪ Grain.single 1 G.mod_one,fun a => ?_⟩,?_,fun t => ?_⟩
  · split <;> simp
  · refine ⟨(Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → Prop)) (fun ρ => (delta% (delta% ρ.1).2) → ℝ) (fun ρ a => if (delta% ρ.2) a then 1 else 0) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
    (delta% ρ.2) → Prop) (IPred A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) p) (Arr A (fixed ℝ)) (by
                (set_option backward.isDefEq.respectTransparency false in
                 have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → Type) (q3 : NSA.Rep q1 A q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q2
                   (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q4 (@Transfer.tr_std q1 Type Prop) :);
                   have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q15 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → Prop) (q9 : NSA.Rep q7.stage p q8) =>
                   have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _
                   (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q10 (@Transfer.tr_std q7.stage Type ℝ) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :);
                   have q13 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred A) _ p _ q8 q10 q9 :); have q14 := (@Transfer.Prog.fits q7.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → ℝ) (fun ρ a =>
                   if ρ.2 a then 1 else 0) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) p) (Arr A (fixed ℝ))
                   (fun i => ⟨⟨PUnit.unit, q2 (q7.run i)⟩, q8 i⟩) q13 q12 :); (Transfer.doneBase q7.stage _ q14 :) :); (Transfer.discharge _ _ (IPred A) _ _ q6 q15 :) :);
                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q16 :)
                 exact Transfer.doneClose _ _ q18))),?_⟩
    funext; split_ifs with h <;> (first
                                  | (suffices q0 : ∀ {x10 : Type}, ∀ (x11 : x10 → Prop), ∀ (x12 : x10), (x11 x12) → @Eq ℝ ((fun a => if x11 a then 1 else 0) x12) 1 from (by
                                        set_option backward.isDefEq.respectTransparency false in
                                        rename_i qi1
                                        let q22 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) p
                                        let q23 := Arr A (fixed ℝ)
                                        have q41 := fun (q24 : ShelfModel.Stage) => have q39 := (fun (q25 : ShelfModel.Sample → Type) (q26 : NSA.Rep q24 A q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                          (GermKit.U.standard Type) _ A _ q25 (@Transfer.Prog.models_empty q24) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q27
                                          (@Transfer.tr_std q24 Type Prop) :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q28 :); have q38 := (fun (q30 : Reidx q24) (q31 : (i : ShelfModel.Sample) → q25
                                          (q30.run i) → Prop) (q32 : NSA.Rep q30.stage p q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q25 (q30.run i))
                                          (@Transfer.Prog.models_empty q30.stage) (Rep.reidx q26 q30) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q33
                                          (@Transfer.tr_std q30.stage Type ℝ) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop)
                                          (IPred A) _ p _ q31 q33 q32 :); have q37 := (@Transfer.Prog.fits q30.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → ℝ) (fun ρ a => if ρ.2 a then 1 else 0) q22 q23 (fun i =>
                                          ⟨⟨PUnit.unit, q25 (q30.run i)⟩, q31 i⟩) q36 q35 :); (Transfer.doneBase q30.stage _ q37 :) :); (Transfer.discharge _ _ (IPred A) _ _ q29 q38 :) :);
                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 (Type 1) Type) q39 :)
                                        have q42 := Transfer.doneClose _ _ q41
                                        let q43 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → ℝ) (fun ρ a => if ρ.2 a then 1 else 0) q22 q23 q42
                                        have q60 := fun (q1 : ShelfModel.Stage) => have q58 := (fun (q2 : ShelfModel.Sample → Type) (q3 : NSA.Rep q1 A q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                          (GermKit.U.standard Type) _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q4
                                          (@Transfer.tr_std q1 Type Prop) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q57 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → Prop)
                                          (q9 : NSA.Rep q7.stage p q8) => have q55 := (fun (q10 : Reidx q7.stage) (q11 : (i : ShelfModel.Sample) → q2 (q7.run (q10.run i))) (q12 : NSA.Rep q10.stage qi1 q11) =>
                                          have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q7.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
                                          (Rep.reidx q3 q7) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q13 (@Transfer.tr_std q10.stage Type Prop) :);
                                          have q15 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr A (fixed Prop)) _ p _ (fun i => q8 (q10.run i)) q14 (Rep.reidx q9 q10) :); have q16 := (Transfer.Prog.models_push _ (fun ρ =>
                                          ρ.1.1.2) A _ qi1 _ q11 q15 q12 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A (fixed Prop) p qi1) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Prop)
                                          (fixed Prop) _ (ieval p qi1) _ (fun i => q8 (q10.run i) (q11 i)) (@Transfer.Prog.models_empty q10.stage) q17 :); have q19 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q18 :); have q54 := (fun
                                          (q20 : Reidx q10.stage) (q21 : ∀ (i : ShelfModel.Sample), q8 (q10.run (q20.run i)) (q11 (q20.run i))) => have q44 := (Transfer.Prog.rep_read _ _ _ _ _ q42 _
                                          (@Transfer.Prog.models_push _ _ _ _ _ p _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ A _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ A _ (Rep.reidx (Rep.reidx q3 q7) q10) q20))
                                          (@Rep.reidx _ _ _ p _ (Rep.reidx q9 q10) q20)) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q7.run (q10.run (q20.run i))))
                                          (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q10) q20) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _
                                          (fun i => ℝ) q45 (@Transfer.tr_std q20.stage Type ℝ) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q23 _ q43 _ (fun i a => if q8 (q10.run
                                          (q20.run i)) a then 1 else 0) q46 q44 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ qi1 _ (fun i => q11 (q20.run i)) q47 (Rep.reidx q12 q20) :);
                                          have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A (fixed ℝ) q43 qi1) _ q48 :); have q50 := (Transfer.tr_eq _ _ (ieval q43 qi1) _ _ _ q49 (@Transfer.tr_std q20.stage ℝ 1) :);
                                          have q52 := (fun (q51 : ShelfModel.Sample) => q0 _ _ (q21 q51) :); (Transfer.doneBase q20.stage _ (Transfer.finish _ _ q50 q52) :) :); (Transfer.dischargeProof _ _ _ h _ q19 q54 :) :);
                                          (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q7) q55 :) :); (Transfer.discharge _ _ (IPred A) _ _ q6 q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q58 :)
                                        exact Transfer.doneClose _ _ q60); rename_i qc0; clear A s paint_flag p qc0 h; intro A p _ h)
                                  | (suffices q0 : ∀ {x10 : Type}, ∀ (x11 : x10 → Prop), ∀ (x12 : x10), (¬x11 x12) → @Eq ℝ ((fun a => if x11 a then 1 else 0) x12) 0 from (by
                                        set_option backward.isDefEq.respectTransparency false in
                                        rename_i qi1
                                        let q22 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) p
                                        let q23 := Arr A (fixed ℝ)
                                        have q41 := fun (q24 : ShelfModel.Stage) => have q39 := (fun (q25 : ShelfModel.Sample → Type) (q26 : NSA.Rep q24 A q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                          (GermKit.U.standard Type) _ A _ q25 (@Transfer.Prog.models_empty q24) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q27
                                          (@Transfer.tr_std q24 Type Prop) :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q28 :); have q38 := (fun (q30 : Reidx q24) (q31 : (i : ShelfModel.Sample) → q25
                                          (q30.run i) → Prop) (q32 : NSA.Rep q30.stage p q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q25 (q30.run i))
                                          (@Transfer.Prog.models_empty q30.stage) (Rep.reidx q26 q30) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q33
                                          (@Transfer.tr_std q30.stage Type ℝ) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop)
                                          (IPred A) _ p _ q31 q33 q32 :); have q37 := (@Transfer.Prog.fits q30.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → ℝ) (fun ρ a => if ρ.2 a then 1 else 0) q22 q23 (fun i =>
                                          ⟨⟨PUnit.unit, q25 (q30.run i)⟩, q31 i⟩) q36 q35 :); (Transfer.doneBase q30.stage _ q37 :) :); (Transfer.discharge _ _ (IPred A) _ _ q29 q38 :) :);
                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 (Type 1) Type) q39 :)
                                        have q42 := Transfer.doneClose _ _ q41
                                        let q43 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → ℝ) (fun ρ a => if ρ.2 a then 1 else 0) q22 q23 q42
                                        have q61 := fun (q1 : ShelfModel.Stage) => have q59 := (fun (q2 : ShelfModel.Sample → Type) (q3 : NSA.Rep q1 A q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                          (GermKit.U.standard Type) _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q4
                                          (@Transfer.tr_std q1 Type Prop) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q58 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → Prop)
                                          (q9 : NSA.Rep q7.stage p q8) => have q56 := (fun (q10 : Reidx q7.stage) (q11 : (i : ShelfModel.Sample) → q2 (q7.run (q10.run i))) (q12 : NSA.Rep q10.stage qi1 q11) =>
                                          have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q7.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
                                          (Rep.reidx q3 q7) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q13 (@Transfer.tr_std q10.stage Type Prop) :);
                                          have q15 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr A (fixed Prop)) _ p _ (fun i => q8 (q10.run i)) q14 (Rep.reidx q9 q10) :); have q16 := (Transfer.Prog.models_push _ (fun ρ =>
                                          ρ.1.1.2) A _ qi1 _ q11 q15 q12 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A (fixed Prop) p qi1) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Prop)
                                          (fixed Prop) _ (ieval p qi1) _ (fun i => q8 (q10.run i) (q11 i)) (@Transfer.Prog.models_empty q10.stage) q17 :); have q19 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q18 :); have q54 := (fun
                                          (q20 : Reidx q10.stage) (q21 : ∀ (i : ShelfModel.Sample), ¬q8 (q10.run (q20.run i)) (q11 (q20.run i))) => have q44 := (Transfer.Prog.rep_read _ _ _ _ _ q42 _
                                          (@Transfer.Prog.models_push _ _ _ _ _ p _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ A _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ A _ (Rep.reidx (Rep.reidx q3 q7) q10) q20))
                                          (@Rep.reidx _ _ _ p _ (Rep.reidx q9 q10) q20)) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q7.run (q10.run (q20.run i))))
                                          (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q10) q20) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _
                                          (fun i => ℝ) q45 (@Transfer.tr_std q20.stage Type ℝ) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q23 _ q43 _ (fun i a => if q8 (q10.run
                                          (q20.run i)) a then 1 else 0) q46 q44 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ qi1 _ (fun i => q11 (q20.run i)) q47 (Rep.reidx q12 q20) :);
                                          have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A (fixed ℝ) q43 qi1) _ q48 :); have q50 := (Transfer.tr_eq _ _ (ieval q43 qi1) _ _ _ q49 (@Transfer.tr_std q20.stage ℝ 0) :);
                                          have q52 := (fun (q51 : ShelfModel.Sample) => q0 _ _ (q21 q51) :); (Transfer.doneBase q20.stage _ (Transfer.finish _ _ q50 q52) :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_not
                                          (qi1 ∈ p) _ q19) q54 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q7) q56 :) :); (Transfer.discharge _ _ (IPred A) _ _ q6 q58 :) :);
                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q59 :)
                                        exact Transfer.doneClose _ _ q61); rename_i qc0; clear A s paint_flag p qc0 h; intro A p _ h)) <;> simp [h]
  · rw [Sub.cut_flag]; split_ifs
    · refine ⟨_,s.empty.symm,fun a => ?_⟩; split <;> simp <;> grind
    · refine ⟨_,s.full.symm,fun a => ?_⟩; split <;> simp <;> grind
    · refine ⟨_,rfl,fun a => ?_⟩; split <;> grind

namespace Paint
variable {s} {X Y : V.Flag} {x y : A → ℝˢ}
variable (h : s.Paint x X)

theorem congr (h : s.Paint x X) (e : ∀ a, x a = y a) : s.Paint y X :=
  (funext e) ▸ h

include h

theorem mono (k : s.Paint y Y) (e : ∀ a, x a ≤ y a) : X ≤ Y := by
  intro t
  obtain ⟨p,ep,hp⟩ := h.cut t
  obtain ⟨q,eq,hq⟩ := k.cut t
  rw [ep,eq]
  exact s.mono fun a ha => (hq a).mpr (((hp a).mp ha).trans (e a))

theorem eq (k : s.Paint y Y) (e : ∀ a, x a = y a) : X = Y :=
  le_antisymm (h.mono k (fun a => (e a).le)) (k.mono h (fun a => (e a).ge))

theorem slice {t} {p} (e : ∀ a, a ∈ p ↔ t ≤ x a) : X.cut t = s.atSet p := by
  obtain ⟨q,hx,hq⟩ := h.cut t
  rwa [ipred_ext (fun a => (e a).trans (hq a).symm)]

theorem box {b} (e : ∀ a, |x a| ≤ b) (m : G.Mod b) : X.box b :=
  (within_iff _ _ _ m.neg m).mpr ⟨(s.paint_const _ _).mono h (fun a => (abs_le.mp (e a)).1),
    h.mono (s.paint_const _ _) (fun a => (abs_le.mp (e a)).2)⟩

omit h in
theorem high_cut {f : A ⟶ᵢ fixed ℝ} (k : s.Paint (fun a => f a) X) (t) :
    X.cut t = s.atSet (high f t) := k.slice fun _ => mem_high

theorem add (k : s.Paint y Y) : s.Paint (fun a => x a + y a) (X+Y) := by
  obtain ⟨f,rfl⟩ := h.coeff
  obtain ⟨g,rfl⟩ := k.coeff
  obtain ⟨r,hr⟩ := h.grain
  obtain ⟨u,hu⟩ := k.grain
  let sum : A ⟶ᵢ fixed ℝ := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ℝ)) × ((delta% (delta% ρ.1).2) → ℝ)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → ℝ) (fun ρ a =>
    (delta% (delta% ρ.1).2) a + (delta% ρ.2) a) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ℝ)) (fun ρ => (delta% (delta% ρ.1).2) → ℝ) (Arr A (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
    (delta% ρ.2) → ℝ) (Arr A (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) f) g) (Arr A (fixed ℝ)) (by
                                (set_option backward.isDefEq.respectTransparency false in
                                 let q10 := Arr A (fixed ℝ)
                                 have q27 := fun (q1 : ShelfModel.Stage) => have q25 := (fun (q2 : ShelfModel.Sample → Type) (q3 : NSA.Rep q1 A q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                   (GermKit.U.standard Type) _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q4
                                   (@Transfer.tr_std q1 Type ℝ) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q24 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → ℝ)
                                   (q9 : NSA.Rep q7.stage f q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage)
                                   (Rep.reidx q3 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q11 (@Transfer.tr_std q7.stage Type ℝ) :);
                                   have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q23 := (fun (q14 : Reidx q7.stage) (q15 : (i : ShelfModel.Sample) → q2 (q7.run (q14.run i)) → ℝ)
                                   (q16 : NSA.Rep q14.stage g q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q7.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage)
                                   (Rep.reidx (Rep.reidx q3 q7) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℝ) q10 _ f _ (fun i => q8 (q14.run i)) q17 (Rep.reidx q9 q14) :); have q19 := (Transfer.Prog.models_push _
                                   (fun ρ => ρ.1.2 → ℝ) q10 _ g _ q15 q18 q16 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q17 (@Transfer.tr_std q14.stage Type ℝ) :);
                                   have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q22 := (@Transfer.Prog.fits q14.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) × (ρ.1.2 → ℝ)) (fun ρ => ρ.1.1.2 → ℝ)
                                   (fun ρ a => ρ.1.2 a + ρ.2 a) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) (fun ρ => ρ.1.2 → ℝ) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) q10
                                   (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) f) g) q10 (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run (q14.run i))⟩, q8 (q14.run i)⟩, q15 i⟩) q19 q21 :);
                                   (Transfer.doneBase q14.stage _ q22 :) :); (Transfer.discharge _ _ q10 _ _ q13 q23 :) :); (Transfer.discharge _ _ q10 _ _ q6 q24 :) :);
                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q25 :)
                                 exact Transfer.doneClose _ _ q27))
  have e (a) : sum a = f a + g a := by (suffices q0 : ∀ {A : Type} (f g : A → ℝ) (a : A), (fun a => f a + g a) a = f a + g a from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           let q4 := GermKit.U.standard Type
                                           let q6 := fixed ℝ
                                           let q12 := Arr A q6
                                           have q47 := fun (q22 : ShelfModel.Stage) => have q45 := (fun (q23 : ShelfModel.Sample → Type) (q24 : NSA.Rep q22 A q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q23
                                             (@Transfer.Prog.models_empty q22) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => ℝ) q25 (@Transfer.tr_std q22 Type ℝ) :);
                                             have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q44 := (fun (q28 : Reidx q22) (q29 : (i : ShelfModel.Sample) → q23 (q28.run i) → ℝ)
                                             (q30 : NSA.Rep q28.stage f q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q23 (q28.run i)) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx q24 q28) :);
                                             have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => ℝ) q31 (@Transfer.tr_std q28.stage Type ℝ) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                             ρ.1.2 → ρ.2) _ _ q32 :); have q43 := (fun (q34 : Reidx q28.stage) (q35 : (i : ShelfModel.Sample) → q23 (q28.run (q34.run i)) → ℝ) (q36 : NSA.Rep q34.stage g q35) =>
                                             have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q23 (q28.run (q34.run i))) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx (Rep.reidx q24 q28) q34) :);
                                             have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℝ) q12 _ f _ (fun i => q29 (q34.run i)) q37 (Rep.reidx q30 q34) :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
                                             ρ.1.2 → ℝ) q12 _ g _ q35 q38 q36 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => ℝ) q37 (@Transfer.tr_std q34.stage Type ℝ) :);
                                             have q41 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q40 :); have q42 := (@Transfer.Prog.fits q34.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) × (ρ.1.2 → ℝ)) (fun ρ =>
                                             ρ.1.1.2 → ℝ) (fun ρ a => ρ.1.2 a + ρ.2 a) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) (fun ρ => ρ.1.2 → ℝ) q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
                                             ρ.2 → ℝ) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) f) g) q12 (fun i => ⟨⟨⟨PUnit.unit, q23 (q28.run (q34.run i))⟩, q29 (q34.run i)⟩, q35 i⟩) q39 q41 :);
                                             (Transfer.doneBase q34.stage _ q42 :) :); (Transfer.discharge _ _ q12 _ _ q33 q43 :) :); (Transfer.discharge _ _ q12 _ _ q27 q44 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 (Type 1) Type) q45 :)
                                           have q56 := @instAddHy._proof_1 ℝ Real.instAdd (ieval f a) (ieval g a)
                                           have q76 := fun (q1 : ShelfModel.Stage) => have q74 := (fun (q2 : ShelfModel.Sample → Type) (q3 : NSA.Rep q1 A q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q2
                                             (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => ℝ) q5 (@Transfer.tr_std q1 Type ℝ) :); have q8 := (Transfer.Prog.rep_readType _
                                             (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q73 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → ℝ) (q11 : NSA.Rep q9.stage f q10) => have q13 := (Transfer.Prog.models_push _
                                             (fun ρ => Type) q4 _ A _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => ℝ) q13
                                             (@Transfer.tr_std q9.stage Type ℝ) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q72 := (fun (q16 : Reidx q9.stage) (q17 : (i : ShelfModel.Sample) → q2
                                             (q9.run (q16.run i)) → ℝ) (q18 : NSA.Rep q16.stage g q17) => have q70 := (fun (q19 : Reidx q16.stage) (q20 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run (q19.run i))))
                                             (q21 : NSA.Rep q19.stage a q20) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q9.run (q16.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage)
                                             (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q16) q19) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℝ) q12 _ f _ (fun i => q10 (q16.run (q19.run i))) q48 (Rep.reidx
                                             (Rep.reidx q11 q16) q19) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q12 _ g _ (fun i => q17 (q19.run i)) q49 (Rep.reidx q18 q19) :);
                                             have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q47) _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => ℝ) q48
                                             (@Transfer.tr_std q19.stage Type ℝ) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q12 _ sum _ (fun i a => q10 (q16.run (q19.run i)) a + q17 (q19.run i) a) q52 q51 :);
                                             have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ a _ q20 q53 q21 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A q6 sum a) _ q54 :);
                                             have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q12 _ f _ (fun i => q10 (q16.run (q19.run i))) q52 (Rep.reidx (Rep.reidx q11 q16) q19) :); have q58 := (Transfer.Prog.models_push _
                                             (fun ρ => ρ.1.1.2) A _ a _ q20 q57 q21 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A q6 f a) _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _
                                             (ieval f a) _ (fun i => q10 (q16.run (q19.run i)) (q20 i)) (@Transfer.Prog.models_empty q19.stage) q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q12 _ g _ (fun i => q17
                                             (q19.run i)) q52 (Rep.reidx q18 q19) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ a _ q20 q61 q21 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _
                                             (@ieval._proof_1 A q6 g a) _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (ieval g a) _ (fun i => q17 (q19.run i) (q20 i)) q60 q63 :); have q65 := (Transfer.tr_eq _ _
                                             (ieval sum a) _ _ _ q55 (Transfer.Prog.rep_read _ _ _ _ _ q56 _ q64) :); have q68 := (fun (q66 : ShelfModel.Sample) => @q0 (q2 (q9.run (q16.run (q19.run q66)))) (q10 (q16.run (q19.run q66))) (q17
                                             (q19.run q66)) (q20 q66) :); (Transfer.doneBase q19.stage _ (Transfer.finish _ _ q65 q68) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q9) q16) q70 :) :);
                                             (Transfer.discharge _ _ q12 _ _ q15 q72 :) :); (Transfer.discharge _ _ q12 _ _ q8 q73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q74 :)
                                           exact Transfer.doneClose _ _ q76); clear A s f h g k hr hu sum a; intro A f g a); rfl
  refine ⟨⟨r+u,fun a => Grain.add_mem (hr a) (hu a)⟩,⟨sum,funext e⟩,fun t => ?_⟩
  refine ⟨high sum t, le_antisymm ?_ ?_, by simp [e]⟩
  · rw [cut_add_le]
    intro a b l
    rw [h.high_cut,k.high_cut,←s.cap (fun _ => mem_cap)]
    apply s.mono
    simp only [mem_cap,mem_high,e]
    rintro _ ⟨l1,l2⟩
    exact l.trans (add_le_add l1 l2)
  · obtain ⟨p,hp⟩ := (show Legal (fun i => high f (r.weight i) ∩ₚ high g (t-r.weight i))
        by exact fun I => plot_fun fun J r_1 x a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ a => ρ.1.2 a ∧ ρ.2 a) (Transfer.Prog.plot_push
          ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty A) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℝ) × (ρ.1.2 → ℝ)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ a => ρ.1.2 ≤ ρ.2 a) (Transfer.Prog.plot_push
          ((_ : (_ : PUnit.{1}) × Type) × ℝ) (fun ρ => ρ.1.2 → ℝ) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) J)
          (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2)
          (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ))
          (HFinset.pred r.points)) J) a))) (legal_auto f J)))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℝ) × (ρ.1.2 → ℝ)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ a => ρ.1.2 ≤ ρ.2 a) (Transfer.Prog.plot_push
          ((_ : (_ : PUnit.{1}) × Type) × ℝ) (fun ρ => ρ.1.2 → ℝ) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) J)
          (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ)
          (fixed ℝ) Transfer.Prog.empty t) J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push
          ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) (HFinset.pred r.points)) J) a))))) (legal_auto g J))))).internal
    apply s.cover p
    · intro a ha
      obtain ⟨i,hi⟩ := Grain.exists_weight_eq (hr a)
      rw [mem_high,e] at ha
      exact ⟨i,by rw [←congrFun hp i,hi]; simp; linarith only [ha]⟩
    · intro i
      rw [←congrFun hp i,s.cap (fun _ => mem_cap),←h.high_cut,←k.high_cut]
      exact le_cut_add (by linarith only)

theorem shift (b mb) : s.Paint (fun a => x a + b) (X.shift b mb) :=
  plus_const X ▸ h.add (s.paint_const b mb)

theorem scale {b} (p : 0 ≤ b) (m : G.Mod b) :
    s.Paint (fun a => b * x a) (X.scale b m) := by
  rcases p.eq_or_lt with e|p
  · subst b
    simpa [scale_of_nonpos] using s.paint_zero
  obtain ⟨f,rfl⟩ := h.coeff
  obtain ⟨r,hr⟩ := h.grain
  refine ⟨⟨r.map (l := by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto
    (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty b) J) a)) (fun z => b*z) (fun _ h => m.mul (r.mod h)),
    fun a => Grain.mem_map.mpr ⟨_,hr a,rfl⟩⟩,⟨(Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℝ) × ((delta% (delta% ρ.1).2) → ℝ)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → ℝ) (fun ρ a => (delta% (delta% ρ.1).2) * (delta% ρ.2) a) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℝ) (fun ρ => (delta% (delta% ρ.1).2) → ℝ) (Arr A (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) b) f) (Arr A (fixed ℝ)) (by
                                                  (set_option backward.isDefEq.respectTransparency false in
                                                   have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : NSA.Rep q1 b q2) => have q20 := (fun (q4 : ShelfModel.Sample → Type) (q5 : NSA.Rep q1 A q4) =>
                                                     have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                     (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q6 (@Transfer.tr_std q1 Type ℝ) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q18 := (fun
                                                     (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q4 (q9.run i) → ℝ) (q11 : NSA.Rep q9.stage f q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                     (GermKit.U.standard Type) _ A _ (fun i => q4 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ b _
                                                     (fun i => q2 (q9.run i)) q12 (Rep.reidx q3 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr A (fixed ℝ)) _ f _ q10 q13 q11 :);
                                                     have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q12 (@Transfer.tr_std q9.stage Type ℝ) :);
                                                     have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q17 := (@Transfer.Prog.fits q9.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℝ) × (ρ.1.2 → ℝ)) (fun ρ =>
                                                     ρ.1.1.2 → ℝ) (fun ρ a => ρ.1.2 * ρ.2 a) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℝ) (fun ρ => ρ.1.2 → ℝ) (Arr A (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                                                     (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) b) f) (Arr A (fixed ℝ)) (fun i => ⟨⟨⟨PUnit.unit, q4 (q9.run i)⟩, q2
                                                     (q9.run i)⟩, q10 i⟩) q14 q16 :); (Transfer.doneBase q9.stage _ q17 :) :); (Transfer.discharge _ _ (Arr A (fixed ℝ)) _ _ q8 q18 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                     (@Transfer.tr_std q1 (Type 1) Type) q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q22 :)
                                                   exact Transfer.doneClose _ _ q24))),?_⟩,fun t => ?_⟩
  · funext; (suffices q0 : ∀ {A : Type} {b : ℝ} (f : A → ℝ) (x : A), (fun a => b * f a) x = b * f x from (by
                set_option backward.isDefEq.respectTransparency false in
                rename_i qi1
                let q4 := GermKit.U.standard Type
                let q7 := fixed ℝ
                let q14 := Arr A q7
                let q18 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℝ) (fun ρ => ρ.1.2 → ℝ) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℝ) q7 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                  Type) q4 Transfer.Prog.empty A) b) f
                have q41 := fun (q19 : ShelfModel.Stage) => have q39 := (fun (q20 : ShelfModel.Sample → ℝ) (q21 : NSA.Rep q19 b q20) => have q37 := (fun (q22 : ShelfModel.Sample → Type) (q23 : NSA.Rep q19 A q22) =>
                  have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q22 (@Transfer.Prog.models_empty q19) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => ℝ) q24
                  (@Transfer.tr_std q19 Type ℝ) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :); have q36 := (fun (q27 : Reidx q19) (q28 : (i : ShelfModel.Sample) → q22 (q27.run i) → ℝ)
                  (q29 : NSA.Rep q27.stage f q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q22 (q27.run i)) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q23 q27) :);
                  have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ b _ (fun i => q20 (q27.run i)) q30 (Rep.reidx q21 q27) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q14 _ f _ q28 q31 q29 :);
                  have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => ℝ) q30 (@Transfer.tr_std q27.stage Type ℝ) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q33 :);
                  have q35 := (@Transfer.Prog.fits q27.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℝ) × (ρ.1.2 → ℝ)) (fun ρ => ρ.1.1.2 → ℝ) (fun ρ a => ρ.1.2 * ρ.2 a) q18 q14 (fun i => ⟨⟨⟨PUnit.unit, q22 (q27.run i)⟩, q20
                  (q27.run i)⟩, q28 i⟩) q32 q34 :); (Transfer.doneBase q27.stage _ q35 :) :); (Transfer.discharge _ _ q14 _ _ q26 q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 (Type 1) Type) q37 :) :);
                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 Type ℝ) q39 :)
                have q42 := Transfer.doneClose _ _ q41
                let q43 := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℝ) × (ρ.1.2 → ℝ)) (fun ρ => ρ.1.1.2 → ℝ) (fun ρ a => ρ.1.2 * ρ.2 a) q18 q14 q42
                have q51 := @instMulHy._proof_1 ℝ Real.instMul b (ieval f qi1)
                have q69 := fun (q1 : ShelfModel.Stage) => have q67 := (fun (q2 : ShelfModel.Sample → Type) (q3 : NSA.Rep q1 A q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q2
                  (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => ℝ) q8 (@Transfer.tr_std q1 Type ℝ) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
                  ρ.1.2 → ρ.2) _ _ q9 :); have q65 := (fun (q5 : ShelfModel.Sample → ℝ) (q6 : NSA.Rep q1 b q5) => have q64 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → q2 (q11.run i) → ℝ) (q13 : NSA.Rep q11.stage f q12) =>
                  have q62 := (fun (q15 : Reidx q11.stage) (q16 : (i : ShelfModel.Sample) → q2 (q11.run (q15.run i))) (q17 : NSA.Rep q15.stage qi1 q16) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2
                  (q11.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q11) q15) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ b _ (fun i => q5 (q11.run (q15.run i))) q44 (Rep.reidx
                  (Rep.reidx q6 q11) q15) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q14 _ f _ (fun i => q12 (q15.run i)) q45 (Rep.reidx q13 q15) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _
                  (fun i => ℝ) q44 (@Transfer.tr_std q15.stage Type ℝ) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q14 _ q43 _ (fun i a => q5 (q11.run (q15.run i)) * q12 (q15.run i) a) q47
                  (Transfer.Prog.rep_read _ _ _ _ _ q42 _ q46) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ qi1 _ q16 q48 q17 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A q7 q43 qi1) _ q49 :);
                  have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ b _ (fun i => q5 (q11.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q6 q11) q15) :); have q53 := (Transfer.Prog.models_push _
                  (fun ρ => ρ.1.2 → ρ.2) q14 _ f _ (fun i => q12 (q15.run i)) q47 (Rep.reidx q13 q15) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ qi1 _ q16 q53 q17 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _
                  (@ieval._proof_1 A q7 f qi1) _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ (ieval f qi1) _ (fun i => q12 (q15.run i) (q16 i)) q52 q55 :); have q57 := (Transfer.tr_eq _ _ (ieval q43 qi1) _ _ _ q50
                  (Transfer.Prog.rep_read _ _ _ _ _ q51 _ q56) :); have q60 := (fun (q58 : ShelfModel.Sample) => @q0 (q2 (q11.run (q15.run q58))) (q5 (q11.run (q15.run q58))) (q12 (q15.run q58)) (q16 q58) :); (Transfer.doneBase q15.stage _
                  (Transfer.finish _ _ q57 q60) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q11) q62 :) :); (Transfer.discharge _ _ q14 _ _ q10 q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q65 :) :);
                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q67 :)
                exact Transfer.doneClose _ _ q69); rename_i qc1 qc0; clear A s b qc1 m p f h hr qc0; intro A b f _); rfl
  · rw [cut_scale p,h.high_cut]
    exact ⟨_,rfl,by simp [div_le_iff₀' p]⟩

theorem axis (k : s.Paint y Y) (e : ∀ a, x a + y a = 0) : Axis X Y :=
  (h.add k).eq s.paint_zero e

theorem improves (k : s.Paint y Y) (e : ∀ a, x a + y a = 0)
    {z Z} (l : s.Paint z Z) (F : V.Flag) :
    F.pair Z ≤ (ringBack X Y F).pair Z :=
  (h.axis k e).improves _ _ (((l.add k).add h).eq l (fun a => by linarith only [e a]))

end Paint
end Screen
end OAI.NumberTheory.EllipticRank.SAM
