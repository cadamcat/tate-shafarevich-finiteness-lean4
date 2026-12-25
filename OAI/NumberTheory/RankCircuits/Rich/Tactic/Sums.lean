-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Base
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Internal
public import OAI.NumberTheory.EllipticRank.Oracle.Sum

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v
open Growth Oracle HMeasure

variable {G : Scale} {I : Obj.{u}} {D : I → Obj.{v}} {f : ∀ i, D i → G.R}
variable {μ : ∀ i, HMeasure (D i)} [∀ i, G.ModMass (μ i)] [∀ i, SlimSupport (μ i)]

/-- Premise for a binder over an internal family. Reindex and
apply to a boxed family of inputs; assert `P` of the resulting family.
Sufficient for `P` in the universal context (`Extend`) but doesn't mention
it, which can help automation. -/
def UnderBox (D : I → Obj.{v}) (f : ∀ i, D i → G.R)
    (P : ∀ J : Obj.{max u v}, (J → G.R) → Prop) :=
  ∀ (J : Obj.{max u v}) (r : J → I), IsInternal r →
    ∀ k : ∀ j, D (r j), Boxed k → P J (fun j => f (r j) (k j))

theorem UnderBox.onExtend {P} (hf : UnderBox D f P)
    (h : IsInternal D) : P _ (fun p : Extend D => f (Extend.index p) (h.slot p)) :=
  hf _ _ h.index_internal _ h.boxed_slot

namespace RichRules

set_option maxHeartbeats 4000000 in
theorem reval_global (hD : IsInternal D) (hμ : Boxed μ)
    (hf : UnderBox D f (fun _ => Global)) :
    Global (fun i => reval (μ i) (f i)) := by
  obtain ⟨D,rfl⟩ := hD
  obtain ⟨c,u,rfl⟩ := hμ.sections
  let hD := isInternal_arr D
  obtain ⟨r,hr⟩ := hf.onExtend hD
  refine Global.of_approx (hr := by (set_option backward.isDefEq.respectTransparency false in
                          let q5 := GermKit.U.standard (Type v)
                          let q11 := Arr I q5
                          have q13 := fun (q12 : Obj.El I) => id (IsInternal.sec._proof_1 u q12)
                          let q18 := opack fun i => HMeasure (ieval D i)
                          let q65 := Arr I (fixed (Type v))
                          let q66 := opack fun i => HMeasure (ieval D i)
                          let q90 := Extend (ieval D)
                          let q92 := fixed ℝ
                          have q99 := fun (q98 : Obj.El I) => id (IsInternal.pair._proof_1 hD q98)
                          let q112 := opack fun i => ieval D i
                          have q270 := fun (q1 : ShelfModel.Stage) => have q268 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ q2
                            (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q5 _ (fun i => Type v) q4 (@Transfer.tr_std q1 (Type (v + 1))
                            (Type v)) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q267 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → Type v) (q10 : Rep q8.stage D q9) =>
                            have q45 := (fun (q14 : Obj.El I) (q15 : Reidx q8.stage) (q16 : (i : ShelfModel.Sample) → q2 (q8.run (q15.run i))) (q17 : Rep q15.stage q14 q16) => have q19 := (@Transfer.tr_std q15.stage (Type (v + 1))
                            (Type v) :); have q32 := (fun (q20 : Obj.El I) (q21 : Reidx q15.stage) (q22 : (i : ShelfModel.Sample) → q2 (q8.run (q15.run (q21.run i)))) (q23 : Rep q21.stage q20 q22) => have q24 := (Transfer.Prog.models_push _
                            (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q15.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q21) :);
                            have q25 := (@Transfer.tr_std q21.stage (Type (v + 1)) (Type v) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q5 _ (fun i => Type v) q24 q25 :);
                            have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ D _ (fun i => q9 (q15.run (q21.run i))) q26 (Rep.reidx (Rep.reidx q10 q15) q21) :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
                            ρ.1.1.2) I _ q20 _ q22 q27 q23 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 D q20) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type v) q5 _ (ieval D q20) _ (fun i => q9
                            (q15.run (q21.run i)) (q22 i)) (@Transfer.Prog.models_empty q21.stage) q29 :); (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q30 :) :); have q33 := (opack_rep _ _ (fun i => HMeasure (ieval D i)) _ _
                            (fun i i_1 => FMeasure (q9 (q15.run i) i_1)) (Rep.reidx (Rep.reidx q3 q8) q15) q19 q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run
                            (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q8) q15) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q5 _ (fun i =>
                            Type v) q34 q19 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ q18 _ (fun i i_1 => FMeasure (q9 (q15.run i) i_1)) q35 q33 :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
                            ρ.1.1.2) I _ q14 _ q16 q36 q17 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 q18 q14) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ D _ (fun i => q9
                            (q15.run i)) q35 (Rep.reidx q10 q15) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q14 _ q16 q39 q17 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 D q14) _ q40 :);
                            have q42 := (Transfer.Prog.models_push _ (fun ρ => Type v) q5 _ (ieval D q14) _ (fun i => q9 (q15.run i) (q16 i)) (@Transfer.Prog.models_empty q15.stage) q41 :); have q43 := (Transfer.Prog.rep_readType _
                            (fun ρ => FMeasure ρ.2) _ _ q42 :); (Transfer.tr_eq _ _ (ieval q18 q14) (HMeasure (ieval D q14)) _ _ q38 q43 :) :); have q46 := (Transfer.tr_all _ _ (fun i => ieval q18 i = HMeasure (ieval D i)) (fun i i_1 =>
                            FMeasure (q9 i i_1) = FMeasure (q9 i i_1)) (Rep.reidx q3 q8) q45 :); have q266 := (fun (q47 : Reidx q8.stage) (q48 : ∀ (i : ShelfModel.Sample) (i_1 : q2 (q8.run (q47.run i))), FMeasure (q9
                            (q47.run i) i_1) = FMeasure (q9 (q47.run i) i_1)) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q47.run i)))
                            (@Transfer.Prog.models_empty q47.stage) (Rep.reidx (Rep.reidx q3 q8) q47) :); have q50 := (@Transfer.tr_std q47.stage (Type (v + 1)) (Type v) :); have q63 := (fun (q51 : Obj.El I) (q52 : Reidx q47.stage)
                            (q53 : (i : ShelfModel.Sample) → q2 (q8.run (q47.run (q52.run i)))) (q54 : Rep q52.stage q51 q53) => have q55 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2
                            (q8.run (q47.run (q52.run i)))) (@Transfer.Prog.models_empty q52.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q47) q52) :); have q56 := (@Transfer.tr_std q52.stage (Type (v + 1)) (Type v) :);
                            have q57 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q5 _ (fun i => Type v) q55 q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ D _
                            (fun i => q9 (q47.run (q52.run i))) q57 (Rep.reidx (Rep.reidx q10 q47) q52) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q51 _ q53 q58 q54 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _
                            (@ieval._proof_1 I q5 D q51) _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type v) q5 _ (ieval D q51) _ (fun i => q9 (q47.run (q52.run i)) (q53 i)) (@Transfer.Prog.models_empty q52.stage) q60 :);
                            (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q61 :) :); have q64 := (opack_rep _ _ (fun i => HMeasure (ieval D i)) _ _ (fun i i_1 => FMeasure (q9 (q47.run i) i_1)) (Rep.reidx
                            (Rep.reidx q3 q8) q47) q50 q63 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q65 _ q66 _ (fun i i_1 => FMeasure (q9 (q47.run i) i_1)) q49 q64 :); have q68 := (Transfer.Prog.rep_readType _
                            (fun ρ => (x : ρ.1.2) → ρ.2 x) _ _ q67 :); have q264 := (fun (q69 : Reidx q47.stage) (q70 : (i : ShelfModel.Sample) → (x : q2 (q8.run (q47.run (q69.run i)))) → FMeasure (q9 (q47.run (q69.run i)) x))
                            (q71 : Rep q69.stage c q70) => have q72 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q47.run (q69.run i)))) (@Transfer.Prog.models_empty q69.stage)
                            (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q47) q69) :); have q73 := (@Transfer.tr_std q69.stage (Type (v + 1)) (Type v) :); have q86 := (fun (q74 : Obj.El I) (q75 : Reidx q69.stage)
                            (q76 : (i : ShelfModel.Sample) → q2 (q8.run (q47.run (q69.run (q75.run i))))) (q77 : Rep q75.stage q74 q76) => have q78 := (@Transfer.tr_std q75.stage (Type (v + 1)) (Type v) :); have q79 := (Rep.reidx (Rep.reidx
                            (Rep.reidx (Rep.reidx q3 q8) q47) q69) q75 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q47.run (q69.run (q75.run i)))))
                            (@Transfer.Prog.models_empty q75.stage) q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q5 _ (fun i => Type v) q80 q78 :); have q82 := (Rep.reidx
                            (Rep.reidx (Rep.reidx q10 q47) q69) q75 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ D _ (fun i => q9 (q47.run (q69.run (q75.run i)))) q81 q82 :);
                            have q84 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q74 _ q76 q83 q77 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 D q74) _ q84 :) :); have q87 := (opack_rep _ _ (ieval D) _ _
                            (fun i x => q9 (q47.run (q69.run i)) x) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q47) q69) q73 q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q65 _ (opack (ieval D)) _ (fun i x => q9
                            (q47.run (q69.run i)) x) q72 q87 :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q88 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type (max u v)) (GermKit.U.standard (Type
                            (max u v))) _ q90 _ (fun i => (x : q2 (q8.run (q47.run (q69.run i)))) × q9 (q47.run (q69.run i)) x) (@Transfer.Prog.models_empty q69.stage) q89 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type)
                            (GermKit.U.standard Type) _ q92 _ (fun i => ℝ) q91 (@Transfer.tr_std q69.stage Type ℝ) :); have q94 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q93 :); have q262 := (fun (q95 : Reidx q69.stage)
                            (q96 : (i : ShelfModel.Sample) → (x : q2 (q8.run (q47.run (q69.run (q95.run i))))) × q9 (q47.run (q69.run (q95.run i))) x → ℝ) (q97 : Rep q95.stage r q96) => have q100 := (Rep.reidx (Rep.reidx (Rep.reidx
                            (Rep.reidx q3 q8) q47) q69) q95 :); have q130 := (fun (q101 : Obj.El I) (q102 : Reidx q95.stage) (q103 : (i : ShelfModel.Sample) → q2 (q8.run (q47.run (q69.run (q95.run (q102.run i))))))
                            (q104 : Rep q102.stage q101 q103) => have q105 := (@Transfer.tr_std q102.stage (Type (v + 1)) (Type v) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i =>
                            q2 (q8.run (q47.run (q69.run (q95.run (q102.run i)))))) (@Transfer.Prog.models_empty q102.stage) (@Rep.reidx _ _ _ I _ q100 q102) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1))
                            (GermKit.U.standard (Type (v + 1))) _ q5 _ (fun i => Type v) q106 q105 :); have q108 := (Rep.reidx (@Rep.reidx _ q11 _ D _ (Rep.reidx (Rep.reidx q10 q47) q69) q95) q102 :);
                            have q109 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ D _ (fun i => q9 (q47.run (q69.run (q95.run (q102.run i))))) q107 q108 :); have q110 := (Transfer.Prog.models_push _ (fun ρ =>
                            ρ.1.1.2) I _ q101 _ q103 q109 q104 :); have q111 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 D q101) _ q110 :); have q123 := (fun (q113 : Obj.El I) (q114 : Reidx q102.stage)
                            (q115 : (i : ShelfModel.Sample) → q2 (q8.run (q47.run (q69.run (q95.run (q102.run (q114.run i))))))) (q116 : Rep q114.stage q113 q115) => have q117 := (@Transfer.tr_std q114.stage (Type (v + 1)) (Type v) :);
                            have q118 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q47.run (q69.run (q95.run (q102.run (q114.run i)))))))
                            (@Transfer.Prog.models_empty q114.stage) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q100 q102) q114) :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type
                            (v + 1))) _ q5 _ (fun i => Type v) q118 q117 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ D _ (fun i => q9 (q47.run (q69.run (q95.run (q102.run (q114.run i)))))) q119
                            (@Rep.reidx _ q11 _ D _ q108 q114) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q113 _ q115 q120 q116 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 D q113) _ q121 :) :);
                            have q124 := (opack_rep _ _ (fun i => ieval D i) _ _ (fun i i_1 => q9 (q47.run (q69.run (q95.run (q102.run i)))) i_1) (@Rep.reidx _ _ _ I _ q100 q102) q105 q123 :); have q125 := (Transfer.Prog.models_push _
                            (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ (fun i => Type v) q106 q105 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q65 _ q112 _ (fun i i_1 => q9
                            (q47.run (q69.run (q95.run (q102.run i)))) i_1) q125 q124 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q101 _ q103 q126 q104 :); have q128 := (Transfer.Prog.rep_read _ _ _ _ _
                            (@ieval._proof_1 I (fixed (Type v)) q112 q101) _ q127 :); (Transfer.tr_eq _ _ (ieval D q101) (ieval q112 q101) _ _ q111 q128 :) :); have q131 := (Transfer.tr_all _ _ (fun i => ieval D i = ieval q112 i)
                            (fun i i_1 => q9 (q47.run (q69.run (q95.run i))) i_1 = q9 (q47.run (q69.run (q95.run i))) i_1) q100 q130 :); have q261 := (fun (q132 : Reidx q95.stage) (q133 : ∀ (i : ShelfModel.Sample) (i_1 : q2 (q8.run (q47.run
                            (q69.run (q95.run (q132.run i)))))), q9 (q47.run (q69.run (q95.run (q132.run i)))) i_1 = q9 (q47.run (q69.run (q95.run (q132.run i)))) i_1) => have q134 := (Transfer.Prog.models_push _ (fun ρ => Type u)
                            (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q47.run (q69.run (q95.run (q132.run i)))))) (@Transfer.Prog.models_empty q132.stage) (@Rep.reidx _ _ _ I _ q100 q132) :);
                            have q135 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q92 _ (fun i => ℝ) q134 (@Transfer.tr_std q132.stage Type ℝ) :); have q136 := (Transfer.Prog.rep_readType _ (fun ρ =>
                            ρ.1.2 → ρ.2) _ _ q135 :); have q255 := (fun (q137 : Obj.El (Arr I q92)) (q138 : Reidx q132.stage) (q139 : (i : ShelfModel.Sample) → q2 (q8.run (q47.run (q69.run (q95.run (q132.run (q138.run i)))))) → ℝ)
                            (q140 : Rep q138.stage q137 q139) => have q253 := (fun (q141 : Obj.El I) (q142 : Reidx q138.stage) (q143 : (i : ShelfModel.Sample) → q2 (q8.run (q47.run (q69.run (q95.run (q132.run (q138.run (q142.run i))))))))
                            (q144 : Rep q142.stage q141 q143) => let q145 := (ieval D q141 :); let q146 := (IsInternal.sec u c q141 :); let q147 := (opackOn (HFinset.pred (supp q146)) fun k => ieval r (IsInternal.pair hD q141 k) :);
                            have q148 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q47.run (q69.run (q95.run (q132.run (q138.run (q142.run i))))))))
                            (@Transfer.Prog.models_empty q142.stage) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q100 q132) q138) q142) :); have q149 := (@Transfer.tr_std q142.stage (Type (v + 1)) (Type v) :);
                            have q150 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q5 _ (fun i => Type v) q148 q149 :); have q151 := (Rep.reidx (@Rep.reidx _ q11 _ D _ (@Rep.reidx _ q11 _ D _
                            (@Rep.reidx _ q11 _ D _ (Rep.reidx (Rep.reidx q10 q47) q69) q95) q132) q138) q142 :); have q152 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ D _ (fun i => q9 (q47.run (q69.run (q95.run (q132.run
                            (q138.run (q142.run i))))))) q150 q151 :); have q153 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q141 _ q143 q152 q144 :); have q154 := (Transfer.Prog.rep_read _ _ _ _ _
                            (@ieval._proof_1 I q5 D q141) _ q153 :); have q155 := (Transfer.Prog.models_push _ (fun ρ => Type v) q5 _ q145 _ (fun i => q9 (q47.run (q69.run (q95.run (q132.run (q138.run (q142.run i)))))) (q143 i))
                            (@Transfer.Prog.models_empty q142.stage) q154 :); have q156 := (itransport._proof_2 _ _ (IsInternal.sec._proof_1 u q141) (deval c q141) :); have q159 := (fun (q157 : ShelfModel.Sample) => q48 (q69.run (q95.run
                            (q132.run (q138.run (q142.run q157))))) (q143 q157) :); have q173 := (fun (q160 : Obj.El I) (q161 : Reidx q142.stage) (q162 : (i : ShelfModel.Sample) → q2 (q8.run (q47.run (q69.run (q95.run (q132.run (q138.run
                            (q142.run (q161.run i))))))))) (q163 : Rep q161.stage q160 q162) => have q164 := (Rep.reidx (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q100 q132) q138) q142) q161 :);
                            have q165 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q47.run (q69.run (q95.run (q132.run (q138.run (q142.run (q161.run i)))))))))
                            (@Transfer.Prog.models_empty q161.stage) q164 :); have q166 := (@Transfer.tr_std q161.stage (Type (v + 1)) (Type v) :); have q167 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type
                            (v + 1))) _ q5 _ (fun i => Type v) q165 q166 :); have q168 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ D _ (fun i => q9 (q47.run (q69.run (q95.run (q132.run (q138.run (q142.run
                            (q161.run i)))))))) q167 (@Rep.reidx _ q11 _ D _ q151 q161) :); have q169 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q160 _ q162 q168 q163 :); have q170 := (Transfer.Prog.rep_read _ _ _ _ _
                            (@ieval._proof_1 I q5 D q160) _ q169 :); have q171 := (Transfer.Prog.models_push _ (fun ρ => Type v) q5 _ (ieval D q160) _ (fun i => q9 (q47.run (q69.run (q95.run (q132.run (q138.run (q142.run (q161.run i)))))))
                            (q162 i)) (@Transfer.Prog.models_empty q161.stage) q170 :); (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q171 :) :); have q174 := (opack_rep _ _ (fun i => HMeasure (ieval D i)) _ _ (fun i i_1 =>
                            FMeasure (q9 (q47.run (q69.run (q95.run (q132.run (q138.run (q142.run i)))))) i_1)) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q100 q132) q138) q142) q149 q173 :);
                            have q175 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ q18 _ (fun i i_1 => FMeasure (q9 (q47.run (q69.run (q95.run (q132.run (q138.run (q142.run i)))))) i_1)) q150 q174 :);
                            have q176 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q141 _ q143 q175 q144 :); have q177 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 q18 q141) _ q176 :); let q178 := (ieval q18 q141 :);
                            have q179 := (Transfer.Prog.models_push _ (fun ρ => Type v) q5 _ q178 _ (fun i => FMeasure (q9 (q47.run (q69.run (q95.run (q132.run (q138.run (q142.run i)))))) (q143 i)))
                            (@Transfer.Prog.models_empty q142.stage) q177 :); let q180 := (HMeasure q145 :); have q181 := (Transfer.Prog.models_push _ (fun ρ => Type v) q5 _ q180 _ (fun i => FMeasure (q9 (q47.run (q69.run (q95.run (q132.run
                            (q138.run (q142.run i)))))) (q143 i))) q179 (@Transfer.Prog.rep_readType _ _ _ _ _ q155) :); have q182 := (@Transfer.Prog.models_assumeProof q142.stage ((_ : (_ : PUnit.{1}) × Type v) × Type v) (fun ρ =>
                            ρ.1.2 = ρ.2) (q178 = q180) (Transfer.Prog.push ((_ : PUnit.{1}) × Type v) (fun ρ => Type v) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) q5 Transfer.Prog.empty q178) q180) (IsInternal.sec._proof_1 u q141)
                            (fun i => ⟨⟨PUnit.unit, FMeasure (q9 (q47.run (q69.run (q95.run (q132.run (q138.run (q142.run i)))))) (q143 i))⟩, FMeasure (q9 (q47.run (q69.run (q95.run (q132.run (q138.run (q142.run i))))))
                            (q143 i))⟩) q159 q181 :); have q183 := (opack_rep _ _ (fun i => HMeasure (ieval D i)) _ _ (fun i i_1 => FMeasure (q9 (q47.run (q69.run (q95.run (q132.run (q138.run (q142.run i)))))) i_1)) (@Rep.reidx _ _ _ I _
                            (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q100 q132) q138) q142) q149 q173 :); have q184 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q65 _ q66 _ (fun i i_1 => FMeasure (q9 (q47.run (q69.run (q95.run
                            (q132.run (q138.run (q142.run i)))))) i_1)) q148 q183 :); have q185 := (Rep.reidx (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c q70 q71 q95) q132) q138) q142 :);
                            have q186 := (Transfer.Prog.models_push _ (fun ρ => (x : ρ.1.2) → ρ.2 x) (DArr q66) _ c _ (fun i => q70 (q95.run (q132.run (q138.run (q142.run i))))) q184 q185 :); have q187 := (Transfer.Prog.models_push _
                            (fun ρ => ρ.1.1.2) I _ q141 _ q143 q186 q144 :); have q188 := (Transfer.Prog.rep_read _ _ _ _ _ (@deval._proof_1 I q66 c q141) _ q187 :); have q189 := (IsInternal.sec._proof_1 u q141 :);
                            have q190 := (@Transfer.Prog.models_push q142.stage ({ ρ : (_ : (_ : PUnit.{1}) × Type v) × Type v // ρ.1.2 = ρ.2 }) (fun ρ => ρ.1.1.2) q178 (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Type v) × Type v)
                            (fun ρ => ρ.1.2 = ρ.2) (q178 = q180) (Transfer.Prog.push ((_ : PUnit.{1}) × Type v) (fun ρ => Type v) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) q5 Transfer.Prog.empty q178) q180) q189) (deval c q141)
                            (fun i => ⟨⟨⟨PUnit.unit, FMeasure (q9 (q47.run (q69.run (q95.run (q132.run (q138.run (q142.run i)))))) (q143 i))⟩, FMeasure (q9 (q47.run (q69.run (q95.run (q132.run (q138.run (q142.run i)))))) (q143 i))⟩, q48
                            (q69.run (q95.run (q132.run (q138.run (q142.run i))))) (q143 i)⟩) (fun i => q70 (q95.run (q132.run (q138.run (q142.run i)))) (q143 i)) q182 q188 :); have q191 := (@Transfer.Prog.models_push q142.stage
                            ((_ : PUnit.{1}) × Type v) (fun ρ => FMeasure ρ.2) q180 (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) q5 Transfer.Prog.empty q145) q146 (fun i => ⟨PUnit.unit, q9 (q47.run (q69.run (q95.run (q132.run (q138.run
                            (q142.run i)))))) (q143 i)⟩) (fun i => cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, FMeasure (q9 (q47.run (q69.run (q95.run (q132.run (q138.run (q142.run i)))))) (q143 i))⟩, FMeasure (q9 (q47.run (q69.run (q95.run
                            (q132.run (q138.run (q142.run i)))))) (q143 i))⟩, q48 (q69.run (q95.run (q132.run (q138.run (q142.run i))))) (q143 i)⟩, q70 (q95.run (q132.run (q138.run (q142.run i)))) (q143 i)⟩) (q70 (q95.run (q132.run
                            (q138.run (q142.run i)))) (q143 i))) q155 (Transfer.Prog.rep_read _ _ _ _ _ q156 _ q190) :); let q219 := (ieval q112 q141 :); have q220 := (IsInternal.pair._proof_1 hD q141 :); have q244 := (fun
                            (q192 : Obj.El q145) (q193 : Reidx q142.stage) (q194 : (i : ShelfModel.Sample) → q9 (q47.run (q69.run (q95.run (q132.run (q138.run (q142.run (q193.run i))))))) (q143 (q193.run i)))
                            (q195 : Rep q193.stage q192 q194) => have q196 := (@ieval._proof_1 q90 q92 r (IsInternal.pair hD q141 q192) :); have q197 := (Rep.reidx (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _
                            (@Rep.reidx _ _ _ I _ q100 q132) q138) q142) q193 :); have q198 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q47.run (q69.run (q95.run (q132.run
                            (q138.run (q142.run (q193.run i))))))))) (@Transfer.Prog.models_empty q193.stage) q197 :); have q199 := (@Transfer.tr_std q193.stage (Type (v + 1)) (Type v) :); have q211 := (fun (q200 : Obj.El I)
                            (q201 : Reidx q193.stage) (q202 : (i : ShelfModel.Sample) → q2 (q8.run (q47.run (q69.run (q95.run (q132.run (q138.run (q142.run (q193.run (q201.run i)))))))))) (q203 : Rep q201.stage q200 q202) =>
                            have q204 := (@Transfer.tr_std q201.stage (Type (v + 1)) (Type v) :); have q205 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q47.run (q69.run
                            (q95.run (q132.run (q138.run (q142.run (q193.run (q201.run i)))))))))) (@Transfer.Prog.models_empty q201.stage) (@Rep.reidx _ _ _ I _ q197 q201) :); have q206 := (Transfer.Prog.models_push _ (fun ρ => Type
                            (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q5 _ (fun i => Type v) q205 q204 :); have q207 := (Rep.reidx (@Rep.reidx _ q11 _ D _ q151 q193) q201 :); have q208 := (Transfer.Prog.models_push _ (fun ρ =>
                            ρ.1.2 → ρ.2) q11 _ D _ (fun i => q9 (q47.run (q69.run (q95.run (q132.run (q138.run (q142.run (q193.run (q201.run i))))))))) q206 q207 :); have q209 := (Transfer.Prog.models_push _ (fun ρ =>
                            ρ.1.1.2) I _ q200 _ q202 q208 q203 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 D q200) _ q209 :) :); have q212 := (opack_rep _ _ (ieval D) _ _ (fun i x => q9 (q47.run (q69.run (q95.run (q132.run
                            (q138.run (q142.run (q193.run i))))))) x) q197 q199 q211 :); have q213 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q65 _ (opack (ieval D)) _ (fun i x => q9 (q47.run (q69.run (q95.run (q132.run
                            (q138.run (q142.run (q193.run i))))))) x) q198 q212 :); have q214 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q213 :); have q215 := (Transfer.Prog.models_push _ (fun ρ => Type (max u v))
                            (GermKit.U.standard (Type (max u v))) _ q90 _ (fun i => (x : q2 (q8.run (q47.run (q69.run (q95.run (q132.run (q138.run (q142.run (q193.run i))))))))) × q9 (q47.run (q69.run (q95.run (q132.run (q138.run (q142.run
                            (q193.run i))))))) x) (@Transfer.Prog.models_empty q193.stage) q214 :); have q216 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q92 _ (fun i => ℝ) q215
                            (@Transfer.tr_std q193.stage Type ℝ) :); have q217 := (Rep.reidx (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r q96 q97 q132) q138) q142) q193 :); have q218 := (Transfer.Prog.models_push _
                            (fun ρ => ρ.1.2 → ρ.2) (Arr q90 q92) _ r _ (fun i => q96 (q132.run (q138.run (q142.run (q193.run i))))) q216 q217 :); let q221 := (itransport q145 q219 q220 q192 :); have q224 := (fun
                            (q222 : ShelfModel.Sample) => q133 (q138.run (q142.run (q193.run q222))) (q143 (q193.run q222)) :); have q225 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q5 _
                            (fun i => Type v) q198 q199 :); have q226 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ D _ (fun i => q9 (q47.run (q69.run (q95.run (q132.run (q138.run (q142.run (q193.run i)))))))) q225
                            (Rep.reidx q151 q193) :); have q227 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q141 _ (fun i => q143 (q193.run i)) q226 (Rep.reidx q144 q193) :); have q228 := (Transfer.Prog.rep_read _ _ _ _ _
                            (@ieval._proof_1 I q5 D q141) _ q227 :); have q229 := (Transfer.Prog.models_push _ (fun ρ => Type v) q5 _ q145 _ (fun i => q9 (q47.run (q69.run (q95.run (q132.run (q138.run (q142.run (q193.run i))))))) (q143
                            (q193.run i))) (@Transfer.Prog.models_empty q193.stage) q228 :); have q230 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ (fun i =>
                            Type v) q198 q199 :); have q231 := (opack_rep _ _ (fun i => ieval D i) _ _ (fun i x => q9 (q47.run (q69.run (q95.run (q132.run (q138.run (q142.run (q193.run i))))))) x) q197 q199 q211 :);
                            have q232 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q65 _ q112 _ (fun i x => q9 (q47.run (q69.run (q95.run (q132.run (q138.run (q142.run (q193.run i))))))) x) q230 q231 :);
                            have q233 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q141 _ (fun i => q143 (q193.run i)) q232 (Rep.reidx q144 q193) :); have q234 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed
                            (Type v)) q112 q141) _ q233 :); have q235 := (Transfer.Prog.models_push _ (fun ρ => Type v) q5 _ q219 _ (fun i => q9 (q47.run (q69.run (q95.run (q132.run (q138.run (q142.run (q193.run i))))))) (q143
                            (q193.run i))) q229 q234 :); have q236 := (@Transfer.Prog.models_assumeProof q193.stage ((_ : (_ : PUnit.{1}) × Type v) × Type v) (fun ρ => ρ.1.2 = ρ.2) (q145 = q219) (Transfer.Prog.push
                            ((_ : PUnit.{1}) × Type v) (fun ρ => Type v) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) q5 Transfer.Prog.empty q145) q219) q220 (fun i => ⟨⟨PUnit.unit, q9 (q47.run (q69.run (q95.run (q132.run (q138.run
                            (q142.run (q193.run i))))))) (q143 (q193.run i))⟩, q9 (q47.run (q69.run (q95.run (q132.run (q138.run (q142.run (q193.run i))))))) (q143 (q193.run i))⟩) q224 q235 :); have q237 := (Transfer.Prog.models_push _
                            (fun ρ => ρ.1.1.2) q145 _ q192 _ q194 q236 q195 :); have q238 := (Transfer.Prog.rep_read _ _ _ _ _ (itransport._proof_2 _ _ q220 q192) _ q237 :); have q239 := (Transfer.Prog.models_push _ (fun ρ =>
                            ρ.2 → Type v) q65 _ q112 _ (fun i x => q9 (q47.run (q69.run (q95.run (q132.run (q138.run (q142.run (q193.run i))))))) x) q198 q231 :); have q240 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q141 _
                            (fun i => q143 (q193.run i)) q239 (Rep.reidx q144 q193) :); have q241 := (@Transfer.Prog.models_push q193.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ρ.1.2) (fun ρ => ρ.1.2 ρ.2) q219
                            (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Type v) q65 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u)
                            (GermKit.U.standard (Type u)) Transfer.Prog.empty I) q112) q141) q221 (fun i => ⟨⟨⟨PUnit.unit, q2 (q8.run (q47.run (q69.run (q95.run (q132.run (q138.run (q142.run (q193.run i))))))))⟩, fun i_1 => q9 (q47.run
                            (q69.run (q95.run (q132.run (q138.run (q142.run (q193.run i))))))) i_1⟩, q143 (q193.run i)⟩) (fun i => cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q9 (q47.run (q69.run (q95.run (q132.run (q138.run (q142.run
                            (q193.run i))))))) (q143 (q193.run i))⟩, q9 (q47.run (q69.run (q95.run (q132.run (q138.run (q142.run (q193.run i))))))) (q143 (q193.run i))⟩, q133 (q138.run (q142.run (q193.run i))) (q143 (q193.run i))⟩, q194 i⟩)
                            (q194 i)) q240 q238 :); have q242 := (Transfer.Prog.rep_read _ _ _ _ _ (@ISigma.mk._proof_1 I q112 q141 q221) _ q241 :); have q243 := (@Transfer.Prog.models_push q193.stage ((ρ : (_ : (_ : PUnit.{1}) × Type
                            (max u v)) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q90 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type (max u v)) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q90 q92) (Transfer.Prog.push ((_ : PUnit.{1}) × Type
                            (max u v)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type (max u v)) (GermKit.U.standard (Type (max u v))) Transfer.Prog.empty q90) q92) r) (IsInternal.pair hD q141 q192)
                            (fun i => ⟨⟨⟨PUnit.unit, (x : q2 (q8.run (q47.run (q69.run (q95.run (q132.run (q138.run (q142.run (q193.run i))))))))) × q9 (q47.run (q69.run (q95.run (q132.run (q138.run (q142.run (q193.run i))))))) x⟩, ℝ⟩, q96
                            (q132.run (q138.run (q142.run (q193.run i))))⟩) (fun i => ⟨q143 (q193.run i), cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q9 (q47.run (q69.run (q95.run (q132.run (q138.run (q142.run (q193.run i))))))) (q143
                            (q193.run i))⟩, q9 (q47.run (q69.run (q95.run (q132.run (q138.run (q142.run (q193.run i))))))) (q143 (q193.run i))⟩, q133 (q138.run (q142.run (q193.run i))) (q143 (q193.run i))⟩, q194 i⟩) (q194 i)⟩) q218 q242 :);
                            (Transfer.Prog.rep_read _ _ _ _ _ q196 _ q243 :) :); have q245 := (opackOn_rep q145 _ (fun k => ieval r (IsInternal.pair hD q141 k)) _ _ (fun i k => q96 (q132.run (q138.run (q142.run i))) ⟨q143 i, cast
                            (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q9 (q47.run (q69.run (q95.run (q132.run (q138.run (q142.run i)))))) (q143 i)⟩, q9 (q47.run (q69.run (q95.run (q132.run (q138.run (q142.run i)))))) (q143 i)⟩, q133 (q138.run
                            (q142.run i)) (q143 i)⟩, k⟩) k⟩) q154 (@Transfer.tr_std q142.stage Type ℝ) q244 (HFinset.pred (supp q146)) :); have q246 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr q145 q92) _ q147 _ (fun i k =>
                            q96 (q132.run (q138.run (q142.run i))) ⟨q143 i, cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q9 (q47.run (q69.run (q95.run (q132.run (q138.run (q142.run i)))))) (q143 i)⟩, q9 (q47.run (q69.run (q95.run (q132.run
                            (q138.run (q142.run i)))))) (q143 i)⟩, q133 (q138.run (q142.run i)) (q143 i)⟩, k⟩) k⟩) q191 q245 :); have q247 := (Transfer.Prog.rep_read _ _ _ _ _ (@eval._proof_1 q145 q146 q147) _ q246 :);
                            have q248 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q92 _ (fun i => ℝ) q148 (@Transfer.tr_std q142.stage Type ℝ) :); have q249 := (Transfer.Prog.models_push _ (fun ρ =>
                            ρ.1.2 → ρ.2) (Arr I q92) _ q137 _ (fun i => q139 (q142.run i)) q248 (Rep.reidx q140 q142) :); have q250 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q141 _ q143 q249 q144 :);
                            have q251 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q92 q137 q141) _ q250 :); (Transfer.tr_eq _ _ (heval q146 fun k => ieval r (IsInternal.pair hD q141 k)) (ieval q137 q141) _ _ q247 q251 :) :);
                            (@Transfer.tr_all q138.stage I (fun i => q2 (q8.run (q47.run (q69.run (q95.run (q132.run (q138.run i))))))) (fun i => (heval (IsInternal.sec u c i) fun k => ieval r (IsInternal.pair hD i k)) = ieval q137 i)
                            (fun i i_1 => ((cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, FMeasure (q9 (q47.run (q69.run (q95.run (q132.run (q138.run i))))) i_1)⟩, FMeasure (q9 (q47.run (q69.run (q95.run (q132.run (q138.run i))))) i_1)⟩, q48
                            (q69.run (q95.run (q132.run (q138.run i)))) i_1⟩, q70 (q95.run (q132.run (q138.run i))) i_1⟩) (q70 (q95.run (q132.run (q138.run i))) i_1)).eval fun k => q96 (q132.run (q138.run i)) ⟨i_1, cast (itransport._proof_1
                            ⟨⟨⟨⟨PUnit.unit, q9 (q47.run (q69.run (q95.run (q132.run (q138.run i))))) i_1⟩, q9 (q47.run (q69.run (q95.run (q132.run (q138.run i))))) i_1⟩, q133 (q138.run i) i_1⟩, k⟩) k⟩) = q139 i i_1) (@Rep.reidx _ _ _ I _
                            (@Rep.reidx _ _ _ I _ q100 q132) q138) q253 :) :); have q256 := (@Transfer.tr_ex q132.stage (Arr I q92) (fun i => q2 (q8.run (q47.run (q69.run (q95.run (q132.run i))))) → ℝ) (fun g => ∀ (i : Obj.El I), (heval
                            (IsInternal.sec u c i) fun k => ieval r (IsInternal.pair hD i k)) = ieval g i) (fun i g => ∀ (i_1 : q2 (q8.run (q47.run (q69.run (q95.run (q132.run i)))))), ((cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, FMeasure
                            (q9 (q47.run (q69.run (q95.run (q132.run i)))) i_1)⟩, FMeasure (q9 (q47.run (q69.run (q95.run (q132.run i)))) i_1)⟩, q48 (q69.run (q95.run (q132.run i))) i_1⟩, q70 (q95.run (q132.run i)) i_1⟩) (q70 (q95.run
                            (q132.run i)) i_1)).eval fun k => q96 (q132.run i) ⟨i_1, cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q9 (q47.run (q69.run (q95.run (q132.run i)))) i_1⟩, q9 (q47.run (q69.run (q95.run
                            (q132.run i)))) i_1⟩, q133 i i_1⟩, k⟩) k⟩) = g i_1) q136 q255 :); have q259 := (fun (q257 : ShelfModel.Sample) => @AutoInt.solve (q2 (q8.run (q47.run (q69.run (q95.run (q132.run q257)))))) ℝ (fun i => (cast
                            (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, FMeasure (q9 (q47.run (q69.run (q95.run (q132.run q257)))) i)⟩, FMeasure (q9 (q47.run (q69.run (q95.run (q132.run q257)))) i)⟩, q48 (q69.run (q95.run (q132.run q257))) i⟩, q70
                            (q95.run (q132.run q257)) i⟩) (q70 (q95.run (q132.run q257)) i)).eval fun k => q96 (q132.run q257) ⟨i, cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q9 (q47.run (q69.run (q95.run (q132.run q257)))) i⟩, q9 (q47.run
                            (q69.run (q95.run (q132.run q257)))) i⟩, q133 q257 i⟩, k⟩) k⟩) :); (Transfer.doneBase q132.stage _ (Transfer.finish _ _ q256 q259) :) :); (Transfer.dischargeProof _ _ _ q99 _ q131 q261 :) :);
                            (Transfer.discharge _ _ (Arr q90 q92) _ _ q94 q262 :) :); (Transfer.discharge _ _ (ISections fun i => HMeasure (ieval D i)) _ _ q68 q264 :) :); (Transfer.dischargeProof _ _ _ q13 _ q46 q266 :) :);
                            (Transfer.discharge _ _ q11 _ _ q7 q267 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q268 :)
                          exact AutoInt.of_spec (Transfer.doneClose _ _ q270))) (fun i => heval (u.sec c i) (fun k => r (hD.pair i k)))
    (fun i => reval_approx _ (by exact fun (I_1 : Probe) => plot_fun fun (J : Probe) (r_1 : Obj.El (↑J ⟶ᵢ ↑I_1)) (x : Obj.El ↑J → Obj.El (ieval D i)) (a : Plot x) => Plot.app (legal_ieval_const r J) (Transfer.Prog.plot_read
       ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ρ.1.2) × ρ.1.2 ρ.2) (fun (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ρ.1.2) × ρ.1.2 ρ.2) => Sigma ρ.1.1.2) (fun
       (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ρ.1.2) × ρ.1.2 ρ.2) => ⟨ρ.1.2, ρ.2⟩) (Transfer.Prog.plot_push ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ρ.1.2) (fun
       (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ρ.1.2) => ρ.1.2 ρ.2) (legal_auto (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) =>
       ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun (ρ : (_ : PUnit.{1}) × Type u) => ρ.2 → Type v) (I ⟶ᵢ fixed (Type v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type u) (GermKit.U.standard
       (Type u)) Transfer.Prog.empty I) (opack fun (i : Obj.El I) => ieval D i)) i) J) (Transfer.Prog.plot_read ((ρ : { ρ : (_ : (_ : PUnit.{1}) × Type v) × Type v // ρ.1.2 = ρ.2 }) × ρ.1.1.2) (fun
       (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type v) × Type v // ρ.1.2 = ρ.2 }) × ρ.1.1.2) => ρ.1.1.2) (fun (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type v) × Type v // ρ.1.2 = ρ.2 }) × ρ.1.1.2) => cast (itransport._proof_1 ρ) ρ.2)
       (Transfer.Prog.plot_push { ρ : (_ : (_ : PUnit.{1}) × Type v) × Type v // ρ.1.2 = ρ.2 } (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type v) × Type v // ρ.1.2 = ρ.2 }) => ρ.1.1.2) (legal_auto (Transfer.Prog.assumeProof
       ((_ : (_ : PUnit.{1}) × Type v) × Type v) (fun (ρ : (_ : (_ : PUnit.{1}) × Type v) × Type v) => ρ.1.2 = ρ.2) ((fun (i : Obj.El I) => ieval D i) i = ieval (opack fun (i : Obj.El I) => ieval D i) i) (Transfer.Prog.push
       ((_ : PUnit.{1}) × Type v) (fun (ρ : (_ : PUnit.{1}) × Type v) => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type v) (GermKit.U.standard (Type v)) Transfer.Prog.empty ((fun
       (i : Obj.El I) => ieval D i) i)) (ieval (opack fun (i : Obj.El I) => ieval D i) i)) (IsInternal.pair._proof_1 hD i)) J) ‹Plot x›))))) (fun k => ?_))
  simpa only [hD.apply_pair f] using hr (hD.pair i k)

set_option maxHeartbeats 4000000 in
/-- Measure integration for a varying family of domains. Summand as
reward on the extended context gives a family of menus compatible
with `offers_mix`. -/
theorem reval_reward (hD : IsInternal D) (hμ : Boxed μ)
    (hf : UnderBox D f (fun _ => Reward)) :
    Reward (fun i => reval (μ i) (f i)) := by
  obtain ⟨D,rfl⟩ := hD
  obtain ⟨c,u,rfl⟩ := hμ.sections
  let hD := isInternal_arr D
  obtain ⟨S,m,o⟩ := hf.onExtend hD
  refine Reward.of_menus (hm := by (set_option backward.isDefEq.respectTransparency false in
                         let q5 := GermKit.U.standard (Type v)
                         let q11 := Arr I q5
                         have q13 := fun (q12 : Obj.El I) => id (IsInternal.sec._proof_1 u q12)
                         let q18 := opack fun i => HMeasure (ieval D i)
                         let q65 := Arr I (fixed (Type v))
                         let q66 := opack fun i => HMeasure (ieval D i)
                         let q90 := Extend (ieval D)
                         let q92 := GermKit.U.standard Type
                         have q105 := fun (q104 : Obj.El I) => id (IsInternal.pair._proof_1 hD q104)
                         let q118 := opack fun i => ieval D i
                         have q382 := fun (q1 : ShelfModel.Stage) => have q380 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ q2
                           (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q5 _ (fun i => Type v) q4 (@Transfer.tr_std q1 (Type (v + 1))
                           (Type v)) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q379 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → Type v) (q10 : Rep q8.stage D q9) =>
                           have q45 := (fun (q14 : Obj.El I) (q15 : Reidx q8.stage) (q16 : (i : ShelfModel.Sample) → q2 (q8.run (q15.run i))) (q17 : Rep q15.stage q14 q16) => have q19 := (@Transfer.tr_std q15.stage (Type (v + 1))
                           (Type v) :); have q32 := (fun (q20 : Obj.El I) (q21 : Reidx q15.stage) (q22 : (i : ShelfModel.Sample) → q2 (q8.run (q15.run (q21.run i)))) (q23 : Rep q21.stage q20 q22) => have q24 := (Transfer.Prog.models_push _
                           (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q15.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q21) :);
                           have q25 := (@Transfer.tr_std q21.stage (Type (v + 1)) (Type v) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q5 _ (fun i => Type v) q24 q25 :);
                           have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ D _ (fun i => q9 (q15.run (q21.run i))) q26 (Rep.reidx (Rep.reidx q10 q15) q21) :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
                           ρ.1.1.2) I _ q20 _ q22 q27 q23 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 D q20) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type v) q5 _ (ieval D q20) _ (fun i => q9
                           (q15.run (q21.run i)) (q22 i)) (@Transfer.Prog.models_empty q21.stage) q29 :); (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q30 :) :); have q33 := (opack_rep _ _ (fun i => HMeasure (ieval D i)) _ _
                           (fun i i_1 => FMeasure (q9 (q15.run i) i_1)) (Rep.reidx (Rep.reidx q3 q8) q15) q19 q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run
                           (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q8) q15) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q5 _ (fun i =>
                           Type v) q34 q19 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ q18 _ (fun i i_1 => FMeasure (q9 (q15.run i) i_1)) q35 q33 :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
                           ρ.1.1.2) I _ q14 _ q16 q36 q17 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 q18 q14) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ D _ (fun i => q9
                           (q15.run i)) q35 (Rep.reidx q10 q15) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q14 _ q16 q39 q17 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 D q14) _ q40 :);
                           have q42 := (Transfer.Prog.models_push _ (fun ρ => Type v) q5 _ (ieval D q14) _ (fun i => q9 (q15.run i) (q16 i)) (@Transfer.Prog.models_empty q15.stage) q41 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ =>
                           FMeasure ρ.2) _ _ q42 :); (Transfer.tr_eq _ _ (ieval q18 q14) (HMeasure (ieval D q14)) _ _ q38 q43 :) :); have q46 := (Transfer.tr_all _ _ (fun i => ieval q18 i = HMeasure (ieval D i)) (fun i i_1 => FMeasure
                           (q9 i i_1) = FMeasure (q9 i i_1)) (Rep.reidx q3 q8) q45 :); have q378 := (fun (q47 : Reidx q8.stage) (q48 : ∀ (i : ShelfModel.Sample) (i_1 : q2 (q8.run (q47.run i))), FMeasure (q9 (q47.run i) i_1) = FMeasure (q9
                           (q47.run i) i_1)) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q47.run i))) (@Transfer.Prog.models_empty q47.stage) (Rep.reidx
                           (Rep.reidx q3 q8) q47) :); have q50 := (@Transfer.tr_std q47.stage (Type (v + 1)) (Type v) :); have q63 := (fun (q51 : Obj.El I) (q52 : Reidx q47.stage) (q53 : (i : ShelfModel.Sample) → q2 (q8.run (q47.run
                           (q52.run i)))) (q54 : Rep q52.stage q51 q53) => have q55 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q47.run (q52.run i))))
                           (@Transfer.Prog.models_empty q52.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q47) q52) :); have q56 := (@Transfer.tr_std q52.stage (Type (v + 1)) (Type v) :); have q57 := (Transfer.Prog.models_push _ (fun ρ =>
                           Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q5 _ (fun i => Type v) q55 q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ D _ (fun i => q9 (q47.run (q52.run i))) q57 (Rep.reidx
                           (Rep.reidx q10 q47) q52) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q51 _ q53 q58 q54 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 D q51) _ q59 :);
                           have q61 := (Transfer.Prog.models_push _ (fun ρ => Type v) q5 _ (ieval D q51) _ (fun i => q9 (q47.run (q52.run i)) (q53 i)) (@Transfer.Prog.models_empty q52.stage) q60 :); (Transfer.Prog.rep_readType _ (fun ρ =>
                           FMeasure ρ.2) _ _ q61 :) :); have q64 := (opack_rep _ _ (fun i => HMeasure (ieval D i)) _ _ (fun i i_1 => FMeasure (q9 (q47.run i) i_1)) (Rep.reidx (Rep.reidx q3 q8) q47) q50 q63 :);
                           have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q65 _ q66 _ (fun i i_1 => FMeasure (q9 (q47.run i) i_1)) q49 q64 :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ =>
                           (x : ρ.1.2) → ρ.2 x) _ _ q67 :); have q376 := (fun (q69 : Reidx q47.stage) (q70 : (i : ShelfModel.Sample) → (x : q2 (q8.run (q47.run (q69.run i)))) → FMeasure (q9 (q47.run (q69.run i)) x))
                           (q71 : Rep q69.stage c q70) => have q72 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q47.run (q69.run i)))) (@Transfer.Prog.models_empty q69.stage)
                           (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q47) q69) :); have q73 := (@Transfer.tr_std q69.stage (Type (v + 1)) (Type v) :); have q86 := (fun (q74 : Obj.El I) (q75 : Reidx q69.stage)
                           (q76 : (i : ShelfModel.Sample) → q2 (q8.run (q47.run (q69.run (q75.run i))))) (q77 : Rep q75.stage q74 q76) => have q78 := (@Transfer.tr_std q75.stage (Type (v + 1)) (Type v) :); have q79 := (Rep.reidx (Rep.reidx
                           (Rep.reidx (Rep.reidx q3 q8) q47) q69) q75 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q47.run (q69.run (q75.run i)))))
                           (@Transfer.Prog.models_empty q75.stage) q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q5 _ (fun i => Type v) q80 q78 :); have q82 := (Rep.reidx
                           (Rep.reidx (Rep.reidx q10 q47) q69) q75 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ D _ (fun i => q9 (q47.run (q69.run (q75.run i)))) q81 q82 :);
                           have q84 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q74 _ q76 q83 q77 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 D q74) _ q84 :) :); have q87 := (opack_rep _ _ (ieval D) _ _
                           (fun i x => q9 (q47.run (q69.run i)) x) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q47) q69) q73 q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q65 _ (opack (ieval D)) _ (fun i x => q9
                           (q47.run (q69.run i)) x) q72 q87 :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q88 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type (max u v)) (GermKit.U.standard (Type
                           (max u v))) _ q90 _ (fun i => (x : q2 (q8.run (q47.run (q69.run i)))) × q9 (q47.run (q69.run i)) x) (@Transfer.Prog.models_empty q69.stage) q89 :); have q93 := (Transfer.Prog.models_push _ (fun ρ =>
                           Type) q92 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q69.stage) (@Transfer.tr_std q69.stage Type World) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q92 _ (fixed ℝ) _ (fun i => ℝ) q93
                           (@Transfer.tr_std q69.stage Type ℝ) :); have q95 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q92 _ Read _ (fun i => World → ℝ)
                           (@Transfer.Prog.models_empty q69.stage) q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q92 _ (fixed Prop) _ (fun i => Prop) q96 (@Transfer.tr_std q69.stage Type Prop) :);
                           have q98 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q92 _ Menu _ (fun i => (World → ℝ) → Prop) q91 q98 :);
                           have q100 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q99 :); have q374 := (fun (q101 : Reidx q69.stage) (q102 : (i : ShelfModel.Sample) → (x : q2 (q8.run (q47.run (q69.run (q101.run i))))) × q9
                           (q47.run (q69.run (q101.run i))) x → (World → ℝ) → Prop) (q103 : Rep q101.stage m q102) => have q106 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q47) q69) q101 :); have q136 := (fun (q107 : Obj.El I)
                           (q108 : Reidx q101.stage) (q109 : (i : ShelfModel.Sample) → q2 (q8.run (q47.run (q69.run (q101.run (q108.run i)))))) (q110 : Rep q108.stage q107 q109) => have q111 := (@Transfer.tr_std q108.stage (Type (v + 1))
                           (Type v) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q47.run (q69.run (q101.run (q108.run i))))))
                           (@Transfer.Prog.models_empty q108.stage) (@Rep.reidx _ _ _ I _ q106 q108) :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q5 _ (fun i =>
                           Type v) q112 q111 :); have q114 := (Rep.reidx (@Rep.reidx _ q11 _ D _ (Rep.reidx (Rep.reidx q10 q47) q69) q101) q108 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ D _ (fun i => q9
                           (q47.run (q69.run (q101.run (q108.run i))))) q113 q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q107 _ q109 q115 q110 :); have q117 := (Transfer.Prog.rep_read _ _ _ _ _
                           (@ieval._proof_1 I q5 D q107) _ q116 :); have q129 := (fun (q119 : Obj.El I) (q120 : Reidx q108.stage) (q121 : (i : ShelfModel.Sample) → q2 (q8.run (q47.run (q69.run (q101.run (q108.run (q120.run i)))))))
                           (q122 : Rep q120.stage q119 q121) => have q123 := (@Transfer.tr_std q120.stage (Type (v + 1)) (Type v) :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i =>
                           q2 (q8.run (q47.run (q69.run (q101.run (q108.run (q120.run i))))))) (@Transfer.Prog.models_empty q120.stage) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q106 q108) q120) :);
                           have q125 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q5 _ (fun i => Type v) q124 q123 :); have q126 := (Transfer.Prog.models_push _ (fun ρ =>
                           ρ.1.2 → ρ.2) q11 _ D _ (fun i => q9 (q47.run (q69.run (q101.run (q108.run (q120.run i)))))) q125 (@Rep.reidx _ q11 _ D _ q114 q120) :); have q127 := (Transfer.Prog.models_push _ (fun ρ =>
                           ρ.1.1.2) I _ q119 _ q121 q126 q122 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 D q119) _ q127 :) :); have q130 := (opack_rep _ _ (fun i => ieval D i) _ _ (fun i i_1 => q9 (q47.run (q69.run
                           (q101.run (q108.run i)))) i_1) (@Rep.reidx _ _ _ I _ q106 q108) q111 q129 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ (fun i =>
                           Type v) q112 q111 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q65 _ q118 _ (fun i i_1 => q9 (q47.run (q69.run (q101.run (q108.run i)))) i_1) q131 q130 :);
                           have q133 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q107 _ q109 q132 q110 :); have q134 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed (Type v)) q118 q107) _ q133 :);
                           (Transfer.tr_eq _ _ (ieval D q107) (ieval q118 q107) _ _ q117 q134 :) :); have q137 := (Transfer.tr_all _ _ (fun i => ieval D i = ieval q118 i) (fun i i_1 => q9 (q47.run (q69.run (q101.run i))) i_1 = q9 (q47.run
                           (q69.run (q101.run i))) i_1) q106 q136 :); have q373 := (fun (q138 : Reidx q101.stage) (q139 : ∀ (i : ShelfModel.Sample) (i_1 : q2 (q8.run (q47.run (q69.run (q101.run (q138.run i)))))), q9 (q47.run (q69.run
                           (q101.run (q138.run i)))) i_1 = q9 (q47.run (q69.run (q101.run (q138.run i)))) i_1) => have q140 := (Transfer.Prog.models_push _ (fun ρ => Type) q92 _ Worlds _ (fun i => World)
                           (@Transfer.Prog.models_empty q138.stage) (@Transfer.tr_std q138.stage Type World) :); have q141 := (Transfer.Prog.models_push _ (fun ρ => Type) q92 _ (fixed ℝ) _ (fun i => ℝ) q140
                           (@Transfer.tr_std q138.stage Type ℝ) :); have q142 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q141 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Type) q92 _ Read _ (fun i => World → ℝ)
                           (@Transfer.Prog.models_empty q138.stage) q142 :); have q144 := (Transfer.Prog.models_push _ (fun ρ => Type) q92 _ (fixed Prop) _ (fun i => Prop) q143 (@Transfer.tr_std q138.stage Type Prop) :);
                           have q145 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q144 :); have q146 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q47.run (q69.run
                           (q101.run (q138.run i)))))) (@Transfer.Prog.models_empty q138.stage) (@Rep.reidx _ _ _ I _ q106 q138) :); have q147 := (Transfer.Prog.models_push _ (fun ρ => Type) q92 _ Menu _ (fun i =>
                           (World → ℝ) → Prop) q146 q145 :); have q148 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q147 :); have q367 := (fun (q149 : Obj.El (Arr I Menu)) (q150 : Reidx q138.stage)
                           (q151 : (i : ShelfModel.Sample) → q2 (q8.run (q47.run (q69.run (q101.run (q138.run (q150.run i)))))) → (World → ℝ) → Prop) (q152 : Rep q150.stage q149 q151) => have q365 := (fun (q153 : Obj.El I)
                           (q154 : Reidx q150.stage) (q155 : (i : ShelfModel.Sample) → q2 (q8.run (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run i)))))))) (q156 : Rep q154.stage q153 q155) =>
                           have q157 := (Transfer.Prog.models_push _ (fun ρ => Type) q92 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q154.stage) (@Transfer.tr_std q154.stage Type World) :);
                           have q158 := (Transfer.Prog.models_push _ (fun ρ => Type) q92 _ (fixed ℝ) _ (fun i => ℝ) q157 (@Transfer.tr_std q154.stage Type ℝ) :); have q159 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q158 :);
                           have q168 := (Rep.reidx (@Rep.reidx _ q11 _ D _ (@Rep.reidx _ q11 _ D _ (@Rep.reidx _ q11 _ D _ (Rep.reidx (Rep.reidx q10 q47) q69) q101) q138) q150) q154 :); let q172 := (ieval D q153 :);
                           let q180 := (Arr q172 Read :); let q201 := (IsInternal.sec u c q153 :); have q202 := (itransport._proof_2 _ _ (IsInternal.sec._proof_1 u q153) (deval c q153) :); let q223 := (ieval q18 q153 :);
                           let q225 := (HMeasure q172 :); let q227 := (Transfer.Prog.push ((_ : PUnit.{1}) × Type v) (fun ρ => Type v) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) q5 Transfer.Prog.empty q223) q225 :);
                           have q230 := (Rep.reidx (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c q70 q71 q101) q138) q150) q154 :); have q235 := (IsInternal.sec._proof_1 u q153 :); let q242 := (opack fun k => ieval m
                           (IsInternal.pair hD q153 k) :); let q283 := (ieval q118 q153 :); have q284 := (IsInternal.pair._proof_1 hD q153 :); have q357 := (fun (q160 : Obj.El Read) (q161 : Reidx q154.stage)
                           (q162 : ShelfModel.Sample → World → ℝ) (q163 : Rep q161.stage q160 q162) => have q164 := (Rep.reidx (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q106 q138) q150) q154) q161 :);
                           have q165 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run i)))))))))
                           (@Transfer.Prog.models_empty q161.stage) q164 :); have q166 := (@Transfer.tr_std q161.stage (Type (v + 1)) (Type v) :); have q167 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type
                           (v + 1))) _ q5 _ (fun i => Type v) q165 q166 :); have q169 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ D _ (fun i => q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run
                           (q161.run i)))))))) q167 (Rep.reidx q168 q161) :); have q170 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q153 _ (fun i => q155 (q161.run i)) q169 (@Rep.reidx _ I _ q153 q155 q156 q161) :);
                           have q171 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 D q153) _ q170 :); have q173 := (Transfer.Prog.models_push _ (fun ρ => Type v) q5 _ q172 _ (fun i => q9 (q47.run (q69.run (q101.run (q138.run
                           (q150.run (q154.run (q161.run i))))))) (q155 (q161.run i))) (@Transfer.Prog.models_empty q161.stage) q171 :); have q174 := (Transfer.Prog.models_push _ (fun ρ => Type) q92 _ Worlds _ (fun i => World)
                           (@Transfer.Prog.models_empty q161.stage) (@Transfer.tr_std q161.stage Type World) :); have q175 := (Transfer.Prog.models_push _ (fun ρ => Type) q92 _ (fixed ℝ) _ (fun i => ℝ) q174
                           (@Transfer.tr_std q161.stage Type ℝ) :); have q176 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q175 :); have q177 := (Transfer.Prog.models_push _ (fun ρ => Type) q92 _ Read _ (fun i =>
                           World → ℝ) q173 q176 :); have q178 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q177 :); have q280 := (Rep.reidx (@Rep.reidx _ _ _ m _ (@Rep.reidx _ _ _ m _
                           (@Rep.reidx _ _ _ m q102 q103 q138) q150) q154) q161 :); have q355 := (fun (q179 : Obj.El q180) (q181 : Reidx q161.stage) (q182 : (i : ShelfModel.Sample) → q9 (q47.run (q69.run (q101.run (q138.run (q150.run
                           (q154.run (q161.run (q181.run i)))))))) (q155 (q161.run (q181.run i))) → World → ℝ) (q183 : Rep q181.stage q179 q182) => have q184 := (@Transfer.tr_std q181.stage (Type (v + 1)) (Type v) :);
                           have q185 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run i))))))))))
                           (@Transfer.Prog.models_empty q181.stage) (@Rep.reidx _ _ _ I _ q164 q181) :); have q186 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q5 _ (fun i =>
                           Type v) q185 q184 :); have q187 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ D _ (fun i => q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run i))))))))) q186
                           (Rep.reidx (Rep.reidx q168 q161) q181) :); have q188 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q153 _ (fun i => q155 (q161.run (q181.run i))) q187 (@Rep.reidx _ I _ q153 _
                           (@Rep.reidx _ I _ q153 q155 q156 q161) q181) :); have q189 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 D q153) _ q188 :); have q319 := (fun (q190 : Obj.El q172) (q191 : Reidx q181.stage)
                           (q192 : (i : ShelfModel.Sample) → q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run i))))))))) (q155 (q161.run (q181.run (q191.run i)))))
                           (q193 : Rep q191.stage q190 q192) => have q194 := (@Transfer.tr_std q191.stage (Type (v + 1)) (Type v) :); have q195 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i =>
                           q2 (q8.run (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run i))))))))))) (@Transfer.Prog.models_empty q191.stage) (@Rep.reidx _ _ _ I _
                           (@Rep.reidx _ _ _ I _ q164 q181) q191) :); have q196 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q5 _ (fun i => Type v) q195 q194 :);
                           have q197 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ D _ (fun i => q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run i)))))))))) q196
                           (@Rep.reidx _ q11 _ D _ (Rep.reidx (Rep.reidx q168 q161) q181) q191) :); have q198 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q153 _ (fun i => q155 (q161.run (q181.run (q191.run i)))) q197
                           (@Rep.reidx _ I _ q153 _ (@Rep.reidx _ I _ q153 _ (@Rep.reidx _ I _ q153 q155 q156 q161) q181) q191) :); have q199 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 D q153) _ q198 :);
                           have q200 := (Transfer.Prog.models_push _ (fun ρ => Type v) q5 _ q172 _ (fun i => q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run i))))))))) (q155 (q161.run (q181.run
                           (q191.run i))))) (@Transfer.Prog.models_empty q191.stage) q199 :); have q205 := (fun (q203 : ShelfModel.Sample) => q48 (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run q203))))))))
                           (q155 (q161.run (q181.run (q191.run q203)))) :); have q218 := (fun (q206 : Obj.El I) (q207 : Reidx q191.stage) (q208 : (i : ShelfModel.Sample) → q2 (q8.run (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run
                           (q161.run (q181.run (q191.run (q207.run i)))))))))))) (q209 : Rep q207.stage q206 q208) => have q210 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run
                           (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run (q207.run i)))))))))))) (@Transfer.Prog.models_empty q207.stage) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _
                           (@Rep.reidx _ _ _ I _ q164 q181) q191) q207) :); have q211 := (@Transfer.tr_std q207.stage (Type (v + 1)) (Type v) :); have q212 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type
                           (v + 1))) _ q5 _ (fun i => Type v) q210 q211 :); have q213 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ D _ (fun i => q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run
                           (q181.run (q191.run (q207.run i))))))))))) q212 (@Rep.reidx _ q11 _ D _ (@Rep.reidx _ q11 _ D _ (Rep.reidx (Rep.reidx q168 q161) q181) q191) q207) :); have q214 := (Transfer.Prog.models_push _ (fun ρ =>
                           ρ.1.1.2) I _ q206 _ q208 q213 q209 :); have q215 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 D q206) _ q214 :); have q216 := (Transfer.Prog.models_push _ (fun ρ => Type v) q5 _ (ieval D q206) _
                           (fun i => q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run (q207.run i)))))))))) (q208 i)) (@Transfer.Prog.models_empty q207.stage) q215 :); (Transfer.Prog.rep_readType _
                           (fun ρ => FMeasure ρ.2) _ _ q216 :) :); have q219 := (opack_rep _ _ (fun i => HMeasure (ieval D i)) _ _ (fun i i_1 => FMeasure (q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run
                           (q191.run i))))))))) i_1)) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q164 q181) q191) q194 q218 :); have q220 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ q18 _ (fun i i_1 => FMeasure (q9
                           (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run i))))))))) i_1)) q196 q219 :); have q221 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q153 _ (fun i => q155
                           (q161.run (q181.run (q191.run i)))) q220 (@Rep.reidx _ I _ q153 _ (@Rep.reidx _ I _ q153 _ (@Rep.reidx _ I _ q153 q155 q156 q161) q181) q191) :); have q222 := (Transfer.Prog.rep_read _ _ _ _ _
                           (@ieval._proof_1 I q5 q18 q153) _ q221 :); have q224 := (Transfer.Prog.models_push _ (fun ρ => Type v) q5 _ q223 _ (fun i => FMeasure (q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run
                           (q181.run (q191.run i))))))))) (q155 (q161.run (q181.run (q191.run i)))))) (@Transfer.Prog.models_empty q191.stage) q222 :); have q226 := (Transfer.Prog.models_push _ (fun ρ => Type v) q5 _ q225 _ (fun i =>
                           FMeasure (q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run i))))))))) (q155 (q161.run (q181.run (q191.run i)))))) q224 (@Transfer.Prog.rep_readType _ _ _ _ _ q200) :);
                           have q228 := (@Transfer.Prog.models_assumeProof q191.stage ((_ : (_ : PUnit.{1}) × Type v) × Type v) (fun ρ => ρ.1.2 = ρ.2) (q223 = q225) q227 (IsInternal.sec._proof_1 u q153) (fun i => ⟨⟨PUnit.unit, FMeasure (q9
                           (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run i))))))))) (q155 (q161.run (q181.run (q191.run i)))))⟩, FMeasure (q9 (q47.run (q69.run (q101.run (q138.run (q150.run
                           (q154.run (q161.run (q181.run (q191.run i))))))))) (q155 (q161.run (q181.run (q191.run i)))))⟩) q205 q226 :); have q229 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q65 _ q66 _ (fun i i_1 => FMeasure
                           (q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run i))))))))) i_1)) q195 (@opack_rep _ I _ _ _ _ _ (@Rep.reidx _ _ _ I _
                           (@Rep.reidx _ _ _ I _ q164 q181) q191) q194 q218) :); have q231 := (Rep.reidx (Rep.reidx (Rep.reidx q230 q161) q181) q191 :); have q232 := (Transfer.Prog.models_push _ (fun ρ => (x : ρ.1.2) → ρ.2 x)
                           (DArr q66) _ c _ (fun i => q70 (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run i)))))))) q229 q231 :); have q233 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q153 _ (fun i => q155
                           (q161.run (q181.run (q191.run i)))) q232 (@Rep.reidx _ I _ q153 _ (@Rep.reidx _ I _ q153 _ (@Rep.reidx _ I _ q153 q155 q156 q161) q181) q191) :); have q234 := (Transfer.Prog.rep_read _ _ _ _ _
                           (@deval._proof_1 I q66 c q153) _ q233 :); have q236 := (@Transfer.Prog.models_push q191.stage ({ ρ : (_ : (_ : PUnit.{1}) × Type v) × Type v // ρ.1.2 = ρ.2 }) (fun ρ => ρ.1.1.2) q223 (Transfer.Prog.assumeProof
                           ((_ : (_ : PUnit.{1}) × Type v) × Type v) (fun ρ => ρ.1.2 = ρ.2) (q223 = q225) q227 q235) (deval c q153) (fun i => ⟨⟨⟨PUnit.unit, FMeasure (q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run
                           (q181.run (q191.run i))))))))) (q155 (q161.run (q181.run (q191.run i)))))⟩, FMeasure (q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run i))))))))) (q155 (q161.run (q181.run
                           (q191.run i)))))⟩, q48 (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run i)))))))) (q155 (q161.run (q181.run (q191.run i))))⟩) (fun i => q70 (q101.run (q138.run (q150.run (q154.run
                           (q161.run (q181.run (q191.run i))))))) (q155 (q161.run (q181.run (q191.run i))))) q228 q234 :); have q237 := (@Transfer.Prog.models_push q191.stage ((_ : PUnit.{1}) × Type v) (fun ρ => FMeasure ρ.2) q225
                           (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) q5 Transfer.Prog.empty q172) q201 (fun i => ⟨PUnit.unit, q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run i))))))))) (q155
                           (q161.run (q181.run (q191.run i))))⟩) (fun i => cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, FMeasure (q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run i))))))))) (q155
                           (q161.run (q181.run (q191.run i)))))⟩, FMeasure (q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run i))))))))) (q155 (q161.run (q181.run (q191.run i)))))⟩, q48 (q69.run
                           (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run i)))))))) (q155 (q161.run (q181.run (q191.run i))))⟩, q70 (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run i))))))) (q155
                           (q161.run (q181.run (q191.run i))))⟩) (q70 (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run i))))))) (q155 (q161.run (q181.run (q191.run i)))))) q200
                           (Transfer.Prog.rep_read _ _ _ _ _ q202 _ q236) :); have q238 := (Transfer.Prog.rep_read _ _ _ _ _ (@supp._proof_1 q172 q201) _ q237 :); have q239 := (@Transfer.Prog.models_push q191.stage
                           ((_ : PUnit.{1}) × Type v) (fun ρ => Finset ρ.2) (HFinset q172) (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) q5 Transfer.Prog.empty q172) (supp q201) (fun i => ⟨PUnit.unit, q9 (q47.run (q69.run (q101.run
                           (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run i))))))))) (q155 (q161.run (q181.run (q191.run i))))⟩) (fun i => FMeasure.supp (cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, FMeasure (q9 (q47.run (q69.run
                           (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run i))))))))) (q155 (q161.run (q181.run (q191.run i)))))⟩, FMeasure (q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run
                           (q181.run (q191.run i))))))))) (q155 (q161.run (q181.run (q191.run i)))))⟩, q48 (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run i)))))))) (q155 (q161.run (q181.run
                           (q191.run i))))⟩, q70 (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run i))))))) (q155 (q161.run (q181.run (q191.run i))))⟩) (q70 (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run
                           (q191.run i))))))) (q155 (q161.run (q181.run (q191.run i))))))) q200 q238 :); have q240 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q172 _ q190 _ q192 q239 q193 :); have q241 := (Transfer.Prog.tr_readProp _
                           (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q240 :); let q243 := (ieval q242 q190 :); have q244 := (@ieval._proof_1 Read (fixed Prop) q243 (ieval q179 q190) :); have q245 := (Transfer.Prog.models_push _ (fun ρ =>
                           Type) q92 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q191.stage) (@Transfer.tr_std q191.stage Type World) :); have q246 := (Transfer.Prog.models_push _ (fun ρ => Type) q92 _ (fixed ℝ) _ (fun i =>
                           ℝ) q245 (@Transfer.tr_std q191.stage Type ℝ) :); have q247 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q246 :); have q248 := (Transfer.Prog.models_push _ (fun ρ => Type) q92 _ Read _ (fun i =>
                           World → ℝ) (@Transfer.Prog.models_empty q191.stage) q247 :); have q249 := (Transfer.Prog.models_push _ (fun ρ => Type) q92 _ (fixed Prop) _ (fun i => Prop) q248 (@Transfer.tr_std q191.stage Type Prop) :);
                           have q307 := (fun (q250 : Obj.El q172) (q251 : Reidx q191.stage) (q252 : (i : ShelfModel.Sample) → q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run (q251.run i))))))))))
                           (q155 (q161.run (q181.run (q191.run (q251.run i)))))) (q253 : Rep q251.stage q250 q252) => have q254 := (@ieval._proof_1 q90 Menu m (IsInternal.pair hD q153 q250) :); have q255 := (Transfer.Prog.models_push _
                           (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run (q251.run i))))))))))))
                           (@Transfer.Prog.models_empty q251.stage) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q164 q181) q191) q251) :); have q256 := (@Transfer.tr_std q251.stage (Type (v + 1)) (Type v) :);
                           have q268 := (fun (q257 : Obj.El I) (q258 : Reidx q251.stage) (q259 : (i : ShelfModel.Sample) → q2 (q8.run (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run (q251.run
                           (q258.run i))))))))))))) (q260 : Rep q258.stage q257 q259) => have q261 := (Rep.reidx (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q164 q181) q191) q251) q258 :);
                           have q262 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run
                           (q251.run (q258.run i))))))))))))) (@Transfer.Prog.models_empty q258.stage) q261 :); have q263 := (@Transfer.tr_std q258.stage (Type (v + 1)) (Type v) :); have q264 := (Transfer.Prog.models_push _ (fun ρ => Type
                           (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q5 _ (fun i => Type v) q262 q263 :); have q265 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ D _ (fun i => q9 (q47.run (q69.run (q101.run (q138.run
                           (q150.run (q154.run (q161.run (q181.run (q191.run (q251.run (q258.run i)))))))))))) q264 (@Rep.reidx _ q11 _ D _ (@Rep.reidx _ q11 _ D _ (@Rep.reidx _ q11 _ D _ (Rep.reidx
                           (Rep.reidx q168 q161) q181) q191) q251) q258) :); have q266 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q257 _ q259 q265 q260 :); (Transfer.Prog.rep_read _ _ _ _ _
                           (@ieval._proof_1 I q5 D q257) _ q266 :) :); have q269 := (opack_rep _ _ (ieval D) _ _ (fun i x => q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run (q251.run i)))))))))) x)
                           (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q164 q181) q191) q251) q256 q268 :); have q270 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q65 _ (opack (ieval D)) _ (fun i x => q9
                           (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run (q251.run i)))))))))) x) q255 q269 :); have q271 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q270 :);
                           have q272 := (Transfer.Prog.models_push _ (fun ρ => Type (max u v)) (GermKit.U.standard (Type (max u v))) _ q90 _ (fun i => (x : q2 (q8.run (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run
                           (q181.run (q191.run (q251.run i)))))))))))) × q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run (q251.run i)))))))))) x) (@Transfer.Prog.models_empty q251.stage) q271 :);
                           have q273 := (Transfer.Prog.models_push _ (fun ρ => Type) q92 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q251.stage) (@Transfer.tr_std q251.stage Type World) :);
                           have q274 := (Transfer.Prog.models_push _ (fun ρ => Type) q92 _ (fixed ℝ) _ (fun i => ℝ) q273 (@Transfer.tr_std q251.stage Type ℝ) :); have q275 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q274 :);
                           have q276 := (Transfer.Prog.models_push _ (fun ρ => Type) q92 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q251.stage) q275 :); have q277 := (Transfer.Prog.models_push _ (fun ρ => Type) q92 _
                           (fixed Prop) _ (fun i => Prop) q276 (@Transfer.tr_std q251.stage Type Prop) :); have q278 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q277 :); have q279 := (Transfer.Prog.models_push _ (fun ρ =>
                           Type) q92 _ Menu _ (fun i => (World → ℝ) → Prop) q272 q278 :); have q281 := (Rep.reidx (Rep.reidx (Rep.reidx q280 q181) q191) q251 :); have q282 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
                           (Arr q90 Menu) _ m _ (fun i => q102 (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run (q251.run i)))))))) q279 q281 :); let q285 := (itransport q172 q283 q284 q250 :); have q286 := (opack_rep _ _
                           (fun i => ieval D i) _ _ (fun i x => q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run (q251.run i)))))))))) x) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _
                           (@Rep.reidx _ _ _ I _ q164 q181) q191) q251) q256 q268 :); have q287 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q65 _ q118 _ (fun i x => q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run
                           (q161.run (q181.run (q191.run (q251.run i)))))))))) x) q255 q286 :); have q288 := (Rep.reidx (@Rep.reidx _ I _ q153 _ (@Rep.reidx _ I _ q153 _ (@Rep.reidx _ I _ q153 q155 q156 q161) q181) q191) q251 :);
                           have q289 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q153 _ (fun i => q155 (q161.run (q181.run (q191.run (q251.run i))))) q287 q288 :); have q292 := (fun (q290 : ShelfModel.Sample) => q139 (q150.run
                           (q154.run (q161.run (q181.run (q191.run (q251.run q290)))))) (q155 (q161.run (q181.run (q191.run (q251.run q290))))) :); have q293 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type
                           (v + 1))) _ q5 _ (fun i => Type v) q255 q256 :); have q294 := (Rep.reidx (@Rep.reidx _ q11 _ D _ (Rep.reidx (Rep.reidx q168 q161) q181) q191) q251 :); have q295 := (Transfer.Prog.models_push _ (fun ρ =>
                           ρ.1.2 → ρ.2) q11 _ D _ (fun i => q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run (q251.run i))))))))))) q293 q294 :); have q296 := (Transfer.Prog.models_push _ (fun ρ =>
                           ρ.1.1.2) I _ q153 _ (fun i => q155 (q161.run (q181.run (q191.run (q251.run i))))) q295 q288 :); have q297 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 D q153) _ q296 :);
                           have q298 := (Transfer.Prog.models_push _ (fun ρ => Type v) q5 _ q172 _ (fun i => q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run (q251.run i)))))))))) (q155 (q161.run
                           (q181.run (q191.run (q251.run i)))))) (@Transfer.Prog.models_empty q251.stage) q297 :); have q299 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed (Type v)) q118 q153) _
                           (@Transfer.Prog.models_push _ _ _ I _ q153 _ _ (@Transfer.Prog.models_push _ _ _ q65 _ q118 _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q255 q256) q286) q288) :); have q300 := (Transfer.Prog.models_push _
                           (fun ρ => Type v) q5 _ q283 _ (fun i => q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run (q251.run i)))))))))) (q155 (q161.run (q181.run (q191.run
                           (q251.run i)))))) q298 q299 :); have q301 := (@Transfer.Prog.models_assumeProof q251.stage ((_ : (_ : PUnit.{1}) × Type v) × Type v) (fun ρ => ρ.1.2 = ρ.2) (q172 = q283) (Transfer.Prog.push
                           ((_ : PUnit.{1}) × Type v) (fun ρ => Type v) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) q5 Transfer.Prog.empty q172) q283) q284 (fun i => ⟨⟨PUnit.unit, q9 (q47.run (q69.run (q101.run (q138.run (q150.run
                           (q154.run (q161.run (q181.run (q191.run (q251.run i)))))))))) (q155 (q161.run (q181.run (q191.run (q251.run i)))))⟩, q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run
                           (q251.run i)))))))))) (q155 (q161.run (q181.run (q191.run (q251.run i)))))⟩) q292 q300 :); have q302 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q172 _ q250 _ q252 q301 q253 :);
                           have q303 := (Transfer.Prog.rep_read _ _ _ _ _ (itransport._proof_2 _ _ q284 q250) _ q302 :); have q304 := (@Transfer.Prog.models_push q251.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ρ.1.2)
                           (fun ρ => ρ.1.2 ρ.2) q283 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Type v) q65
                           (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) q118) q153) q285 (fun i => ⟨⟨⟨PUnit.unit, q2 (q8.run (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run
                           (q161.run (q181.run (q191.run (q251.run i)))))))))))⟩, fun i_1 => q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run (q251.run i)))))))))) i_1⟩, q155 (q161.run (q181.run
                           (q191.run (q251.run i))))⟩) (fun i => cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run (q251.run i)))))))))) (q155 (q161.run
                           (q181.run (q191.run (q251.run i)))))⟩, q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run (q251.run i)))))))))) (q155 (q161.run (q181.run (q191.run (q251.run i)))))⟩, q139
                           (q150.run (q154.run (q161.run (q181.run (q191.run (q251.run i)))))) (q155 (q161.run (q181.run (q191.run (q251.run i)))))⟩, q252 i⟩) (q252 i)) q289 q303 :); have q305 := (Transfer.Prog.rep_read _ _ _ _ _
                           (@ISigma.mk._proof_1 I q118 q153 q285) _ q304 :); have q306 := (@Transfer.Prog.models_push q251.stage ((ρ : (_ : (_ : PUnit.{1}) × Type (max u v)) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q90
                           (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type (max u v)) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q90 Menu) (Transfer.Prog.push ((_ : PUnit.{1}) × Type (max u v)) (fun ρ => Type) q92
                           (Transfer.Prog.push PUnit.{1} (fun ρ => Type (max u v)) (GermKit.U.standard (Type (max u v))) Transfer.Prog.empty q90) Menu) m) (IsInternal.pair hD q153 q250) (fun i => ⟨⟨⟨PUnit.unit, (x : q2 (q8.run (q47.run
                           (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run (q251.run i)))))))))))) × q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run
                           (q251.run i)))))))))) x⟩, (World → ℝ) → Prop⟩, q102 (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run (q251.run i)))))))⟩) (fun i => ⟨q155 (q161.run (q181.run (q191.run (q251.run i)))), cast
                           (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run (q251.run i)))))))))) (q155 (q161.run (q181.run (q191.run (q251.run i)))))⟩, q9
                           (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run (q251.run i)))))))))) (q155 (q161.run (q181.run (q191.run (q251.run i)))))⟩, q139 (q150.run (q154.run (q161.run (q181.run
                           (q191.run (q251.run i)))))) (q155 (q161.run (q181.run (q191.run (q251.run i)))))⟩, q252 i⟩) (q252 i)⟩) q282 q305 :); (Transfer.Prog.rep_read _ _ _ _ _ q254 _ q306 :) :); have q308 := (opack_rep q172 Menu (fun k =>
                           ieval m (IsInternal.pair hD q153 k)) _ _ (fun i k => q102 (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run i)))))) ⟨q155 (q161.run (q181.run (q191.run i))), cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q9
                           (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run i))))))))) (q155 (q161.run (q181.run (q191.run i))))⟩, q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run
                           (q181.run (q191.run i))))))))) (q155 (q161.run (q181.run (q191.run i))))⟩, q139 (q150.run (q154.run (q161.run (q181.run (q191.run i))))) (q155 (q161.run (q181.run (q191.run i))))⟩, k⟩) k⟩) q199
                           (@Transfer.Prog.rep_readType _ _ _ _ _ q249) q307 :); have q309 := (Transfer.Prog.models_push _ (fun ρ => Type) q92 _ Menu _ (fun i => (World → ℝ) → Prop) q200 (@Transfer.Prog.rep_readType _ _ _ _ _ q249) :);
                           have q310 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q172 Menu) _ q242 _ (fun i k => q102 (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run i)))))) ⟨q155 (q161.run (q181.run
                           (q191.run i))), cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run i))))))))) (q155 (q161.run (q181.run (q191.run i))))⟩, q9
                           (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run i))))))))) (q155 (q161.run (q181.run (q191.run i))))⟩, q139 (q150.run (q154.run (q161.run (q181.run (q191.run i))))) (q155
                           (q161.run (q181.run (q191.run i))))⟩, k⟩) k⟩) q309 q308 :); have q311 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q172 _ q190 _ q192 q310 q193 :); have q312 := (Transfer.Prog.rep_read _ _ _ _ _
                           (@ieval._proof_1 q172 Menu q242 q190) _ q311 :); have q313 := (@Transfer.Prog.models_push q191.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Read (fixed Prop)) (Transfer.Prog.push
                           ((_ : PUnit.{1}) × Type) (fun ρ => Type) q92 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q92 Transfer.Prog.empty Read) (fixed Prop)) q243 (fun i => ⟨⟨PUnit.unit, World → ℝ⟩, Prop⟩) (fun i => q102 (q138.run
                           (q150.run (q154.run (q161.run (q181.run (q191.run i)))))) ⟨q155 (q161.run (q181.run (q191.run i))), cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run
                           (q181.run (q191.run i))))))))) (q155 (q161.run (q181.run (q191.run i))))⟩, q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run i))))))))) (q155 (q161.run (q181.run
                           (q191.run i))))⟩, q139 (q150.run (q154.run (q161.run (q181.run (q191.run i))))) (q155 (q161.run (q181.run (q191.run i))))⟩, q192 i⟩) (q192 i)⟩) q249 q312 :); have q314 := (Transfer.Prog.rep_read _ _ _ _ _
                           (@ieval._proof_1 q172 Read q179 q190) _ (@Transfer.Prog.models_push _ _ _ q172 _ q190 _ q192 (@Transfer.Prog.models_push _ _ _ q180 _ q179 _ _ (@Transfer.Prog.models_push _ _ _ q92 _ _ _ _ q200 q247)
                           (@Rep.reidx _ q180 _ q179 q182 q183 q191)) q193) :); have q315 := (@Transfer.Prog.models_push q191.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) Read (Transfer.Prog.push
                           ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Read (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q92 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                           Type) q92 Transfer.Prog.empty Read) (fixed Prop)) q243) (ieval q179 q190) (fun i => ⟨⟨⟨PUnit.unit, World → ℝ⟩, Prop⟩, q102 (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run i)))))) ⟨q155 (q161.run
                           (q181.run (q191.run i))), cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run i))))))))) (q155 (q161.run (q181.run
                           (q191.run i))))⟩, q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run i))))))))) (q155 (q161.run (q181.run (q191.run i))))⟩, q139 (q150.run (q154.run (q161.run (q181.run
                           (q191.run i))))) (q155 (q161.run (q181.run (q191.run i))))⟩, q192 i⟩) (q192 i)⟩⟩) (fun i => q182 (q191.run i) (q192 i)) q313 q314 :); have q316 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _
                           (ieval q243 (ieval q179 q190)) _ (fun i => q102 (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run i)))))) ⟨q155 (q161.run (q181.run (q191.run i))), cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q9 (q47.run
                           (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q191.run i))))))))) (q155 (q161.run (q181.run (q191.run i))))⟩, q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run
                           (q181.run (q191.run i))))))))) (q155 (q161.run (q181.run (q191.run i))))⟩, q139 (q150.run (q154.run (q161.run (q181.run (q191.run i))))) (q155 (q161.run (q181.run (q191.run i))))⟩, q192 i⟩) (q192 i)⟩ (q182
                           (q191.run i) (q192 i))) (@Transfer.Prog.models_empty q191.stage) (Transfer.Prog.rep_read _ _ _ _ _ q244 _ q315) :); have q317 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q316 :); (Transfer.tr_arrow _
                           (ieval q179 q190 ∈ q243) _ _ q241 q317 :) :); have q320 := (@Transfer.tr_all q181.stage q172 (fun i => q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run i)))))))) (q155 (q161.run
                           (q181.run i)))) (fun i => i ∈ supp q201 → ieval q179 i ∈ ieval q242 i) (fun i i_1 => i_1 ∈ FMeasure.supp (cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, FMeasure (q9 (q47.run (q69.run (q101.run (q138.run (q150.run
                           (q154.run (q161.run (q181.run i)))))))) (q155 (q161.run (q181.run i))))⟩, FMeasure (q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run i)))))))) (q155 (q161.run (q181.run i))))⟩, q48
                           (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run i))))))) (q155 (q161.run (q181.run i)))⟩, q70 (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run i)))))) (q155 (q161.run
                           (q181.run i)))⟩) (q70 (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run i)))))) (q155 (q161.run (q181.run i))))) → q102 (q138.run (q150.run (q154.run (q161.run (q181.run i))))) ⟨q155 (q161.run
                           (q181.run i)), cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run i)))))))) (q155 (q161.run (q181.run i)))⟩, q9 (q47.run (q69.run (q101.run
                           (q138.run (q150.run (q154.run (q161.run (q181.run i)))))))) (q155 (q161.run (q181.run i)))⟩, q139 (q150.run (q154.run (q161.run (q181.run i)))) (q155 (q161.run (q181.run i)))⟩, i_1⟩) i_1⟩
                           (q182 i i_1)) q189 q319 :); have q323 := (fun (q321 : ShelfModel.Sample) => q48 (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run q321))))))) (q155 (q161.run (q181.run q321))) :);
                           have q336 := (fun (q324 : Obj.El I) (q325 : Reidx q181.stage) (q326 : (i : ShelfModel.Sample) → q2 (q8.run (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q325.run i)))))))))))
                           (q327 : Rep q325.stage q324 q326) => have q328 := (@Transfer.tr_std q325.stage (Type (v + 1)) (Type v) :); have q329 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i =>
                           q2 (q8.run (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q325.run i))))))))))) (@Transfer.Prog.models_empty q325.stage) (@Rep.reidx _ _ _ I _
                           (@Rep.reidx _ _ _ I _ q164 q181) q325) :); have q330 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q5 _ (fun i => Type v) q329 q328 :);
                           have q331 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ D _ (fun i => q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run (q325.run i)))))))))) q330
                           (@Rep.reidx _ q11 _ D _ (Rep.reidx (Rep.reidx q168 q161) q181) q325) :); have q332 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q324 _ q326 q331 q327 :); have q333 := (Transfer.Prog.rep_read _ _ _ _ _
                           (@ieval._proof_1 I q5 D q324) _ q332 :); have q334 := (Transfer.Prog.models_push _ (fun ρ => Type v) q5 _ (ieval D q324) _ (fun i => q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run
                           (q325.run i))))))))) (q326 i)) (@Transfer.Prog.models_empty q325.stage) q333 :); (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q334 :) :); have q337 := (opack_rep _ _ (fun i => HMeasure
                           (ieval D i)) _ _ (fun i i_1 => FMeasure (q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run i)))))))) i_1)) (@Rep.reidx _ _ _ I _ q164 q181) q184 q336 :);
                           have q338 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ q18 _ (fun i i_1 => FMeasure (q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run i)))))))) i_1)) q186 q337 :);
                           have q339 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q153 _ (fun i => q155 (q161.run (q181.run i))) q338 (@Rep.reidx _ I _ q153 _ (@Rep.reidx _ I _ q153 q155 q156 q161) q181) :);
                           have q340 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 q18 q153) _ q339 :); have q341 := (Transfer.Prog.models_push _ (fun ρ => Type v) q5 _ q223 _ (fun i => FMeasure (q9 (q47.run (q69.run (q101.run
                           (q138.run (q150.run (q154.run (q161.run (q181.run i)))))))) (q155 (q161.run (q181.run i))))) (@Transfer.Prog.models_empty q181.stage) q340 :); have q342 := (Transfer.Prog.models_push _ (fun ρ =>
                           Type v) q5 _ q172 _ (fun i => q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run i)))))))) (q155 (q161.run (q181.run i)))) (@Transfer.Prog.models_empty q181.stage) q189 :);
                           have q343 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q342 :); have q344 := (Transfer.Prog.models_push _ (fun ρ => Type v) q5 _ q225 _ (fun i => FMeasure (q9 (q47.run (q69.run (q101.run (q138.run
                           (q150.run (q154.run (q161.run (q181.run i)))))))) (q155 (q161.run (q181.run i))))) q341 q343 :); have q345 := (@Transfer.Prog.models_assumeProof q181.stage ((_ : (_ : PUnit.{1}) × Type v) × Type v) (fun ρ =>
                           ρ.1.2 = ρ.2) (q223 = q225) q227 q235 (fun i => ⟨⟨PUnit.unit, FMeasure (q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run i)))))))) (q155 (q161.run (q181.run i))))⟩, FMeasure (q9
                           (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run i)))))))) (q155 (q161.run (q181.run i))))⟩) q323 q344 :); have q346 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q65 _ q66 _
                           (fun i i_1 => FMeasure (q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run i)))))))) i_1)) q185 (@opack_rep _ I _ _ _ _ _ (@Rep.reidx _ _ _ I _ q164 q181) q184 q336) :);
                           have q347 := (Transfer.Prog.models_push _ (fun ρ => (x : ρ.1.2) → ρ.2 x) (DArr q66) _ c _ (fun i => q70 (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run i))))))) q346 (Rep.reidx
                           (Rep.reidx q230 q161) q181) :); have q348 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q153 _ (fun i => q155 (q161.run (q181.run i))) q347 (@Rep.reidx _ I _ q153 _
                           (@Rep.reidx _ I _ q153 q155 q156 q161) q181) :); have q349 := (Transfer.Prog.rep_read _ _ _ _ _ (@deval._proof_1 I q66 c q153) _ q348 :); have q350 := (@Transfer.Prog.models_push q181.stage
                           ({ ρ : (_ : (_ : PUnit.{1}) × Type v) × Type v // ρ.1.2 = ρ.2 }) (fun ρ => ρ.1.1.2) q223 (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Type v) × Type v) (fun ρ => ρ.1.2 = ρ.2) (q223 = q225) q227 q235)
                           (deval c q153) (fun i => ⟨⟨⟨PUnit.unit, FMeasure (q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run i)))))))) (q155 (q161.run (q181.run i))))⟩, FMeasure (q9 (q47.run (q69.run
                           (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run i)))))))) (q155 (q161.run (q181.run i))))⟩, q48 (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run i))))))) (q155 (q161.run
                           (q181.run i)))⟩) (fun i => q70 (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run i)))))) (q155 (q161.run (q181.run i)))) q345 q349 :); have q351 := (@Transfer.Prog.models_push q181.stage
                           ((_ : PUnit.{1}) × Type v) (fun ρ => FMeasure ρ.2) q225 (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) q5 Transfer.Prog.empty q172) q201 (fun i => ⟨PUnit.unit, q9 (q47.run (q69.run (q101.run (q138.run (q150.run
                           (q154.run (q161.run (q181.run i)))))))) (q155 (q161.run (q181.run i)))⟩) (fun i => cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, FMeasure (q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run
                           (q181.run i)))))))) (q155 (q161.run (q181.run i))))⟩, FMeasure (q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run i)))))))) (q155 (q161.run (q181.run i))))⟩, q48 (q69.run (q101.run
                           (q138.run (q150.run (q154.run (q161.run (q181.run i))))))) (q155 (q161.run (q181.run i)))⟩, q70 (q101.run (q138.run (q150.run (q154.run (q161.run (q181.run i)))))) (q155 (q161.run (q181.run i)))⟩) (q70 (q101.run
                           (q138.run (q150.run (q154.run (q161.run (q181.run i)))))) (q155 (q161.run (q181.run i))))) q342 (Transfer.Prog.rep_read _ _ _ _ _ q202 _ q350) :); have q352 := (Transfer.Prog.models_push _ (fun ρ =>
                           ρ.1.2 → World → ℝ) q180 _ q179 _ q182 q351 q183 :); have q353 := (Transfer.Prog.rep_read _ _ _ _ _ (@blend._proof_1 q172 q201 q179) _ q352 :); have q354 := (Transfer.tr_eq _ _ (blend q201 q179) _ _ _ q353
                           (Rep.reidx q163 q181) :); (Transfer.tr_and _ _ _ _ q320 q354 :) :); have q356 := (@Transfer.tr_ex q161.stage q180 (fun i => q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run i))))))) (q155
                           (q161.run i)) → World → ℝ) (fun r => (∀ i ∈ supp q201, ieval r i ∈ ieval q242 i) ∧ blend q201 r = q160) (fun i r => (∀ i_1 ∈ FMeasure.supp (cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, FMeasure (q9 (q47.run (q69.run
                           (q101.run (q138.run (q150.run (q154.run (q161.run i))))))) (q155 (q161.run i)))⟩, FMeasure (q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run i))))))) (q155 (q161.run i)))⟩, q48 (q69.run
                           (q101.run (q138.run (q150.run (q154.run (q161.run i)))))) (q155 (q161.run i))⟩, q70 (q101.run (q138.run (q150.run (q154.run (q161.run i))))) (q155 (q161.run i))⟩) (q70 (q101.run (q138.run (q150.run (q154.run
                           (q161.run i))))) (q155 (q161.run i)))), q102 (q138.run (q150.run (q154.run (q161.run i)))) ⟨q155 (q161.run i), cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run
                           (q161.run i))))))) (q155 (q161.run i))⟩, q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run i))))))) (q155 (q161.run i))⟩, q139 (q150.run (q154.run (q161.run i))) (q155
                           (q161.run i))⟩, i_1⟩) i_1⟩ (r i_1)) ∧ (fun w => (cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, FMeasure (q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run i))))))) (q155 (q161.run i)))⟩, FMeasure
                           (q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run i))))))) (q155 (q161.run i)))⟩, q48 (q69.run (q101.run (q138.run (q150.run (q154.run (q161.run i)))))) (q155 (q161.run i))⟩, q70 (q101.run
                           (q138.run (q150.run (q154.run (q161.run i))))) (q155 (q161.run i))⟩) (q70 (q101.run (q138.run (q150.run (q154.run (q161.run i))))) (q155 (q161.run i)))).eval fun i => r i w) = q162 i) q178 q355 :);
                           (Transfer.rep_truthData _ _ q356 :) :); have q358 := (opack_rep Read _ (fun s => truthData (∃ r, (∀ i ∈ supp q201, ieval r i ∈ ieval q242 i) ∧ blend q201 r = s)) _ _ (fun (i : ShelfModel.Sample) (s : World → ℝ) =>
                           ∃ (r : q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run i)))))) (q155 i) → World → ℝ), (∀ i_1 ∈ FMeasure.supp (cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, FMeasure (q9 (q47.run (q69.run (q101.run
                           (q138.run (q150.run (q154.run i)))))) (q155 i))⟩, FMeasure (q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run i)))))) (q155 i))⟩, q48 (q69.run (q101.run (q138.run (q150.run (q154.run i)))))
                           (q155 i)⟩, q70 (q101.run (q138.run (q150.run (q154.run i)))) (q155 i)⟩) (q70 (q101.run (q138.run (q150.run (q154.run i)))) (q155 i))), q102 (q138.run (q150.run (q154.run i))) ⟨q155 i, cast (itransport._proof_1
                           ⟨⟨⟨⟨PUnit.unit, q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run i)))))) (q155 i)⟩, q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run i)))))) (q155 i)⟩, q139 (q150.run (q154.run i))
                           (q155 i)⟩, i_1⟩) i_1⟩ (r i_1)) ∧ (fun (w : World) => (cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, FMeasure (q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run i)))))) (q155 i))⟩, FMeasure (q9 (q47.run
                           (q69.run (q101.run (q138.run (q150.run (q154.run i)))))) (q155 i))⟩, q48 (q69.run (q101.run (q138.run (q150.run (q154.run i))))) (q155 i)⟩, q70 (q101.run (q138.run (q150.run (q154.run i)))) (q155 i)⟩) (q70
                           (q101.run (q138.run (q150.run (q154.run i)))) (q155 i))).eval fun (i : q9 (q47.run (q69.run (q101.run (q138.run (q150.run (q154.run i)))))) (q155 i)) => r i w) = s) q159
                           (@Transfer.tr_std q154.stage Type Prop) q357 :); have q359 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q47.run (q69.run (q101.run (q138.run (q150.run
                           (q154.run i)))))))) (@Transfer.Prog.models_empty q154.stage) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q106 q138) q150) q154) :); have q360 := (Transfer.Prog.models_push _ (fun ρ =>
                           Type) q92 _ Menu _ (fun i => (World → ℝ) → Prop) q359 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q92 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q92 _ _ _ _
                           (@Transfer.Prog.models_empty q154.stage) q159) (@Transfer.tr_std q154.stage Type Prop))) :); have q361 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I Menu) _ q149 _ (fun i => q151 (q154.run i)) q360
                           (@Rep.reidx _ _ _ q149 q151 q152 q154) :); have q362 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q153 _ q155 q361 q156 :); have q363 := (Transfer.Prog.rep_read _ _ _ _ _
                           (@ieval._proof_1 I Menu q149 q153) _ q362 :); (Transfer.tr_eq _ _ (mix q201 q242) (ieval q149 q153) _ _ q358 q363 :) :); (@Transfer.tr_all q150.stage I (fun i => q2 (q8.run (q47.run (q69.run (q101.run (q138.run
                           (q150.run i))))))) (fun i => mix (IsInternal.sec u c i) (opack fun k => ieval m (IsInternal.pair hD i k)) = ieval q149 i) (fun (i : ShelfModel.Sample) (i_1 : q2 (q8.run (q47.run (q69.run (q101.run (q138.run
                           (q150.run i))))))) => (fun (s : World → ℝ) => ∃ (r : q9 (q47.run (q69.run (q101.run (q138.run (q150.run i))))) i_1 → World → ℝ), (∀ i_2 ∈ FMeasure.supp (cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, FMeasure (q9
                           (q47.run (q69.run (q101.run (q138.run (q150.run i))))) i_1)⟩, FMeasure (q9 (q47.run (q69.run (q101.run (q138.run (q150.run i))))) i_1)⟩, q48 (q69.run (q101.run (q138.run (q150.run i)))) i_1⟩, q70 (q101.run
                           (q138.run (q150.run i))) i_1⟩) (q70 (q101.run (q138.run (q150.run i))) i_1)), q102 (q138.run (q150.run i)) ⟨i_1, cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q9 (q47.run (q69.run (q101.run (q138.run
                           (q150.run i))))) i_1⟩, q9 (q47.run (q69.run (q101.run (q138.run (q150.run i))))) i_1⟩, q139 (q150.run i) i_1⟩, i_2⟩) i_2⟩ (r i_2)) ∧ (fun (w : World) => (cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, FMeasure (q9
                           (q47.run (q69.run (q101.run (q138.run (q150.run i))))) i_1)⟩, FMeasure (q9 (q47.run (q69.run (q101.run (q138.run (q150.run i))))) i_1)⟩, q48 (q69.run (q101.run (q138.run (q150.run i)))) i_1⟩, q70 (q101.run
                           (q138.run (q150.run i))) i_1⟩) (q70 (q101.run (q138.run (q150.run i))) i_1)).eval fun (i : q9 (q47.run (q69.run (q101.run (q138.run (q150.run i))))) i_1) => r i w) = s) = q151 i i_1) (@Rep.reidx _ _ _ I _
                           (@Rep.reidx _ _ _ I _ q106 q138) q150) q365 :) :); have q368 := (Transfer.tr_ex (Arr I Menu) _ (fun g => ∀ (i : Obj.El I), mix (IsInternal.sec u c i) (opack fun k => ieval m (IsInternal.pair hD i k)) = ieval g i)
                           (fun (i : ShelfModel.Sample) (g : q2 (q8.run (q47.run (q69.run (q101.run (q138.run i))))) → (World → ℝ) → Prop) => ∀ (i_1 : q2 (q8.run (q47.run (q69.run (q101.run (q138.run i)))))), (fun (s : World → ℝ) =>
                           ∃ (r : q9 (q47.run (q69.run (q101.run (q138.run i)))) i_1 → World → ℝ), (∀ i_2 ∈ FMeasure.supp (cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, FMeasure (q9 (q47.run (q69.run (q101.run (q138.run i)))) i_1)⟩, FMeasure
                           (q9 (q47.run (q69.run (q101.run (q138.run i)))) i_1)⟩, q48 (q69.run (q101.run (q138.run i))) i_1⟩, q70 (q101.run (q138.run i)) i_1⟩) (q70 (q101.run (q138.run i)) i_1)), q102 (q138.run i) ⟨i_1, cast
                           (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q9 (q47.run (q69.run (q101.run (q138.run i)))) i_1⟩, q9 (q47.run (q69.run (q101.run (q138.run i)))) i_1⟩, q139 i i_1⟩, i_2⟩) i_2⟩ (r i_2)) ∧ (fun (w : World) => (cast
                           (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, FMeasure (q9 (q47.run (q69.run (q101.run (q138.run i)))) i_1)⟩, FMeasure (q9 (q47.run (q69.run (q101.run (q138.run i)))) i_1)⟩, q48 (q69.run (q101.run (q138.run i))) i_1⟩, q70
                           (q101.run (q138.run i)) i_1⟩) (q70 (q101.run (q138.run i)) i_1)).eval fun (i : q9 (q47.run (q69.run (q101.run (q138.run i)))) i_1) => r i w) = s) = g i_1) q148 q367 :); have q371 := (fun
                           (q369 : ShelfModel.Sample) => @AutoInt.solve (q2 (q8.run (q47.run (q69.run (q101.run (q138.run q369)))))) ((World → ℝ) → Prop) (fun (i : q2 (q8.run (q47.run (q69.run (q101.run (q138.run q369))))))
                           (s : World → ℝ) => ∃ (r : q9 (q47.run (q69.run (q101.run (q138.run q369)))) i → World → ℝ), (∀ i_1 ∈ FMeasure.supp (cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, FMeasure (q9 (q47.run (q69.run (q101.run
                           (q138.run q369)))) i)⟩, FMeasure (q9 (q47.run (q69.run (q101.run (q138.run q369)))) i)⟩, q48 (q69.run (q101.run (q138.run q369))) i⟩, q70 (q101.run (q138.run q369)) i⟩) (q70 (q101.run (q138.run q369)) i)), q102
                           (q138.run q369) ⟨i, cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q9 (q47.run (q69.run (q101.run (q138.run q369)))) i⟩, q9 (q47.run (q69.run (q101.run (q138.run q369)))) i⟩, q139 q369 i⟩, i_1⟩) i_1⟩ (r i_1)) ∧ (fun
                           (w : World) => (cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, FMeasure (q9 (q47.run (q69.run (q101.run (q138.run q369)))) i)⟩, FMeasure (q9 (q47.run (q69.run (q101.run (q138.run q369)))) i)⟩, q48 (q69.run (q101.run
                           (q138.run q369))) i⟩, q70 (q101.run (q138.run q369)) i⟩) (q70 (q101.run (q138.run q369)) i)).eval fun (i : q9 (q47.run (q69.run (q101.run (q138.run q369)))) i) => r i w) = s) :); (Transfer.doneBase q138.stage _
                           (Transfer.finish _ _ q368 q371) :) :); (Transfer.dischargeProof _ _ _ q105 _ q137 q373 :) :); (Transfer.discharge _ _ (Arr q90 Menu) _ _ q100 q374 :) :); (Transfer.discharge _ _ (ISections fun i => HMeasure
                           (ieval D i)) _ _ q68 q376 :) :); (Transfer.dischargeProof _ _ _ q13 _ q46 q378 :) :); (Transfer.discharge _ _ q11 _ _ q7 q379 :) :);
                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q380 :)
                         exact AutoInt.of_spec (Transfer.doneClose _ _ q382))) S (fun i => mix (u.sec c i) (opack (fun k => m (hD.pair i k))))
    (fun i => offers_mix _ (fun k _ => ?_))
  have e : opack (fun j => m (hD.pair i j)) k = m (hD.pair i k) := by (suffices q0 : ∀ {I : Type u} (D : I → Type v) (i : I) (m : (x : I) × D x → (World → ℝ) → Prop) (capture : D i = (fun i => D i) i) (k : D i), (fun j => m ⟨i, cast
                                                                         (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, D i⟩, (fun i => D i) i⟩, capture⟩, j⟩) j⟩) k = m ⟨i, cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, D i⟩, (fun i =>
                                                                         D i) i⟩, capture⟩, k⟩) k⟩ from (by
                                                                          set_option backward.isDefEq.respectTransparency false in
                                                                          have q41 := @ieval._proof_1 I (GermKit.U.standard (Type v)) D i
                                                                          have q47 := @ieval._proof_1 I (fixed (Type v)) (opack fun i => ieval D i) i
                                                                          have q76 := @ieval._proof_1 (ieval D i) Menu (opack fun j => ieval m (IsInternal.pair hD i j)) k
                                                                          have q121 := IsInternal.pair._proof_1 hD i
                                                                          have q143 := @ieval._proof_1 (Extend (ieval D)) Menu m (IsInternal.pair hD i k)
                                                                          have q161 := @ISigma.mk._proof_1 I (opack fun i => ieval D i) i (itransport (ieval D i) (ieval (opack fun i => ieval D i) i) q121 k)
                                                                          have q194 := fun (q1 : ShelfModel.Stage) => have q192 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _
                                                                            (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1))
                                                                            (GermKit.U.standard (Type (v + 1))) _ (GermKit.U.standard (Type v)) _ (fun i => Type v) q4 (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) :);
                                                                            have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q190 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → Type v)
                                                                            (q9 : Rep q7.stage D q8) => have q188 := (fun (q10 : Reidx q7.stage) (q11 : (i : ShelfModel.Sample) → q2 (q7.run (q10.run i))) (q12 : Rep q10.stage i q11) =>
                                                                            have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q7.run (q10.run i)))
                                                                            (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q7) q10) :); have q14 := (@Transfer.tr_std q10.stage (Type (v + 1)) (Type v) :); have q25 := (fun
                                                                            (q15 : Obj.El I) (q16 : Reidx q10.stage) (q17 : (i : ShelfModel.Sample) → q2 (q7.run (q10.run (q16.run i)))) (q18 : Rep q16.stage q15 q17) =>
                                                                            have q19 := (@ieval._proof_1 I (GermKit.U.standard (Type v)) D q15 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
                                                                            (Type u)) _ I _ (fun i => q2 (q7.run (q10.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q10) q16) :);
                                                                            have q21 := (@Transfer.tr_std q16.stage (Type (v + 1)) (Type v) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type
                                                                            (v + 1))) _ (GermKit.U.standard (Type v)) _ (fun i => Type v) q20 q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (GermKit.U.standard
                                                                            (Type v))) _ D _ (fun i => q8 (q10.run (q16.run i))) q22 (Rep.reidx (Rep.reidx q9 q10) q16) :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                            ρ.1.1.2) I _ q15 _ q17 q23 q18 :); (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q24 :) :); have q26 := (opack_rep _ _ (ieval D) _ _ (fun i x => q8 (q10.run i) x)
                                                                            (Rep.reidx (Rep.reidx q3 q7) q10) q14 q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v))) _ (opack (ieval D)) _
                                                                            (fun i x => q8 (q10.run i) x) q13 q26 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _
                                                                            (fun ρ => Type (max u v)) (GermKit.U.standard (Type (max u v))) _ (Extend (ieval D)) _ (fun i => (x : q2 (q7.run (q10.run i))) × q8 (q10.run i) x)
                                                                            (@Transfer.Prog.models_empty q10.stage) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World)
                                                                            (@Transfer.Prog.models_empty q10.stage) (@Transfer.tr_std q10.stage Type World) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                            (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q30 (@Transfer.tr_std q10.stage Type ℝ) :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                            ρ.1.2 → ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Read _ (fun i => World → ℝ)
                                                                            (@Transfer.Prog.models_empty q10.stage) q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i =>
                                                                            Prop) q33 (@Transfer.tr_std q10.stage Type Prop) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q34 :);
                                                                            have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Menu _ (fun i => (World → ℝ) → Prop) q29 q35 :);
                                                                            have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :); have q186 := (fun (q38 : Reidx q10.stage) (q39 : (i : ShelfModel.Sample) → (x : q2
                                                                            (q7.run (q10.run (q38.run i)))) × q8 (q10.run (q38.run i)) x → (World → ℝ) → Prop) (q40 : Rep q38.stage m q39) => have q42 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                            Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q7.run (q10.run (q38.run i)))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx
                                                                            (Rep.reidx q3 q7) q10) q38) :); have q43 := (@Transfer.tr_std q38.stage (Type (v + 1)) (Type v) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1))
                                                                            (GermKit.U.standard (Type (v + 1))) _ (GermKit.U.standard (Type v)) _ (fun i => Type v) q42 q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
                                                                            (Arr I (GermKit.U.standard (Type v))) _ D _ (fun i => q8 (q10.run (q38.run i))) q44 (Rep.reidx (Rep.reidx q9 q10) q38) :); have q46 := (Transfer.Prog.models_push _
                                                                            (fun ρ => ρ.1.1.2) I _ i _ (fun i => q11 (q38.run i)) q45 (Rep.reidx q12 q38) :); have q59 := (fun (q48 : Obj.El I) (q49 : Reidx q38.stage)
                                                                            (q50 : (i : ShelfModel.Sample) → q2 (q7.run (q10.run (q38.run (q49.run i))))) (q51 : Rep q49.stage q48 q50) => have q52 := (@ieval._proof_1 I (GermKit.U.standard
                                                                            (Type v)) D q48 :); have q53 := (@Transfer.tr_std q49.stage (Type (v + 1)) (Type v) :); have q54 := (Rep.reidx (Rep.reidx (Rep.reidx
                                                                            (Rep.reidx q3 q7) q10) q38) q49 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q7.run (q10.run
                                                                            (q38.run (q49.run i))))) (@Transfer.Prog.models_empty q49.stage) q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type
                                                                            (v + 1))) _ (GermKit.U.standard (Type v)) _ (fun i => Type v) q55 q53 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (GermKit.U.standard
                                                                            (Type v))) _ D _ (fun i => q8 (q10.run (q38.run (q49.run i)))) q56 (Rep.reidx (Rep.reidx (Rep.reidx q9 q10) q38) q49) :); have q58 := (Transfer.Prog.models_push _
                                                                            (fun ρ => ρ.1.1.2) I _ q48 _ q50 q57 q51 :); (Transfer.Prog.rep_read _ _ _ _ _ q52 _ q58 :) :); have q60 := (opack_rep _ _ (fun i => ieval D i) _ _ (fun i i_1 => q8
                                                                            (q10.run (q38.run i)) i_1) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q10) q38) q43 q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1))
                                                                            (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ (fun i => Type v) q42 q43 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed
                                                                            (Type v))) _ (opack fun i => ieval D i) _ (fun i i_1 => q8 (q10.run (q38.run i)) i_1) q61 q60 :); have q63 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                            ρ.1.1.2) I _ i _ (fun i => q11 (q38.run i)) q62 (Rep.reidx q12 q38) :); have q64 := (Transfer.tr_eq _ _ (ieval D i) (ieval (opack fun i => ieval D i) i) _ _
                                                                            (Transfer.Prog.rep_read _ _ _ _ _ q41 _ q46) (Transfer.Prog.rep_read _ _ _ _ _ q47 _ q63) :); have q184 := (fun (q65 : Reidx q38.stage)
                                                                            (q66 : ∀ (i : ShelfModel.Sample), q8 (q10.run (q38.run (q65.run i))) (q11 (q38.run (q65.run i))) = q8 (q10.run (q38.run (q65.run i))) (q11 (q38.run
                                                                            (q65.run i)))) => have q67 := (@Transfer.tr_std q65.stage (Type (v + 1)) (Type v) :); have q68 := (Rep.reidx (Rep.reidx (Rep.reidx
                                                                            (Rep.reidx q3 q7) q10) q38) q65 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q7.run (q10.run
                                                                            (q38.run (q65.run i))))) (@Transfer.Prog.models_empty q65.stage) q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type
                                                                            (v + 1))) _ (GermKit.U.standard (Type v)) _ (fun i => Type v) q69 q67 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (GermKit.U.standard
                                                                            (Type v))) _ D _ (fun i => q8 (q10.run (q38.run (q65.run i)))) q70 (Rep.reidx (Rep.reidx (Rep.reidx q9 q10) q38) q65) :); have q72 := (Transfer.Prog.models_push _
                                                                            (fun ρ => ρ.1.1.2) I _ i _ (fun i => q11 (q38.run (q65.run i))) q71 (Rep.reidx (Rep.reidx q12 q38) q65) :); have q182 := (fun (q73 : Reidx q65.stage)
                                                                            (q74 : (i : ShelfModel.Sample) → q8 (q10.run (q38.run (q65.run (q73.run i)))) (q11 (q38.run (q65.run (q73.run i))))) (q75 : Rep q73.stage k q74) =>
                                                                            have q77 := (@Transfer.tr_std q73.stage (Type (v + 1)) (Type v) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _
                                                                            (fun i => q2 (q7.run (q10.run (q38.run (q65.run (q73.run i)))))) (@Transfer.Prog.models_empty q73.stage) (@Rep.reidx _ _ _ I _ q68 q73) :);
                                                                            have q79 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (GermKit.U.standard (Type v)) _ (fun i => Type v) q78 q77 :);
                                                                            have q80 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q9 q10) q38) q65) q73 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I
                                                                            (GermKit.U.standard (Type v))) _ D _ (fun i => q8 (q10.run (q38.run (q65.run (q73.run i))))) q79 q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                            ρ.1.1.2) I _ i _ (fun i => q11 (q38.run (q65.run (q73.run i)))) q81 (@Rep.reidx _ I _ i _ (Rep.reidx (Rep.reidx q12 q38) q65) q73) :);
                                                                            have q83 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ (ieval D i) _ (fun i => q8 (q10.run (q38.run (q65.run (q73.run i)))) (q11
                                                                            (q38.run (q65.run (q73.run i))))) (@Transfer.Prog.models_empty q73.stage) (Transfer.Prog.rep_read _ _ _ _ _ q41 _ q82) :); have q84 := (Transfer.Prog.models_push _
                                                                            (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q73.stage) (@Transfer.tr_std q73.stage Type World) :);
                                                                            have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q84 (@Transfer.tr_std q73.stage Type ℝ) :);
                                                                            have q86 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                            (GermKit.U.standard Type) _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q73.stage) q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                            (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q87 (@Transfer.tr_std q73.stage Type Prop) :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                            ρ.1.2 → ρ.2) _ _ q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Menu _ (fun i => (World → ℝ) → Prop) q83 q89 :);
                                                                            have q139 := (fun (q91 : Obj.El (ieval D i)) (q92 : Reidx q73.stage) (q93 : (i : ShelfModel.Sample) → q8 (q10.run (q38.run (q65.run (q73.run (q92.run i))))) (q11
                                                                            (q38.run (q65.run (q73.run (q92.run i)))))) (q94 : Rep q92.stage q91 q93) => have q95 := (@ieval._proof_1 (Extend (ieval D)) Menu m (IsInternal.pair hD i q91) :);
                                                                            have q96 := (@Transfer.tr_std q92.stage (Type (v + 1)) (Type v) :); have q107 := (fun (q97 : Obj.El I) (q98 : Reidx q92.stage) (q99 : (i : ShelfModel.Sample) → q2
                                                                            (q7.run (q10.run (q38.run (q65.run (q73.run (q92.run (q98.run i)))))))) (q100 : Rep q98.stage q97 q99) => have q101 := (@ieval._proof_1 I (GermKit.U.standard
                                                                            (Type v)) D q97 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q7.run (q10.run (q38.run (q65.run
                                                                            (q73.run (q92.run (q98.run i)))))))) (@Transfer.Prog.models_empty q98.stage) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _
                                                                            (@Rep.reidx _ _ _ I _ q68 q73) q92) q98) :); have q103 := (@Transfer.tr_std q98.stage (Type (v + 1)) (Type v) :); have q104 := (Transfer.Prog.models_push _
                                                                            (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (GermKit.U.standard (Type v)) _ (fun i => Type v) q102 q103 :);
                                                                            have q105 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (GermKit.U.standard (Type v))) _ D _ (fun i => q8 (q10.run (q38.run (q65.run (q73.run
                                                                            (q92.run (q98.run i))))))) q104 (@Rep.reidx _ _ _ D _ (@Rep.reidx _ _ _ D _ q80 q92) q98) :); have q106 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                            ρ.1.1.2) I _ q97 _ q99 q105 q100 :); (Transfer.Prog.rep_read _ _ _ _ _ q101 _ q106 :) :); have q108 := (opack_rep _ _ (ieval D) _ _ (fun i x => q8 (q10.run (q38.run
                                                                            (q65.run (q73.run (q92.run i))))) x) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q68 q73) q92) q96 q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                            Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q7.run (q10.run (q38.run (q65.run (q73.run (q92.run i))))))) (@Transfer.Prog.models_empty q92.stage)
                                                                            (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q68 q73) q92) :); have q110 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v))) _ (opack
                                                                            (ieval D)) _ (fun i x => q8 (q10.run (q38.run (q65.run (q73.run (q92.run i))))) x) q109 q108 :); have q111 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                            Sigma ρ.2) _ _ q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Type (max u v)) (GermKit.U.standard (Type (max u v))) _ (Extend (ieval D)) _ (fun i =>
                                                                            (x : q2 (q7.run (q10.run (q38.run (q65.run (q73.run (q92.run i))))))) × q8 (q10.run (q38.run (q65.run (q73.run (q92.run i))))) x)
                                                                            (@Transfer.Prog.models_empty q92.stage) q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World)
                                                                            (@Transfer.Prog.models_empty q92.stage) (@Transfer.tr_std q92.stage Type World) :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                            (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q113 (@Transfer.tr_std q92.stage Type ℝ) :); have q115 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                            ρ.1.2 → ρ.2) _ _ q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Read _ (fun i => World → ℝ)
                                                                            (@Transfer.Prog.models_empty q92.stage) q115 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i =>
                                                                            Prop) q116 (@Transfer.tr_std q92.stage Type Prop) :); have q118 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q117 :);
                                                                            have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Menu _ (fun i => (World → ℝ) → Prop) q112 q118 :);
                                                                            have q120 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (Extend (ieval D)) Menu) _ m _ (fun i => q39 (q65.run (q73.run (q92.run i)))) q119
                                                                            (@Rep.reidx _ _ _ m _ (@Rep.reidx _ _ _ m _ (@Rep.reidx _ _ _ m q39 q40 q65) q73) q92) :); have q122 := (@ISigma.mk._proof_1 I (opack fun i => ieval D i) i
                                                                            (itransport (ieval D i) (ieval (opack fun i => ieval D i) i) q121 q91) :); have q123 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) (Arr I (fixed
                                                                            (Type v))) _ (opack fun i => ieval D i) _ (fun i x => q8 (q10.run (q38.run (q65.run (q73.run (q92.run i))))) x) q109 (@opack_rep _ I _ _ _ _ _ (@Rep.reidx _ _ _ I _
                                                                            (@Rep.reidx _ _ _ I _ q68 q73) q92) q96 q107) :); have q124 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ (fun i => q11 (q38.run (q65.run (q73.run
                                                                            (q92.run i))))) q123 (@Rep.reidx _ I _ i _ (@Rep.reidx _ I _ i _ (Rep.reidx (Rep.reidx q12 q38) q65) q73) q92) :); have q126 := (fun (q125 : ShelfModel.Sample) =>
                                                                            q66 (q73.run (q92.run q125)) :); have q127 := (Transfer.Prog.rep_read _ _ _ _ _ q41 _ (@Transfer.Prog.models_push _ _ _ I _ i _ _
                                                                            (@Transfer.Prog.models_push _ _ _ _ _ D _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q109 q96) (@Rep.reidx _ _ _ D _ q80 q92)) (@Rep.reidx _ I _ i _
                                                                            (@Rep.reidx _ I _ i _ (Rep.reidx (Rep.reidx q12 q38) q65) q73) q92)) :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _
                                                                            (ieval D i) _ (fun i => q8 (q10.run (q38.run (q65.run (q73.run (q92.run i))))) (q11 (q38.run (q65.run (q73.run (q92.run i))))))
                                                                            (@Transfer.Prog.models_empty q92.stage) q127 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed
                                                                            (Type v)) _ (fun i => Type v) q109 q96 :); have q130 := (opack_rep _ _ (fun i => ieval D i) _ _ (fun i x => q8 (q10.run (q38.run (q65.run (q73.run
                                                                            (q92.run i))))) x) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q68 q73) q92) q96 q107 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I
                                                                            (fixed (Type v))) _ (opack fun i => ieval D i) _ (fun i x => q8 (q10.run (q38.run (q65.run (q73.run (q92.run i))))) x) q129 q130 :);
                                                                            have q132 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ (fun i => q11 (q38.run (q65.run (q73.run (q92.run i))))) q131 (@Rep.reidx _ I _ i _
                                                                            (@Rep.reidx _ I _ i _ (Rep.reidx (Rep.reidx q12 q38) q65) q73) q92) :); have q133 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _
                                                                            (ieval (opack fun i => ieval D i) i) _ (fun i => q8 (q10.run (q38.run (q65.run (q73.run (q92.run i))))) (q11 (q38.run (q65.run (q73.run (q92.run i)))))) q128
                                                                            (Transfer.Prog.rep_read _ _ _ _ _ q47 _ q132) :); have q134 := (@Transfer.Prog.models_assumeProof q92.stage ((_ : (_ : PUnit.{1}) × Type v) × Type v) (fun ρ =>
                                                                            ρ.1.2 = ρ.2) (ieval D i = ieval (opack fun i => ieval D i) i) (Transfer.Prog.push ((_ : PUnit.{1}) × Type v) (fun ρ => Type v) (GermKit.U.standard (Type v))
                                                                            (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) (GermKit.U.standard (Type v)) Transfer.Prog.empty (ieval D i)) (ieval (opack fun i => ieval D i) i)) q121 (fun i =>
                                                                            ⟨⟨PUnit.unit, q8 (q10.run (q38.run (q65.run (q73.run (q92.run i))))) (q11 (q38.run (q65.run (q73.run (q92.run i)))))⟩, q8 (q10.run (q38.run (q65.run (q73.run
                                                                            (q92.run i))))) (q11 (q38.run (q65.run (q73.run (q92.run i)))))⟩) q126 q133 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2)
                                                                            (ieval D i) _ q91 _ q93 q134 q94 :); have q136 := (Transfer.Prog.rep_read _ _ _ _ _ (itransport._proof_2 _ _ q121 q91) _ q135 :);
                                                                            have q137 := (@Transfer.Prog.models_push q92.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ρ.1.2) (fun ρ => ρ.1.2 ρ.2) (ieval (opack fun i =>
                                                                            ieval D i) i) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ =>
                                                                            ρ.2 → Type v) (Arr I (fixed (Type v))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) (opack fun i =>
                                                                            ieval D i)) i) (itransport (ieval D i) (ieval (opack fun i => ieval D i) i) q121 q91) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run (q10.run (q38.run (q65.run (q73.run
                                                                            (q92.run i))))))⟩, fun i_1 => q8 (q10.run (q38.run (q65.run (q73.run (q92.run i))))) i_1⟩, q11 (q38.run (q65.run (q73.run (q92.run i))))⟩) (fun i => cast
                                                                            (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q8 (q10.run (q38.run (q65.run (q73.run (q92.run i))))) (q11 (q38.run (q65.run (q73.run (q92.run i)))))⟩, q8 (q10.run (q38.run
                                                                            (q65.run (q73.run (q92.run i))))) (q11 (q38.run (q65.run (q73.run (q92.run i)))))⟩, q66 (q73.run (q92.run i))⟩, q93 i⟩) (q93 i)) q124 q136 :);
                                                                            have q138 := (@Transfer.Prog.models_push q92.stage ((ρ : (_ : (_ : PUnit.{1}) × Type (max u v)) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (Extend (ieval D))
                                                                            (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type (max u v)) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (Extend (ieval D)) Menu) (Transfer.Prog.push ((_ : PUnit.{1}) × Type
                                                                            (max u v)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type (max u v)) (GermKit.U.standard (Type
                                                                            (max u v))) Transfer.Prog.empty (Extend (ieval D))) Menu) m) (IsInternal.pair hD i q91) (fun i => ⟨⟨⟨PUnit.unit, (x : q2 (q7.run (q10.run (q38.run (q65.run (q73.run
                                                                            (q92.run i))))))) × q8 (q10.run (q38.run (q65.run (q73.run (q92.run i))))) x⟩, (World → ℝ) → Prop⟩, q39 (q65.run (q73.run (q92.run i)))⟩) (fun i => ⟨q11 (q38.run
                                                                            (q65.run (q73.run (q92.run i)))), cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q8 (q10.run (q38.run (q65.run (q73.run (q92.run i))))) (q11 (q38.run (q65.run (q73.run
                                                                            (q92.run i)))))⟩, q8 (q10.run (q38.run (q65.run (q73.run (q92.run i))))) (q11 (q38.run (q65.run (q73.run (q92.run i)))))⟩, q66 (q73.run (q92.run i))⟩, q93 i⟩)
                                                                            (q93 i)⟩) q120 (Transfer.Prog.rep_read _ _ _ _ _ q122 _ q137) :); (Transfer.Prog.rep_read _ _ _ _ _ q95 _ q138 :) :); have q140 := (opack_rep (ieval D i) Menu
                                                                            (fun j => ieval m (IsInternal.pair hD i j)) _ _ (fun i j => q39 (q65.run (q73.run i)) ⟨q11 (q38.run (q65.run (q73.run i))), cast (itransport._proof_1
                                                                            ⟨⟨⟨⟨PUnit.unit, q8 (q10.run (q38.run (q65.run (q73.run i)))) (q11 (q38.run (q65.run (q73.run i))))⟩, q8 (q10.run (q38.run (q65.run (q73.run i)))) (q11 (q38.run
                                                                            (q65.run (q73.run i))))⟩, q66 (q73.run i)⟩, j⟩) j⟩) (Transfer.Prog.rep_read _ _ _ _ _ q41 _ q82) q89 q139 :); have q141 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                            ρ.1.2 → ρ.2) (Arr (ieval D i) Menu) _ (opack fun j => ieval m (IsInternal.pair hD i j)) _ (fun i j => q39 (q65.run (q73.run i)) ⟨q11 (q38.run (q65.run
                                                                            (q73.run i))), cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q8 (q10.run (q38.run (q65.run (q73.run i)))) (q11 (q38.run (q65.run (q73.run i))))⟩, q8 (q10.run (q38.run
                                                                            (q65.run (q73.run i)))) (q11 (q38.run (q65.run (q73.run i))))⟩, q66 (q73.run i)⟩, j⟩) j⟩) q90 q140 :); have q142 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2)
                                                                            (ieval D i) _ k _ q74 q141 q75 :); have q154 := (fun (q144 : Obj.El I) (q145 : Reidx q73.stage) (q146 : (i : ShelfModel.Sample) → q2 (q7.run (q10.run (q38.run
                                                                            (q65.run (q73.run (q145.run i))))))) (q147 : Rep q145.stage q144 q146) => have q148 := (@ieval._proof_1 I (GermKit.U.standard (Type v)) D q144 :);
                                                                            have q149 := (@Transfer.tr_std q145.stage (Type (v + 1)) (Type v) :); have q150 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
                                                                            (Type u)) _ I _ (fun i => q2 (q7.run (q10.run (q38.run (q65.run (q73.run (q145.run i))))))) (@Transfer.Prog.models_empty q145.stage) (@Rep.reidx _ _ _ I _
                                                                            (@Rep.reidx _ _ _ I _ q68 q73) q145) :); have q151 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (GermKit.U.standard
                                                                            (Type v)) _ (fun i => Type v) q150 q149 :); have q152 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (GermKit.U.standard (Type v))) _ D _ (fun i =>
                                                                            q8 (q10.run (q38.run (q65.run (q73.run (q145.run i)))))) q151 (@Rep.reidx _ _ _ D _ q80 q145) :); have q153 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                            ρ.1.1.2) I _ q144 _ q146 q152 q147 :); (Transfer.Prog.rep_read _ _ _ _ _ q148 _ q153 :) :); have q155 := (opack_rep _ _ (ieval D) _ _ (fun i x => q8 (q10.run
                                                                            (q38.run (q65.run (q73.run i)))) x) (@Rep.reidx _ _ _ I _ q68 q73) q77 q154 :); have q156 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) (Arr I (fixed
                                                                            (Type v))) _ (opack (ieval D)) _ (fun i x => q8 (q10.run (q38.run (q65.run (q73.run i)))) x) q78 q155 :); have q157 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                            Sigma ρ.2) _ _ q156 :); have q158 := (Transfer.Prog.models_push _ (fun ρ => Type (max u v)) (GermKit.U.standard (Type (max u v))) _ (Extend (ieval D)) _ (fun i =>
                                                                            (x : q2 (q7.run (q10.run (q38.run (q65.run (q73.run i)))))) × q8 (q10.run (q38.run (q65.run (q73.run i)))) x) (@Transfer.Prog.models_empty q73.stage) q157 :);
                                                                            have q159 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Menu _ (fun i => (World → ℝ) → Prop) q158 q89 :);
                                                                            have q160 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (Extend (ieval D)) Menu) _ m _ (fun i => q39 (q65.run (q73.run i))) q159 (@Rep.reidx _ _ _ m _
                                                                            (@Rep.reidx _ _ _ m q39 q40 q65) q73) :); have q162 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v))) _ (opack fun i => ieval D i) _
                                                                            (fun i x => q8 (q10.run (q38.run (q65.run (q73.run i)))) x) q78 (@opack_rep _ I _ _ _ _ _ (@Rep.reidx _ _ _ I _ q68 q73) q77 q154) :); have q163 := (Rep.reidx
                                                                            (Rep.reidx (Rep.reidx q12 q38) q65) q73 :); have q164 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ (fun i => q11 (q38.run (q65.run
                                                                            (q73.run i)))) q162 q163 :); have q166 := (fun (q165 : ShelfModel.Sample) => q66 (q73.run q165) :); have q167 := (Transfer.Prog.models_push _ (fun ρ => Type
                                                                            (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ (fun i => Type v) q78 q77 :); have q168 := (opack_rep _ _ (fun i => ieval D i) _ _ (fun i x => q8
                                                                            (q10.run (q38.run (q65.run (q73.run i)))) x) (@Rep.reidx _ _ _ I _ q68 q73) q77 q154 :); have q169 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I
                                                                            (fixed (Type v))) _ (opack fun i => ieval D i) _ (fun i x => q8 (q10.run (q38.run (q65.run (q73.run i)))) x) q167 q168 :); have q170 := (Transfer.Prog.models_push _
                                                                            (fun ρ => ρ.1.1.2) I _ i _ (fun i => q11 (q38.run (q65.run (q73.run i)))) q169 q163 :); have q171 := (Transfer.Prog.models_push _ (fun ρ => Type v)
                                                                            (GermKit.U.standard (Type v)) _ (ieval (opack fun i => ieval D i) i) _ (fun i => q8 (q10.run (q38.run (q65.run (q73.run i)))) (q11 (q38.run (q65.run
                                                                            (q73.run i))))) q83 (Transfer.Prog.rep_read _ _ _ _ _ q47 _ q170) :); have q172 := (@Transfer.Prog.models_assumeProof q73.stage
                                                                            ((_ : (_ : PUnit.{1}) × Type v) × Type v) (fun ρ => ρ.1.2 = ρ.2) (ieval D i = ieval (opack fun i => ieval D i) i) (Transfer.Prog.push ((_ : PUnit.{1}) × Type v)
                                                                            (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) (GermKit.U.standard (Type v)) Transfer.Prog.empty (ieval D i))
                                                                            (ieval (opack fun i => ieval D i) i)) q121 (fun i => ⟨⟨PUnit.unit, q8 (q10.run (q38.run (q65.run (q73.run i)))) (q11 (q38.run (q65.run (q73.run i))))⟩, q8 (q10.run
                                                                            (q38.run (q65.run (q73.run i)))) (q11 (q38.run (q65.run (q73.run i))))⟩) q166 q171 :); have q173 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2)
                                                                            (ieval D i) _ k _ q74 q172 q75 :); have q174 := (Transfer.Prog.rep_read _ _ _ _ _ (itransport._proof_2 _ _ q121 k) _ q173 :);
                                                                            have q175 := (@Transfer.Prog.models_push q73.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ρ.1.2) (fun ρ => ρ.1.2 ρ.2) (ieval (opack fun i =>
                                                                            ieval D i) i) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ =>
                                                                            ρ.2 → Type v) (Arr I (fixed (Type v))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) (opack fun i =>
                                                                            ieval D i)) i) (itransport (ieval D i) (ieval (opack fun i => ieval D i) i) q121 k) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run (q10.run (q38.run (q65.run
                                                                            (q73.run i)))))⟩, fun i_1 => q8 (q10.run (q38.run (q65.run (q73.run i)))) i_1⟩, q11 (q38.run (q65.run (q73.run i)))⟩) (fun i => cast (itransport._proof_1
                                                                            ⟨⟨⟨⟨PUnit.unit, q8 (q10.run (q38.run (q65.run (q73.run i)))) (q11 (q38.run (q65.run (q73.run i))))⟩, q8 (q10.run (q38.run (q65.run (q73.run i)))) (q11 (q38.run
                                                                            (q65.run (q73.run i))))⟩, q66 (q73.run i)⟩, q74 i⟩) (q74 i)) q164 q174 :); have q176 := (@Transfer.Prog.models_push q73.stage ((ρ : (_ : (_ : PUnit.{1}) × Type
                                                                            (max u v)) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (Extend (ieval D)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type (max u v)) × Type) (fun ρ => ρ.1.2 → ρ.2)
                                                                            (Arr (Extend (ieval D)) Menu) (Transfer.Prog.push ((_ : PUnit.{1}) × Type (max u v)) (fun ρ => Type) (GermKit.U.standard Type)
                                                                            (Transfer.Prog.push PUnit.{1} (fun ρ => Type (max u v)) (GermKit.U.standard (Type (max u v))) Transfer.Prog.empty (Extend (ieval D))) Menu) m)
                                                                            (IsInternal.pair hD i k) (fun i => ⟨⟨⟨PUnit.unit, (x : q2 (q7.run (q10.run (q38.run (q65.run (q73.run i)))))) × q8 (q10.run (q38.run (q65.run
                                                                            (q73.run i)))) x⟩, (World → ℝ) → Prop⟩, q39 (q65.run (q73.run i))⟩) (fun i => ⟨q11 (q38.run (q65.run (q73.run i))), cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q8
                                                                            (q10.run (q38.run (q65.run (q73.run i)))) (q11 (q38.run (q65.run (q73.run i))))⟩, q8 (q10.run (q38.run (q65.run (q73.run i)))) (q11 (q38.run (q65.run
                                                                            (q73.run i))))⟩, q66 (q73.run i)⟩, q74 i⟩) (q74 i)⟩) q160 (Transfer.Prog.rep_read _ _ _ _ _ q161 _ q175) :); have q177 := (Transfer.tr_eq _ _ (ieval (opack fun j =>
                                                                            ieval m (IsInternal.pair hD i j)) k) (ieval m (IsInternal.pair hD i k)) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q76 _ q142)
                                                                            (Transfer.Prog.rep_read _ _ _ _ _ q143 _ q176) :); have q180 := (fun (q178 : ShelfModel.Sample) => q0 _ _ (q39 (q65.run (q73.run q178))) (q66 (q73.run q178))
                                                                            (q74 q178) :); (Transfer.doneBase q73.stage _ (Transfer.finish _ _ q177 q180) :) :); (Transfer.discharge _ _ (ieval D i) _ _
                                                                            (Transfer.Prog.rep_read _ _ _ _ _ q41 _ q72) q182 :) :); (Transfer.dischargeProof _ _ _ (id (IsInternal.pair._proof_1 hD i)) _ q64 q184 :) :);
                                                                            (Transfer.discharge _ _ (Arr (Extend (ieval D)) Menu) _ _ q37 q186 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q7) q188 :) :); (Transfer.discharge _ _ (Arr I
                                                                            (GermKit.U.standard (Type v))) _ _ q6 q190 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q192 :)
                                                                          exact Transfer.doneClose _ _ q194); rename_i qc2 qc1 qc0; clear I D f hf c u qc2 qc1 hμ hD m o i k qc0; intro I D i m capture k); rfl
  simpa only [e,hD.apply_pair f] using o (hD.pair i k)

theorem reval_penalty (hD : IsInternal D) (hμ : Boxed μ)
    (hf : UnderBox D f (fun _ => Penalty)) :
    Penalty (fun i => reval (μ i) (f i)) := by
  refine (reval_reward (f := fun i k => -f i k) hD hμ hf).congr (fun i => ?_)
  have p : Penalty (f i) := by
    simpa only [hD.apply_pair f] using
      (hf.onExtend hD).pull (hu := by (set_option backward.isDefEq.respectTransparency false in
                            exact IsInternal.pair_internal hD (@isInternal_const (D i) I i) (IsInternal.boxed (@IsInternal.id (D i))))) (hD.pair i)
  simpa using reval_sub (μ i) (f := fun _ => 0) (by exact fun I => plot_fun fun J r x a => legal_auto 0 J) p.legal

theorem reval_twoway (hD : IsInternal D) (hμ : Boxed μ)
    (hf : UnderBox D f (fun _ => TwoWay)) :
    TwoWay (fun i => reval (μ i) (f i)) := by
  exact ⟨reval_reward hD hμ (by (set_option backward.isDefEq.respectTransparency false in
                                 exact fun (q1 : Obj) (q2 : Obj.El q1 → Obj.El I) (q3 : IsInternal q2) (q4 : (j : Obj.El q1) → Obj.El (D (q2 j))) (q5 : Boxed q4) => TwoWay.reward (hf _ _ q3 _ q5))), reval_penalty hD hμ (by 
                                                               (set_option backward.isDefEq.respectTransparency false in
                                                                exact fun (q1 : Obj) (q2 : Obj.El q1 → Obj.El I) (q3 : IsInternal q2) (q4 : (j : Obj.El q1) → Obj.El (D (q2 j))) (q5 : Boxed q4) => TwoWay.penalty (hf _ _ q3 _ q5)))⟩

variable {P : ∀ i, HDist (D i)} {s : ∀ i, HFinset (D i)}

theorem measure_boxed (hD : IsInternal D) (hP : Boxed P) :
    Boxed (fun i => HDist.measure (P i)) := by
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := fun (q1 : Obj.El I) => @HDist.measure._proof_1 (D q1) (P q1)
   exact @RichMeta.boxed_read _ _ _ _ _ _ q2 (@RichMeta.internal_push I _ _ _ _ P (@RichMeta.internal_push I (PUnit.{1}) _ _ _ D (@isInternal_const I _ _) (@IsInternal.boxed I _ D hD)) hP))

theorem count_boxed (hD : IsInternal D) (hs : Boxed s) :
    Boxed (fun i => count (s i)) := by
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := fun (q1 : Obj.El I) => @count._proof_1 (D q1) (s q1)
   exact @RichMeta.boxed_read _ _ _ _ _ _ q2 (@RichMeta.internal_push I _ _ _ _ s (@RichMeta.internal_push I (PUnit.{1}) _ _ _ D (@isInternal_const I _ _) (@IsInternal.boxed I _ D hD)) hs))

theorem univ_boxed [∀ i, HFinite (D i)] (hD : IsInternal D) :
    Boxed (fun i => HFinset.univ (D i)) := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := fun (q1 : Obj.El I) => @HFinset.univ._proof_2 _ (qi1 q1)
   exact @RichMeta.boxed_read _ _ _ _ _ _ q2 (@RichMeta.internal_assumeProof I _ _ _ _ qi1 (@RichMeta.internal_push I (PUnit.{1}) _ _ _ D (@isInternal_const I _ _) (@IsInternal.boxed I _ D hD))))

theorem rexpect_global [∀ i, SlimSupport (HDist.measure (P i))]
    (hD : IsInternal D) (hP : Boxed P)
    (hf : UnderBox D f (fun _ => Global)) :
    Global (fun i => rexpect (P i) (f i)) :=
  reval_global hD (measure_boxed hD hP) hf

theorem sumOn_global [∀ i, G.Light (s i)]
    (hD : IsInternal D) (hs : Boxed s)
    (hf : UnderBox D f (fun _ => Global)) :
    Global (fun i => G.sumOn (s i) (f i)) :=
  reval_global hD (count_boxed hD hs) hf

theorem sum_global [∀ i, G.Small (D i)]
    (hD : IsInternal D)
    (hf : UnderBox D f (fun _ => Global)) :
    Global (fun i => G.sum (f i)) :=
  have : ∀ i, HFinite (D i) := fun _ => G.small_hFinite _
  sumOn_global hD (univ_boxed hD) hf

theorem rexpect_reward [∀ i, SlimSupport (HDist.measure (P i))]
    (hD : IsInternal D) (hP : Boxed P)
    (hf : UnderBox D f (fun _ => Reward)) :
    Reward (fun i => rexpect (P i) (f i)) :=
  reval_reward hD (measure_boxed hD hP) hf

theorem sumOn_reward [∀ i, G.Light (s i)]
    (hD : IsInternal D) (hs : Boxed s)
    (hf : UnderBox D f (fun _ => Reward)) :
    Reward (fun i => G.sumOn (s i) (f i)) :=
  reval_reward hD (count_boxed hD hs) hf

theorem sum_reward [∀ i, G.Small (D i)]
    (hD : IsInternal D)
    (hf : UnderBox D f (fun _ => Reward)) :
    Reward (fun i => G.sum (f i)) :=
  have : ∀ i, HFinite (D i) := fun _ => G.small_hFinite _
  sumOn_reward hD (univ_boxed hD) hf

theorem rexpect_penalty [∀ i, SlimSupport (HDist.measure (P i))]
    (hD : IsInternal D) (hP : Boxed P)
    (hf : UnderBox D f (fun _ => Penalty)) :
    Penalty (fun i => rexpect (P i) (f i)) :=
  reval_penalty hD (measure_boxed hD hP) hf

theorem sumOn_penalty [∀ i, G.Light (s i)]
    (hD : IsInternal D) (hs : Boxed s)
    (hf : UnderBox D f (fun _ => Penalty)) :
    Penalty (fun i => G.sumOn (s i) (f i)) :=
  reval_penalty hD (count_boxed hD hs) hf

theorem sum_penalty [∀ i, G.Small (D i)]
    (hD : IsInternal D)
    (hf : UnderBox D f (fun _ => Penalty)) :
    Penalty (fun i => G.sum (f i)) :=
  have : ∀ i, HFinite (D i) := fun _ => G.small_hFinite _
  sumOn_penalty hD (univ_boxed hD) hf

theorem rexpect_twoway [∀ i, SlimSupport (HDist.measure (P i))]
    (hD : IsInternal D) (hP : Boxed P)
    (hf : UnderBox D f (fun _ => TwoWay)) :
    TwoWay (fun i => rexpect (P i) (f i)) :=
  reval_twoway hD (measure_boxed hD hP) hf

theorem sumOn_twoway [∀ i, G.Light (s i)]
    (hD : IsInternal D) (hs : Boxed s)
    (hf : UnderBox D f (fun _ => TwoWay)) :
    TwoWay (fun i => G.sumOn (s i) (f i)) :=
  reval_twoway hD (count_boxed hD hs) hf

theorem sum_twoway [∀ i, G.Small (D i)]
    (hD : IsInternal D)
    (hf : UnderBox D f (fun _ => TwoWay)) :
    TwoWay (fun i => G.sum (f i)) :=
  have : ∀ i, HFinite (D i) := fun _ => G.small_hFinite _
  sumOn_twoway hD (univ_boxed hD) hf
