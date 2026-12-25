-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.Rich.Cone
public import OAI.NumberTheory.RankCircuits.Rich.TupleMint
public import OAI.NumberTheory.RankCircuits.Flags.GridCompact

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} [C.Wealth] {I : NSA.Obj.{3}}
variable {v : I → C.Obj} {x y : ∀ i, (v i).Flag}

theorem rich_repair {s : I → Grain G} {u : ∀ i, Arrays (v i)}
    (hv : Petit v) (hs : Petit s) (hu : Richly u) :
    Richly (fun i => repair (s i) (u i)) := by unfold repair; (set_option backward.isDefEq.respectTransparency false in
                                                               rename_i qi1
                                                               have q2 := fun (q1 : NSA.Obj.El I) => @Grain.instSmallIndex G (s q1)
                                                               have q4 := fun (q3 : NSA.Obj.El I) => @Grain.instNonemptyElIndex G (s q3)
                                                               have q6 := fun (q5 : NSA.Obj.El I) => @Grain.weight_mod G (s q5)
                                                               have q8 := fun (q7 : NSA.Obj.El I) => @repair._proof_1 G κ C (v q7) (s q7) (u q7)
                                                               have q10 := fun (q9 : NSA.Obj.El I) => @repair._proof_2 G (s q9)
                                                               have q12 := fun (q11 : NSA.Obj.El I) => @repair._proof_3 G κ C (v q11) (s q11) (u q11)
                                                               let q16 := fixed ℝ
                                                               have q19 := fun (q13 : NSA.Obj.El I) (q14 : NSA.Obj.El I) (q15 : s q13 ≍ s q14) => have q17 := (@HEq.refl (NSA.Obj.El (Grain.index (s q13)) → NSA.Obj.El q16) (Grain.weight
                                                                 (s q13)) :); (@Eq.ndrec (Grain G) (s q13) (fun s' => Grain.weight (s q13) ≍ Grain.weight s') q17 (s q14) (eq_of_heq q15) :)
                                                               have q20 := RichMeta.Knot.plug (OnKernel.all q19) (Petit.knotted hs)
                                                               let q26 : (Space.{4}) := internalSpace Dyn
                                                               let q31 : (Space.{1}) := internalSpace Dyn
                                                               have q35 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Type)))
                                                               let q36 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q16
                                                               have q49 := fun (q21 : Probe) => have q47 := (fun (q22 : Probe) (q23 : NSA.Obj.El (Arr q22.obj q21.obj)) (q24 : NSA.Obj.El q22.obj → NSA.Obj.El I) (q25 : Plot q24) =>
                                                                 have q45 := (fun (q27 : Probe) (q28 : NSA.Obj.El (Arr q27.obj q22.obj)) (q29 : (j : NSA.Obj.El q27.obj) → NSA.Obj.El (Grain.index (s (q24 (ieval q28 j))))) (q30 : Plot q29) =>
                                                                 have q34 := (fun (q32 : NSA.Obj.El q27.obj) => @ival._proof_1 q16 (HFinset.pred (s (q24 (ieval q28 q32))).points) (q29 q32) :); have q39 := (fun (q37 : NSA.Obj.El q27.obj) =>
                                                                 @HFinset.pred._proof_1 q16 ((s (q24 (ieval q28 q37))).points) :); have q40 := (Plot.app (@legal_ieval_const q27.obj q22.obj q28 q27) (plot_id q27) :); have q41 := (Plot.app
                                                                 (Petit.legal hs q27) (Plot.app (Plot.asLegal q25 q27) q40) :); have q42 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.2) (@legal_auto _ _ _ q35 q36 q27) (Plot.app
                                                                 (@Grain.legal_points G q27) q41) :); have q43 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.2 → Prop) _ _ (fun i => HFinset.pred (s (q24 (ieval q28 i))).points)
                                                                 (@legal_auto _ _ _ q35 q36 q27) (@Transfer.Prog.plot_read _ _ _ _ _ _ q39 q42) :); have q44 := (@Transfer.Prog.plot_push _ _ (fun ρ => Subtype ρ.2) (fun i => ISub
                                                                 (HFinset.pred (s (q24 (ieval q28 i))).points)) _ _ q43 q30 :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q34 q44 :) :); (@plot_fun q22 (fun i => NSA.Obj.El (Grain.index (s
                                                                 (q24 i)))) (fun i x => NSA.Obj.El q16) q31 q31 (fun i => instLawElInternalSpaceDyn (Grain.index (s (q24 i)))) (fun i x => instLawElInternalSpaceDyn q16) (fun i i_1 =>
                                                                 ival i_1) q45 :) :); (@plot_fun q21 (fun i => NSA.Obj.El I) (fun i x => NSA.Obj.El (Grain.index (s x)) → NSA.Obj.El q16) q26 (Space.hom q31 q31) (fun i =>
                                                                                         instLawElInternalSpaceDyn I) (fun i x => instLawForallHom) (fun i i_1 => Grain.weight (s i_1)) q47 :)
                                                               have q54 := fun (q50 : NSA.Obj.El I) (q51 : NSA.Obj.El I) (q52 : s q50 ≍ s q51) => @Eq.ndrec (Grain G) (s q50) (fun s' => Grain.index (s q50) ≍ Grain.index s') (@HEq.refl Obj
                                                                 (Grain.index (s q50))) (s q51) (eq_of_heq q52)
                                                               have q55 := RichMeta.Knot.plug (OnKernel.all q54) (Petit.knotted hs)
                                                               have q70 := fun (q56 : Probe) => have q68 := (fun (q57 : Probe) (q58 : NSA.Obj.El (Arr q57.obj q56.obj)) (q59 : NSA.Obj.El q57.obj → NSA.Obj.El I) (q60 : Plot q59) =>
                                                                 have q63 := (fun (q61 : NSA.Obj.El q57.obj) => @HFinset.pred._proof_1 q16 ((s (q59 q61)).points) :); have q64 := (Plot.app (@Grain.legal_points G q57) (Plot.app
                                                                 (Petit.legal hs q57) q60) :); have q65 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.2) (@legal_auto _ _ _ q35 q36 q57) q64 :); have q66 := (@Transfer.Prog.plot_push _ _
                                                                 (fun ρ => ρ.2 → Prop) _ _ (fun i => HFinset.pred (s (q59 i)).points) (@legal_auto _ _ _ q35 q36 q57) (@Transfer.Prog.plot_read _ _ _ _ _ _ q63 q65) :);
                                                                 (Transfer.Prog.plot_readType _ (fun ρ => Subtype ρ.2) q66 :) :);
                                                                 (@plot_fun q56 (fun i => NSA.Obj.El I) (fun i x => Obj) q26 (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawElInternalSpaceDyn
                                                                    (GermKit.U.standard Type)) (fun i i_1 => Grain.index (s i_1)) q68 :)
                                                               let q85 := IPred q16
                                                               have q232 := fun (q71 : Obj) (q72 : NSA.Obj.El q71 → NSA.Obj.El I) (q73 : IsInternal q72) (q74 : (j : NSA.Obj.El q71) → NSA.Obj.El (Grain.index (s (q72 j))))
                                                                 (q75 : Petit q74) => have q78 := (fun (q76 : NSA.Obj.El q71) => @ival._proof_1 q16 (HFinset.pred (s (q72 q76)).points) (q74 q76) :); have q100 := (fun (q79 : NSA.Obj.El q71)
                                                                 (q80 : NSA.Obj.El q71) => let q82 := (ISub (HFinset.pred (s (q72 q79)).points) :); let q83 := (HFinset.pred (s (q72 q80)).points :); fun (q81 : q82 ≍ ISub q83) =>
                                                                 let q86 := (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) q85 q36 (HFinset.pred (s (q72 q79)).points) :); let q87 := (Transfer.Prog.push
                                                                 ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) q85 q36 q83 :); fun (q84 : q86 ≍ q87) (q88 : q74 q79 ≍ q74 q80) => have q98 := (fun (q89 : Transfer.Prog.Env
                                                                 ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop))) (q90 : Transfer.Prog.Env ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop))) (q91 : q89 = q90) => have q96 := (fun
                                                                 (q92 : NSA.Obj.El q82) (q93 : NSA.Obj.El q82) (q94 : q92 ≍ q93) => @Eq.ndrec (NSA.Obj.El q82) q92 (fun x' => Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop))
                                                                 (fun ρ => Subtype ρ.2) q82 q89 q92 ≍ Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) q82 q89 x') (@HEq.refl _ _) q93
                                                                 (eq_of_heq q94) :); (@Eq.ndrec _ _ (fun e' => ∀ (x x' : NSA.Obj.El q82), x ≍ x' → Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ =>
                                                                 Subtype ρ.2) q82 q89 x ≍ Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) q82 e' x') q96 _ q91 :) :); (@Eq.ndrec Obj q82 (fun I' =>
                                                                 ∀ (e e' : Transfer.Prog.Env ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop))), e = e' → ∀ (x : NSA.Obj.El q82) (x' : NSA.Obj.El I'), x ≍ x' → Transfer.Prog.push
                                                                 ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) q82 e x ≍ Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ =>
                                                                 Subtype ρ.2) I' e' x') q98 (ISub q83) (eq_of_heq q81) q86 q87 (eq_of_heq q84) (q74 q79) (q74 q80) q88 :) :); have q101 := (@OnKernel.all.{3} q71 (fun i j => ISub (HFinset.pred
                                                                 (s (q72 i)).points) ≍ ISub (HFinset.pred (s (q72 j)).points) → Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) q85 q36 (HFinset.pred (s
                                                                 (q72 i)).points) ≍ Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) q85 q36 (HFinset.pred (s (q72 j)).points) → q74 i ≍ q74 j → Transfer.Prog.push
                                                                 ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (ISub (HFinset.pred (s (q72 i)).points)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
                                                                 ρ.2 → Prop) q85 q36 (HFinset.pred (s (q72 i)).points)) (q74 i) ≍ Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (ISub (HFinset.pred (s
                                                                 (q72 j)).points)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) q85 q36 (HFinset.pred (s (q72 j)).points)) (q74 j)) q100 :); have q107 := (fun
                                                                 (q102 : NSA.Obj.El q71) (q103 : NSA.Obj.El q71) => let q105 := (HFinset.pred (s (q72 q102)).points :); fun (q104 : q105 ≍ HFinset.pred (s (q72 q103)).points) => @Eq.ndrec
                                                                 (NSA.Obj.El q85) q105 (fun p' => ISub q105 ≍ ISub p') (@HEq.refl Obj (ISub q105)) (HFinset.pred (s (q72 q103)).points) (eq_of_heq q104) :); have q108 := (@OnKernel.all.{3} q71
                                                                 (fun i j => HFinset.pred (s (q72 i)).points ≍ HFinset.pred (s (q72 j)).points → ISub (HFinset.pred (s (q72 i)).points) ≍ ISub (HFinset.pred (s (q72 j)).points)) q107 :);
                                                                 have q114 := (fun (q109 : NSA.Obj.El q71) (q110 : NSA.Obj.El q71) (q111 : (s (q72 q109)).points ≍ (s (q72 q110)).points) => have q112 := (@HEq.refl (NSA.Obj.El q85)
                                                                 (HFinset.pred (s (q72 q109)).points) :); (@Eq.ndrec (NSA.Obj.El (HFinset q16)) ((s (q72 q109)).points) (fun s' => HFinset.pred (s (q72 q109)).points ≍ HFinset.pred s') q112
                                                                 ((s (q72 q110)).points) (eq_of_heq q111) :) :); have q120 := (fun (q115 : NSA.Obj.El q71) (q116 : NSA.Obj.El q71) (q117 : s (q72 q115) ≍ s (q72 q116)) =>
                                                                 have q118 := (@HEq.refl (NSA.Obj.El (HFinset q16)) ((s (q72 q115)).points) :); (@Eq.ndrec (Grain G) (s (q72 q115)) (fun self' => (s (q72 q115)).points ≍ self'.points) q118 (s
                                                                 (q72 q116)) (eq_of_heq q117) :) :); have q121 := (RichMeta.Knot.plug (OnKernel.all q120) (Petit.knotted (Petit.pull hs _ q73)) :); have q122 := (RichMeta.Knot.plug q108
                                                                 (RichMeta.Knot.plug (OnKernel.all q114) q121) :); have q127 := (fun (q123 : NSA.Obj.El q71) (q124 : NSA.Obj.El q71) (q125 : HFinset.pred (s (q72 q123)).points ≍ HFinset.pred
                                                                 (s (q72 q124)).points) => @Eq.ndrec (NSA.Obj.El q85) (HFinset.pred (s (q72 q123)).points) (fun x' => Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) q85 q36
                                                                 (HFinset.pred (s (q72 q123)).points) ≍ Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) q85 q36 x') (@HEq.refl _ _) (HFinset.pred (s (q72 q124)).points)
                                                                 (eq_of_heq q125) :); have q128 := (RichMeta.Knot.plug (OnKernel.all q127) (RichMeta.Knot.plug (OnKernel.all q114) q121) :); have q129 := (RichMeta.Knot.plug
                                                                 (RichMeta.Knot.plug q101 q122) q128 :); have q144 := (fun (q130 : Probe) => have q142 := (fun (q131 : Probe) (q132 : NSA.Obj.El (Arr q131.obj q130.obj))
                                                                 (q133 : NSA.Obj.El q131.obj → NSA.Obj.El q71) (q134 : Plot q133) => have q137 := (fun (q135 : NSA.Obj.El q131.obj) => @HFinset.pred._proof_1 q16 ((s (q72
                                                                 (q133 q135))).points) :); have q138 := (Plot.app (Petit.legal hs q131) (Plot.app (IsInternal.legal q73 q131) q134) :); have q139 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                                 Finset ρ.2) (@legal_auto _ _ _ q35 q36 q131) (Plot.app (@Grain.legal_points G q131) q138) :); have q140 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.2 → Prop) _ _ (fun i =>
                                                                 HFinset.pred (s (q72 (q133 i))).points) (@legal_auto _ _ _ q35 q36 q131) (@Transfer.Prog.plot_read _ _ _ _ _ _ q137 q139) :); (@Transfer.Prog.plot_push _ _ (fun ρ =>
                                                                 Subtype ρ.2) (fun i => ISub (HFinset.pred (s (q72 (q133 i))).points)) _ _ q140 (Plot.app (Petit.legal q75 q131) q134) :) :); (@plot_fun q130 (fun i => NSA.Obj.El q71)
                                                                 (fun i x => Transfer.Prog.Env ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2)) q26 (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn q71) (fun i x =>
                                                                 instLawElInternalSpaceDyn (fixed (Option ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2)))) (fun i i_1 => Transfer.Prog.push
                                                                 ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (ISub (HFinset.pred (s (q72 i_1)).points)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
                                                                 ρ.2 → Prop) q85 q36 (HFinset.pred (s (q72 i_1)).points)) (q74 i_1)) q142 :) :); have q145 := (Petit.of_knotted (RichMeta.Knot.plug q129 (Petit.knotted q75)) q144 :);
                                                                 have q146 := (@Knotted.const q71 Obj (fixed (Option ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2))) :); have q147 := (@RichMeta.boxed_read _ _ _ _ _ _ q78
                                                                 (Boxed.internal (Petit.boxed q145 q146)) :); have q149 := (fun (q148 : NSA.Obj.El q71) => @Grain.lo._proof_1 G (s (q72 q148)) :); have q150 := (@isInternal_const q71 (fixed
                                                                 (Option Unit)) Transfer.Prog.empty :); have q159 := (fun (q151 : Probe) => have q157 := (fun (q152 : Probe) (q153 : NSA.Obj.El (Arr q152.obj q151.obj))
                                                                 (q154 : NSA.Obj.El q152.obj → NSA.Obj.El q71) (q155 : Plot q154) => have q156 := (Plot.app (Petit.legal hs q152) (Plot.app (IsInternal.legal q73 q152) q155) :); (Plot.app
                                                                 (@Grain.legal_points G q152) q156 :) :); (@plot_fun q151 (fun i => NSA.Obj.El q71) (fun i x => NSA.Obj.El (HFinset q16)) q26 q31 (fun i => instLawElInternalSpaceDyn q71)
                                                                 (fun i x => instLawElInternalSpaceDyn (HFinset q16)) (fun i i_1 => (s (q72 i_1)).points) q157 :) :); have q160 := (Petit.boxed (Petit.of_knotted q121 q159)
                                                                 (@Knotted.const q71 Obj (HFinset q16)) :); have q161 := (RichMeta.internal_push _ (fun ρ => Finset ℝ) q150 q160 :); have q162 := (@Boxed.eq_pred _ _ (fun i => Grain.weight (s
                                                                 (q72 i)) (q74 i)) (fun i => Grain.lo (s (q72 i))) q147 (@RichMeta.boxed_read _ _ _ _ _ _ q149 q161) :); have q174 := (fun (q163 : NSA.Obj.El q71) (q164 : NSA.Obj.El q71)
                                                                 (q165 : Obj.Sub (v (q72 q163)) ≍ Obj.Sub (v (q72 q164))) (q166 : HEq (α := Top (Obj.Sub (v (q72 q163)))) Sub.instTop (β := Top (Obj.Sub (v (q72 q164)))) Sub.instTop) =>
                                                                 have q172 := (fun (q167 : Top (Obj.Sub (v (q72 q163)))) (q168 : Top (Obj.Sub (v (q72 q163)))) (q169 : q167 ≍ q168) => have q170 := (@HEq.refl (Obj.Sub (v (q72 q163)))
                                                                 (@Top.top (Obj.Sub (v (q72 q163))) q167) :); (@Eq.ndrec (Top (Obj.Sub (v (q72 q163)))) q167 (fun (self' : Top (Obj.Sub (v (q72 q163)))) => @HEq (Obj.Sub (v (q72 q163)))
                                                                 (@Top.top (Obj.Sub (v (q72 q163))) q167) (Obj.Sub (v (q72 q163))) ⊤) q170 q168 (eq_of_heq q169) :) :); (@Eq.ndrec (Type 1) (Obj.Sub (v (q72 q163))) (fun (α' : Type 1) =>
                                                                 ∀ (self : Top (Obj.Sub (v (q72 q163)))) (self' : Top α'), self ≍ self' → HEq (α := Obj.Sub (v (q72 q163))) ⊤ (β := α') ⊤) q172 (Obj.Sub (v (q72 q164)))
                                                                 (eq_of_heq q165) Sub.instTop Sub.instTop q166 :) :); have q179 := (fun (q175 : NSA.Obj.El q71) (q176 : NSA.Obj.El q71) (q177 : v (q72 q175) ≍ v (q72 q176)) => @Eq.ndrec
                                                                 (HX.Obj C) (v (q72 q175)) (fun X' => Obj.Sub (v (q72 q175)) ≍ Obj.Sub X') (@HEq.refl (Type 1) (Obj.Sub (v (q72 q175)))) (v (q72 q176)) (eq_of_heq q177) :);
                                                                 have q180 := (RichMeta.Knot.plug (OnKernel.all q179) (@Petit.knotted q71 _ _ _ _ (@Petit.pull I _ _ _ v hv q71 q72 q73)) :); have q186 := (fun (q181 : NSA.Obj.El q71)
                                                                 (q182 : NSA.Obj.El q71) (q183 : v (q72 q181) ≍ v (q72 q182)) => have q184 := (@HEq.refl (Top (Obj.Sub (v (q72 q181)))) Sub.instTop :); (@Eq.ndrec (HX.Obj C) (v (q72 q181))
                                                                 (fun (X' : HX.Obj C) => HEq (α := Top (Obj.Sub (v (q72 q181)))) Sub.instTop (β := Top (Obj.Sub X')) Sub.instTop) q184 (v (q72 q182)) (eq_of_heq q183) :) :);
                                                                 have q187 := (RichMeta.Knot.plug (OnKernel.all q186) (@Petit.knotted q71 _ _ _ _ (@Petit.pull I _ _ _ v hv q71 q72 q73)) :); have q188 := (RichMeta.Knot.plug
                                                                 (RichMeta.Knot.plug (OnKernel.all q174) q180) q187 :); have q197 := (fun (q189 : Probe) => have q195 := (fun (q190 : Probe) (q191 : NSA.Obj.El (Arr q190.obj q189.obj))
                                                                 (q192 : NSA.Obj.El q190.obj → NSA.Obj.El q71) (q193 : Plot q192) => have q194 := (Plot.app (Petit.legal hv q190) (Plot.app (IsInternal.legal q73 q190) q193) :); (Plot.app
                                                                 (@Sub.legal_top G κ C q190) q194 :) :); (@plot_fun q189 (fun i => NSA.Obj.El q71) (fun i x => Obj.Sub (v (q72 x))) q26 C.zoneSpace (fun i => instLawElInternalSpaceDyn q71)
                                                                 (fun i x => Sub.instLawZoneSpace) (fun i i_1 => ⊤) q195 :) :); have q198 := (@Sub.rich_petit _ _ _ qi1 _ _ _ (@Petit.pull I _ _ _ v hv q71 q72 q73)
                                                                 (Petit.of_knotted q188 q197) :); have q210 := (fun (q199 : NSA.Obj.El q71) (q200 : NSA.Obj.El q71) (q201 : s (q72 q199) ≍ s (q72 q200)) (q202 : q74 q199 ≍ q74 q200) =>
                                                                 have q208 := (fun (q203 : NSA.Obj.El (Grain.index (s (q72 q199)))) (q204 : NSA.Obj.El (Grain.index (s (q72 q199)))) (q205 : q203 ≍ q204) => have q206 := (@HEq.refl
                                                                 (NSA.Obj.El q16) (Grain.weight (s (q72 q199)) q203) :); (@Eq.ndrec (NSA.Obj.El (Grain.index (s (q72 q199)))) q203 (fun i' => Grain.weight (s (q72 q199)) q203 ≍ Grain.weight (s
                                                                 (q72 q199)) i') q206 q204 (eq_of_heq q205) :) :); (@Eq.ndrec (Grain G) (s (q72 q199)) (fun s' => ∀ (i : NSA.Obj.El (Grain.index (s (q72 q199)))) (i' : NSA.Obj.El
                                                                 (Grain.index s')), i ≍ i' → Grain.weight (s (q72 q199)) i ≍ Grain.weight s' i') q208 (s (q72 q200)) (eq_of_heq q201) (q74 q199) (q74 q200) q202 :) :);
                                                                 have q211 := (RichMeta.Knot.plug (OnKernel.all q210) (Petit.knotted (Petit.pull hs _ q73)) :); have q229 := (fun (q212 : Probe) => have q227 := (fun (q213 : Probe)
                                                                 (q214 : NSA.Obj.El (Arr q213.obj q212.obj)) (q215 : NSA.Obj.El q213.obj → NSA.Obj.El q71) (q216 : Plot q215) => have q219 := (fun (q217 : NSA.Obj.El q213.obj) =>
                                                                 @ival._proof_1 q16 (HFinset.pred (s (q72 (q215 q217))).points) (q74 (q215 q217)) :); have q222 := (fun (q220 : NSA.Obj.El q213.obj) => @HFinset.pred._proof_1 q16 ((s (q72
                                                                 (q215 q220))).points) :); have q223 := (Plot.app (Petit.legal hs q213) (Plot.app (IsInternal.legal q73 q213) q216) :); have q224 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                                 Finset ρ.2) (@legal_auto _ _ _ q35 q36 q213) (Plot.app (@Grain.legal_points G q213) q223) :); have q225 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.2 → Prop) _ _ (fun i =>
                                                                 HFinset.pred (s (q72 (q215 i))).points) (@legal_auto _ _ _ q35 q36 q213) (@Transfer.Prog.plot_read _ _ _ _ _ _ q222 q224) :); have q226 := (@Transfer.Prog.plot_push _ _
                                                                 (fun ρ => Subtype ρ.2) (fun i => ISub (HFinset.pred (s (q72 (q215 i))).points)) _ _ q225 (Plot.app (Petit.legal q75 q213) q216) :);
                                                                 (@Transfer.Prog.plot_read _ _ _ _ _ _ q219 q226 :) :); (@plot_fun q212 (fun i => NSA.Obj.El q71) (fun i x => NSA.Obj.El q16) q26 q31 (fun i => instLawElInternalSpaceDyn q71)
                                                                 (fun i x => instLawElInternalSpaceDyn q16) (fun i i_1 => Grain.weight (s (q72 i_1)) (q74 i_1)) q227 :) :); have q230 := (Petit.of_knotted (RichMeta.Knot.plug q211
                                                                 (Petit.knotted q75)) q229 :); have q231 := (Richly.eval (Richly.subtype_val (Richly.pull hu _ q73)) q230 :); (Richly.ifRule _ _ _ q162 q198 q231 :)
                                                               have q233 := @Richly.tuple _ _ (fun i k => Obj.Sub (v i)) C.zoneSpace (fun i k => Sub.instLawZoneSpace) (rzoneSpace C) (fun i k => instRLawSubRzoneSpace) (fun i k =>
                                                                 if Grain.weight (s i) k = Grain.lo (s i) then ⊤ else (u i).val (Grain.weight (s i) k)) (Petit.of_knotted q55 q70) q232
                                                               exact @rich_span _ _ _ qi1 _ _ _ q2 q4 _ _ q6 q8 q10 q12 hv (Petit.of_knotted q20 q49) q233)

section
variable {V : C.Obj}

-- Adapted from Flags/GridCompact: changed to use only grain-indexed entries.
def slotRepair (s : Grain G) (u : {x : s.index → V.Sub // Legal x}) :
    {X : V.Flag // X.On s} :=
  ⟨span (lw := by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push
    ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) (HFinset.pred s.points)) J) ‹Plot x›))
    (lu := by exact fun I => plot_fun fun J r x a => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J) (legal_auto (fixed ℝ) J)) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ =>
                ρ.1.1.2) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (fixed ℝ))
                (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) (HFinset.pred s.points)) J) ‹Plot x›))) (legal_auto (Grain.lo s) J)) (legal_auto ⊤ J) (Plot.app (plot_val
    (legal_auto u J)) ‹Plot x›)) s.weight (fun i => if s.weight i = s.lo then ⊤ else u.1 i)
    Grain.weight_mod (by
      rw [← top_le_iff]
      obtain ⟨i,e⟩ := Grain.exists_weight_eq s.lo_mem
      exact le_trans (by rw [if_pos e]) (Sub.le_join _ i)),
    span_on Grain.weight_mem⟩

end

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} [C.FullStock] {I : NSA.Obj}

/-- Flags on a given grain are minted. Retract of a tuple space by spanning,
with the lowest slot repaired. -/
theorem minted_on [Testable I] (v : I → C.Obj) (s : I → Grain G)
    (hv : Legal v) (hs : Legal s) :
    Minted (fun i => {X : (v i).Flag // X.On (s i)}) := by
  refine ((minted_sub (h := by exact fun I => hv I) v).tuples (fun i => (s i).index) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                          have q6 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Type)))
                                                                                          exact fun (q1 : Probe) => have q15 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El I)
                                                                                            (q5 : Plot q4) => have q7 := (@legal_auto _ _ _ q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty
                                                                                            (fixed ℝ)) q2 :); have q10 := (fun (q8 : NSA.Obj.El q2.obj) => @HFinset.pred._proof_1 (fixed ℝ) ((s (q4 q8)).points) :); have q11 := (Plot.app
                                                                                            (@Grain.legal_points G q2) (Plot.app (hs q2) q5) :); have q12 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.2) q7 q11 :);
                                                                                            have q13 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.2 → Prop) _ _ (fun i => HFinset.pred (s (q4 i)).points) q7
                                                                                            (@Transfer.Prog.plot_read _ _ _ _ _ _ q10 q12) :); (Transfer.Prog.plot_readType _ (fun ρ => Subtype ρ.2) q13 :) :);
                                                                                            (@plot_fun q1 (fun i => NSA.Obj.El I) (fun i x => Obj) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x =>
                                                                                               instLawElInternalSpaceDyn (GermKit.U.standard Type)) (fun i i_1 => Grain.index (s i_1)) q15 :))) (by 
                                                                     (set_option backward.isDefEq.respectTransparency false in
                                                                      rename_i qi1 _
                                                                      exact fun (q1 : NSA.Obj.El I) (q2 : Obj) (q3 : NSA.Obj.El q2 → Obj.Sub (v q1)) (q4 : Petit q3) => have q13 := (fun (q5 : Probe) => have q11 := (fun (q6 : Probe)
                                                                        (q7 : NSA.Obj.El (Arr q6.obj q5.obj)) (q8 : NSA.Obj.El q6.obj → NSA.Obj.El q2) (q9 : Plot q8) => @legal_auto _ _ _ (@Obj.instAllLegal G κ C) (v q1) q6 :); (@plot_fun q5
                                                                        (fun i => NSA.Obj.El q2) (fun i x => HX.Obj C) (internalSpace Dyn) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G κ C)
                                                                        (@zoneSpace G κ C))) (fun i => instLawElInternalSpaceDyn q2) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i i_1 => v q1) q11 :) :);
                                                                        have q14 := (Petit.of_knotted (@Knotted.const q2 (HX.Obj C) (v q1)) q13 :); (@Sub.rich_petit _ _ _ (@FullStock.toWealth _ _ _ qi1) _ _ _ q14 q4 :)))).retract
    (fun i => slotRepair (s i))
    (fun i X => ⟨fun k => X.1.cut ((s i).weight k), by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_cut J) (legal_auto (v i) J)) (legal_auto (↑X) J)) (Transfer.Prog.plot_read
      ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (legal_auto (Transfer.Prog.push
      ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) (HFinset.pred (s i).points)) J) ‹Plot x›))⟩) ?_ ?_ ?_
  · unfold slotRepair
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     let q5 : (Space.{1}) := internalSpace Dyn
     let q6 := C.zoneSpace
     let q16 := fixed ℝ
     have q38 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop))))
     let q39 := IPred q16
     let q40 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q16
     let q79 : (Space.{4}) := internalSpace Dyn
     let q82 := Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} q6 q6)
     have q109 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Type)))
     have q347 := @Grain.instSmallIndex G
     have q348 := @Grain.instNonemptyElIndex G
     have q349 := @Grain.weight_mod G
     have q350 := @congrArg Prop Prop
     have q351 := @Eq.symm Prop
     have q352 := @Grain.exists_weight_eq G
     have q353 := @Grain.lo_mem G
     have q354 := @Sub.le_join G κ C
     have q355 := @ival._proof_1 q16
     have q356 := @legal_auto _ _ _ q38
     have q357 := @legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) q16
     have q358 := @legal_auto _ _ _ (NSA.instAllLegalEl q16)
     have q359 := @Sub.instAllLegal G κ C
     exact fun (q1 : Obj) (q2 : NSA.Obj.El q1 → NSA.Obj.El I) (q3 : IsInternal q2) (q4 : (j : NSA.Obj.El q1) → { x : NSA.Obj.El (Grain.index (s (q2 j))) → Obj.Sub (v (q2 j)) // Legal x }) (q7 : Richly q4) => have q9 := (fun
       (q8 : NSA.Obj.El q1) => @Grain.instSmallIndex G (s (q2 q8)) :); have q11 := (fun (q10 : NSA.Obj.El q1) => @Grain.instNonemptyElIndex G (s (q2 q10)) :); have q13 := (fun (q12 : NSA.Obj.El q1) => @Grain.weight_mod G (s (q2 q12)) :);
       have q28 := (fun (q14 : NSA.Obj.El q1) => have q15 := (@Grain.instSmallIndex G (s (q2 q14)) :); have q17 := (@top_le_iff (Obj.Sub (v (q2 q14))) Sub.instPartialOrder Sub.instBoundedOrder.toOrderTop (Sub.join fun i => if Grain.weight
       (s (q2 q14)) i = Grain.lo (s (q2 q14)) then ⊤ else (q4 q14).val i) :); have q18 := (@congrArg _ Prop _ _ (fun _a => _a) (Eq.symm (propext q17)) :); have q19 := (Grain.exists_weight_eq (@Grain.lo_mem G (s (q2 q14))) :);
       have q23 := (@le_refl (Obj.Sub (v (q2 q14))) Sub.instPartialOrder.toPreorder ⊤ :); have q26 := (fun (q20 : NSA.Obj.El (Grain.index (s (q2 q14)))) (q21 : Grain.weight (s (q2 q14)) q20 = Grain.lo (s (q2 q14))) => have q22 := (@if_pos _
       (LinearOrder.toDecidableEq (Grain.weight (s (q2 q14)) q20) (Grain.lo (s (q2 q14)))) q21 (Obj.Sub (v (q2 q14))) ⊤ ((q4 q14).val q20) :); have q24 := (Eq.mpr (id (@congrArg _ Prop _ _ (fun _a => ⊤ ≤ _a) q22)) q23 :);
       have q25 := (@Sub.le_join _ κ C _ q15 (v (q2 q14)) (fun i => if Grain.weight (s (q2 q14)) i = Grain.lo (s (q2 q14)) then ⊤ else (q4 q14).val i) q20 :); (le_trans q24 q25 :) :); have q27 := (@Exists.casesOn _ _ (fun x => ⊤ ≤ Sub.join
       fun i => if Grain.weight (s (q2 q14)) i = Grain.lo (s (q2 q14)) then ⊤ else (q4 q14).val i) q19 q26 :); (Eq.mpr (id q18) q27 :) :); have q45 := (fun (q29 : NSA.Obj.El q1) (q30 : Probe) => have q43 := (fun (q31 : Probe)
       (q32 : NSA.Obj.El (Arr q31.obj q30.obj)) (q33 : NSA.Obj.El q31.obj → NSA.Obj.El (Grain.index (s (q2 q29)))) (q34 : Plot q33) => have q37 := (fun (q35 : NSA.Obj.El q31.obj) => @ival._proof_1 q16 (HFinset.pred (s (q2 q29)).points)
       (q33 q35) :); have q41 := (@legal_auto _ _ _ q38 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) q39 q40 (HFinset.pred (s (q2 q29)).points)) q31 :); have q42 := (@Transfer.Prog.plot_push _ _ (fun ρ => Subtype ρ.2)
       (fun i => ISub (HFinset.pred (s (q2 q29)).points)) _ _ q41 q34 :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q37 q42 :) :); (@plot_fun q30 (fun i => NSA.Obj.El (Grain.index (s (q2 q29)))) (fun i x => NSA.Obj.El q16) q5 q5 (fun i =>
       instLawElInternalSpaceDyn (Grain.index (s (q2 q29)))) (fun i x => instLawElInternalSpaceDyn q16) (fun i i_1 => ival i_1) q43 :) :); have q65 := (fun (q46 : NSA.Obj.El q1) (q47 : Probe) => have q61 := (@instAllLegalSubtypeLegal
       (NSA.Obj.El (Grain.index (s (q2 q46))) → Obj.Sub (v (q2 q46))) (Space.hom q5 q6) instLawForallHom :); have q63 := (fun (q48 : Probe) (q49 : NSA.Obj.El (Arr q48.obj q47.obj)) (q50 : NSA.Obj.El q48.obj → NSA.Obj.El (Grain.index (s
       (q2 q46)))) (q51 : Plot q50) => have q52 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) q16 q48 :); have q55 := (fun (q53 : NSA.Obj.El q48.obj) => @ival._proof_1 q16 (HFinset.pred (s (q2 q46)).points)
       (q50 q53) :); have q56 := (@legal_auto _ _ _ q38 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) q39 q40 (HFinset.pred (s (q2 q46)).points)) q48 :); have q57 := (@Transfer.Prog.plot_push _ _ (fun ρ => Subtype ρ.2)
       (fun i => ISub (HFinset.pred (s (q2 q46)).points)) _ _ q56 q51 :); have q58 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_internal_eq.{0} q48) q52) (fun i => Grain.weight (s (q2 q46)) (q50 i))
       (@Transfer.Prog.plot_read _ _ _ _ _ _ q55 q57) :); have q59 := (@legal_auto _ _ _ (NSA.instAllLegalEl q16) (Grain.lo (s (q2 q46))) q48 :); have q60 := (@legal_auto _ _ _ (@Sub.instAllLegal G κ C (v (q2 q46))) ⊤ q48 :);
       have q62 := (Plot.app (plot_val (@legal_auto _ _ _ q61 (q4 q46) q48)) q51 :); (plot_ite (Plot.app q58 q59) q60 q62 :) :); (@plot_fun q47 (fun i => NSA.Obj.El (Grain.index (s (q2 q46)))) (fun i x => Obj.Sub (v (q2 q46))) q5 q6
       (fun i => instLawElInternalSpaceDyn (Grain.index (s (q2 q46)))) (fun i x => Sub.instLawZoneSpace) (fun i i_1 => if Grain.weight (s (q2 q46)) i_1 = Grain.lo (s (q2 q46)) then ⊤ else (q4 q46).val i_1) q63 :) :); have q70 := (fun
       (q66 : NSA.Obj.El q1) (q67 : NSA.Obj.El q1) (q68 : q2 q66 ≍ q2 q67) => @Eq.ndrec (NSA.Obj.El I) (q2 q66) (fun a' => v (q2 q66) ≍ v a') (@HEq.refl (HX.Obj C) (v (q2 q66))) (q2 q67) (eq_of_heq q68) :); have q72 := (@Boxed.petit _ _
       (fun (q71 : NSA.Obj.El q1) => qi2) _ (IsInternal.boxed q3) (@Knotted.const q1 Obj I) :); have q73 := (RichMeta.Knot.plug (OnKernel.all q70) (Petit.knotted q72) :); have q84 := (fun (q74 : Probe) => have q81 := (fun (q75 : Probe)
       (q76 : NSA.Obj.El (Arr q75.obj q74.obj)) (q77 : NSA.Obj.El q75.obj → NSA.Obj.El q1) (q78 : Plot q77) => Plot.app (hv q75) (Plot.app (IsInternal.legal q3 q75) q78) :); (@plot_fun q74 (fun i => NSA.Obj.El q1) (fun i x =>
       HX.Obj C) q79 q82 (fun i => instLawElInternalSpaceDyn q1) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i i_1 => v (q2 i_1)) q81 :) :); have q90 := (fun (q85 : NSA.Obj.El q1) (q86 : NSA.Obj.El q1) (q87 : s (q2 q85) ≍ s
       (q2 q86)) => have q88 := (@HEq.refl (NSA.Obj.El (Grain.index (s (q2 q85))) → NSA.Obj.El q16) (Grain.weight (s (q2 q85))) :); (@Eq.ndrec (Grain G) (s (q2 q85)) (fun s' => Grain.weight (s (q2 q85)) ≍ Grain.weight s') q88 (s (q2 q86))
       (eq_of_heq q87) :) :); have q95 := (fun (q91 : NSA.Obj.El q1) (q92 : NSA.Obj.El q1) (q93 : q2 q91 ≍ q2 q92) => @Eq.ndrec (NSA.Obj.El I) (q2 q91) (fun a' => s (q2 q91) ≍ s a') (@HEq.refl (Grain G) (s (q2 q91))) (q2 q92)
       (eq_of_heq q93) :); have q96 := (RichMeta.Knot.plug (OnKernel.all q95) (Petit.knotted q72) :); have q123 := (fun (q97 : Probe) => have q121 := (fun (q98 : Probe) (q99 : NSA.Obj.El (Arr q98.obj q97.obj))
       (q100 : NSA.Obj.El q98.obj → NSA.Obj.El q1) (q101 : Plot q100) => have q119 := (fun (q102 : Probe) (q103 : NSA.Obj.El (Arr q102.obj q98.obj)) (q104 : (j : NSA.Obj.El q102.obj) → NSA.Obj.El (Grain.index (s (q2 (q100
       (ieval q103 j)))))) (q105 : Plot q104) => have q108 := (fun (q106 : NSA.Obj.El q102.obj) => @ival._proof_1 q16 (HFinset.pred (s (q2 (q100 (ieval q103 q106)))).points) (q104 q106) :); have q112 := (fun (q110 : NSA.Obj.El q102.obj) =>
       @HFinset.pred._proof_1 q16 ((s (q2 (q100 (ieval q103 q110)))).points) :); have q113 := (Plot.app (@legal_ieval_const q102.obj q98.obj q103 q102) (plot_id q102) :); have q114 := (Plot.app (IsInternal.legal q3 q102) (Plot.app
       (Plot.asLegal q101 q102) q113) :); have q115 := (Plot.app (@Grain.legal_points G q102) (Plot.app (hs q102) q114) :); have q116 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.2) (@legal_auto _ _ _ q109 q40 q102) q115 :);
       have q117 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.2 → Prop) _ _ (fun i => HFinset.pred (s (q2 (q100 (ieval q103 i)))).points) (@legal_auto _ _ _ q109 q40 q102) (@Transfer.Prog.plot_read _ _ _ _ _ _ q112 q116) :);
       have q118 := (@Transfer.Prog.plot_push _ _ (fun ρ => Subtype ρ.2) (fun i => ISub (HFinset.pred (s (q2 (q100 (ieval q103 i)))).points)) _ _ q117 q105 :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q108 q118 :) :); (@plot_fun q98 (fun i =>
       NSA.Obj.El (Grain.index (s (q2 (q100 i))))) (fun i x => NSA.Obj.El q16) q5 q5 (fun i => instLawElInternalSpaceDyn (Grain.index (s (q2 (q100 i))))) (fun i x => instLawElInternalSpaceDyn q16) (fun i i_1 => ival i_1) q119 :) :);
       (@plot_fun q97 (fun i => NSA.Obj.El q1) (fun i x => NSA.Obj.El (Grain.index (s (q2 x))) → NSA.Obj.El q16) q79 (Space.hom q5 q5) (fun i => instLawElInternalSpaceDyn q1) (fun i x => instLawForallHom) (fun i i_1 => Grain.weight (s
       (q2 i_1))) q121 :) :); have q124 := (Petit.of_knotted (RichMeta.Knot.plug (OnKernel.all q90) q96) q123 :); have q129 := (fun (q125 : NSA.Obj.El q1) (q126 : NSA.Obj.El q1) (q127 : s (q2 q125) ≍ s (q2 q126)) => @Eq.ndrec (Grain G) (s
       (q2 q125)) (fun s' => Grain.index (s (q2 q125)) ≍ Grain.index s') (@HEq.refl Obj (Grain.index (s (q2 q125)))) (s (q2 q126)) (eq_of_heq q127) :); have q144 := (fun (q130 : Probe) => have q142 := (fun (q131 : Probe) (q132 : NSA.Obj.El
       (Arr q131.obj q130.obj)) (q133 : NSA.Obj.El q131.obj → NSA.Obj.El q1) (q134 : Plot q133) => have q137 := (fun (q135 : NSA.Obj.El q131.obj) => @HFinset.pred._proof_1 q16 ((s (q2 (q133 q135))).points) :); have q138 := (Plot.app
       (hs q131) (Plot.app (IsInternal.legal q3 q131) q134) :); have q139 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.2) (@legal_auto _ _ _ q109 q40 q131) (Plot.app (@Grain.legal_points G q131) q138) :);
       have q140 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.2 → Prop) _ _ (fun i => HFinset.pred (s (q2 (q133 i))).points) (@legal_auto _ _ _ q109 q40 q131) (@Transfer.Prog.plot_read _ _ _ _ _ _ q137 q139) :);
       (Transfer.Prog.plot_readType _ (fun ρ => Subtype ρ.2) q140 :) :); (@plot_fun q130 (fun i => NSA.Obj.El q1) (fun i x => Obj) q79 (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn q1) (fun i x => instLawElInternalSpaceDyn
       (GermKit.U.standard Type)) (fun i i_1 => Grain.index (s (q2 i_1))) q142 :) :); have q145 := (Petit.of_knotted (RichMeta.Knot.plug (OnKernel.all q129) q96) q144 :); have q300 := (fun (q146 : Obj)
       (q147 : NSA.Obj.El q146 → NSA.Obj.El q1) (q148 : IsInternal q147) (q149 : (j : NSA.Obj.El q146) → NSA.Obj.El (Grain.index (s (q2 (q147 j))))) (q150 : Petit q149) => have q153 := (fun (q151 : NSA.Obj.El q146) => @ival._proof_1 q16
       (HFinset.pred (s (q2 (q147 q151))).points) (q149 q151) :); have q174 := (fun (q154 : NSA.Obj.El q146) (q155 : NSA.Obj.El q146) => let q157 := (ISub (HFinset.pred (s (q2 (q147 q154))).points) :); let q158 := (HFinset.pred (s (q2
       (q147 q155))).points :); fun (q156 : q157 ≍ ISub q158) => let q160 := (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) q39 q40 (HFinset.pred (s (q2 (q147 q154))).points) :); let q161 := (Transfer.Prog.push
       ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) q39 q40 q158 :); fun (q159 : q160 ≍ q161) (q162 : q149 q154 ≍ q149 q155) => have q172 := (fun (q163 : Transfer.Prog.Env ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)))
       (q164 : Transfer.Prog.Env ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop))) (q165 : q163 = q164) => have q170 := (fun (q166 : NSA.Obj.El q157) (q167 : NSA.Obj.El q157) (q168 : q166 ≍ q167) => @Eq.ndrec (NSA.Obj.El q157) q166 (fun x' =>
       Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) q157 q163 q166 ≍ Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) q157 q163 x') (@HEq.refl _ _) q167
       (eq_of_heq q168) :); (@Eq.ndrec _ _ (fun e' => ∀ (x x' : NSA.Obj.El q157), x ≍ x' → Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) q157 q163 x ≍ Transfer.Prog.push
       ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) q157 e' x') q170 _ q165 :) :); (@Eq.ndrec Obj q157 (fun I' => ∀ (e e' : Transfer.Prog.Env
       ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop))), e = e' → ∀ (x : NSA.Obj.El q157) (x' : NSA.Obj.El I'), x ≍ x' → Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) q157 e x ≍ Transfer.Prog.push
       ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) I' e' x') q172 (ISub q158) (eq_of_heq q156) q160 q161 (eq_of_heq q159) (q149 q154) (q149 q155) q162 :) :); have q175 := (@OnKernel.all.{3} q146 (fun i j => ISub
       (HFinset.pred (s (q2 (q147 i))).points) ≍ ISub (HFinset.pred (s (q2 (q147 j))).points) → Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) q39 q40 (HFinset.pred (s (q2 (q147 i))).points) ≍ Transfer.Prog.push
       ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) q39 q40 (HFinset.pred (s (q2 (q147 j))).points) → q149 i ≍ q149 j → Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (ISub (HFinset.pred (s (q2
       (q147 i))).points)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) q39 q40 (HFinset.pred (s (q2 (q147 i))).points)) (q149 i) ≍ Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ =>
       Subtype ρ.2) (ISub (HFinset.pred (s (q2 (q147 j))).points)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) q39 q40 (HFinset.pred (s (q2 (q147 j))).points)) (q149 j)) q174 :); have q181 := (fun
       (q176 : NSA.Obj.El q146) (q177 : NSA.Obj.El q146) => let q179 := (HFinset.pred (s (q2 (q147 q176))).points :); fun (q178 : q179 ≍ HFinset.pred (s (q2 (q147 q177))).points) => @Eq.ndrec (NSA.Obj.El q39) q179 (fun p' =>
       ISub q179 ≍ ISub p') (@HEq.refl Obj (ISub q179)) (HFinset.pred (s (q2 (q147 q177))).points) (eq_of_heq q178) :); have q182 := (@OnKernel.all.{3} q146 (fun i j => HFinset.pred (s (q2 (q147 i))).points ≍ HFinset.pred (s (q2
       (q147 j))).points → ISub (HFinset.pred (s (q2 (q147 i))).points) ≍ ISub (HFinset.pred (s (q2 (q147 j))).points)) q181 :); have q188 := (fun (q183 : NSA.Obj.El q146) (q184 : NSA.Obj.El q146) (q185 : (s (q2 (q147 q183))).points ≍ (s
       (q2 (q147 q184))).points) => have q186 := (@HEq.refl (NSA.Obj.El q39) (HFinset.pred (s (q2 (q147 q183))).points) :); (@Eq.ndrec (NSA.Obj.El (HFinset q16)) ((s (q2 (q147 q183))).points) (fun s' => HFinset.pred (s (q2
       (q147 q183))).points ≍ HFinset.pred s') q186 ((s (q2 (q147 q184))).points) (eq_of_heq q185) :) :); have q194 := (fun (q189 : NSA.Obj.El q146) (q190 : NSA.Obj.El q146) (q191 : s (q2 (q147 q189)) ≍ s (q2 (q147 q190))) =>
       have q192 := (@HEq.refl (NSA.Obj.El (HFinset q16)) ((s (q2 (q147 q189))).points) :); (@Eq.ndrec (Grain G) (s (q2 (q147 q189))) (fun self' => (s (q2 (q147 q189))).points ≍ self'.points) q192 (s (q2 (q147 q190)))
       (eq_of_heq q191) :) :); have q199 := (fun (q195 : NSA.Obj.El q146) (q196 : NSA.Obj.El q146) (q197 : q2 (q147 q195) ≍ q2 (q147 q196)) => @Eq.ndrec (NSA.Obj.El I) (q2 (q147 q195)) (fun a' => s (q2 (q147 q195)) ≍ s a') (@HEq.refl
       (Grain G) (s (q2 (q147 q195)))) (q2 (q147 q196)) (eq_of_heq q197) :); have q201 := (@Boxed.petit _ _ (fun (q200 : NSA.Obj.El q146) => qi2) _ (IsInternal.boxed (IsInternal.comp q3 q148)) (@Knotted.const q146 Obj I) :);
       have q202 := (RichMeta.Knot.plug (OnKernel.all q199) (Petit.knotted q201) :); have q203 := (RichMeta.Knot.plug (OnKernel.all q188) (RichMeta.Knot.plug (OnKernel.all q194) q202) :); have q204 := (RichMeta.Knot.plug q175
       (RichMeta.Knot.plug q182 q203) :); have q209 := (fun (q205 : NSA.Obj.El q146) (q206 : NSA.Obj.El q146) (q207 : HFinset.pred (s (q2 (q147 q205))).points ≍ HFinset.pred (s (q2 (q147 q206))).points) => @Eq.ndrec (NSA.Obj.El q39)
       (HFinset.pred (s (q2 (q147 q205))).points) (fun x' => Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) q39 q40 (HFinset.pred (s (q2 (q147 q205))).points) ≍ Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
       ρ.2 → Prop) q39 q40 x') (@HEq.refl _ _) (HFinset.pred (s (q2 (q147 q206))).points) (eq_of_heq q207) :); have q210 := (RichMeta.Knot.plug q204 (RichMeta.Knot.plug (OnKernel.all q209) q203) :); have q226 := (fun (q211 : Probe) =>
       have q224 := (fun (q212 : Probe) (q213 : NSA.Obj.El (Arr q212.obj q211.obj)) (q214 : NSA.Obj.El q212.obj → NSA.Obj.El q146) (q215 : Plot q214) => have q218 := (fun (q216 : NSA.Obj.El q212.obj) => @HFinset.pred._proof_1 q16 ((s (q2
       (q147 (q214 q216)))).points) :); have q219 := (Plot.app (IsInternal.legal q3 q212) (Plot.app (IsInternal.legal q148 q212) q215) :); have q220 := (Plot.app (@Grain.legal_points G q212) (Plot.app (hs q212) q219) :);
       have q221 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.2) (@legal_auto _ _ _ q109 q40 q212) q220 :); have q222 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.2 → Prop) _ _ (fun i => HFinset.pred (s (q2 (q147 (q214 i)))).points)
       (@legal_auto _ _ _ q109 q40 q212) (@Transfer.Prog.plot_read _ _ _ _ _ _ q218 q221) :); (@Transfer.Prog.plot_push _ _ (fun ρ => Subtype ρ.2) (fun i => ISub (HFinset.pred (s (q2 (q147 (q214 i)))).points)) _ _ q222 (Plot.app
       (Petit.legal q150 q212) q215) :) :); (@plot_fun q211 (fun i => NSA.Obj.El q146) (fun i x => Transfer.Prog.Env ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2)) q79 (internalSpace Dyn) (fun i =>
       instLawElInternalSpaceDyn q146) (fun i x => instLawElInternalSpaceDyn (fixed (Option ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2)))) (fun i i_1 => Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop))
       (fun ρ => Subtype ρ.2) (ISub (HFinset.pred (s (q2 (q147 i_1))).points)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) q39 q40 (HFinset.pred (s (q2 (q147 i_1))).points)) (q149 i_1)) q224 :) :);
       have q227 := (Petit.of_knotted (RichMeta.Knot.plug q210 (Petit.knotted q150)) q226 :); have q228 := (@Knotted.const q146 Obj (fixed (Option ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2))) :);
       have q229 := (@RichMeta.boxed_read _ _ _ _ _ _ q153 (Boxed.internal (Petit.boxed q227 q228)) :); have q231 := (fun (q230 : NSA.Obj.El q146) => @Grain.lo._proof_1 G (s (q2 (q147 q230))) :); have q232 := (@isInternal_const q146 (fixed
       (Option Unit)) Transfer.Prog.empty :); have q242 := (fun (q233 : Probe) => have q240 := (fun (q234 : Probe) (q235 : NSA.Obj.El (Arr q234.obj q233.obj)) (q236 : NSA.Obj.El q234.obj → NSA.Obj.El q146) (q237 : Plot q236) =>
       have q238 := (Plot.app (IsInternal.legal q3 q234) (Plot.app (IsInternal.legal q148 q234) q237) :); (Plot.app (@Grain.legal_points G q234) (Plot.app (hs q234) q238) :) :); (@plot_fun q233 (fun i => NSA.Obj.El q146) (fun i x =>
       NSA.Obj.El (HFinset q16)) q79 q5 (fun i => instLawElInternalSpaceDyn q146) (fun i x => instLawElInternalSpaceDyn (HFinset q16)) (fun i i_1 => (s (q2 (q147 i_1))).points) q240 :) :); have q243 := (Petit.of_knotted (RichMeta.Knot.plug
       (OnKernel.all q194) q202) q242 :); have q244 := (Petit.boxed q243 (@Knotted.const q146 Obj (HFinset q16)) :); have q245 := (RichMeta.internal_push _ (fun ρ => Finset ℝ) q232 q244 :); have q246 := (@Boxed.eq_pred _ _ (fun i =>
       Grain.weight (s (q2 (q147 i))) (q149 i)) (fun i => Grain.lo (s (q2 (q147 i)))) q229 (@RichMeta.boxed_read _ _ _ _ _ _ q231 q245) :); have q251 := (fun (q247 : NSA.Obj.El q146) (q248 : NSA.Obj.El q146) (q249 : q2 (q147 q247) ≍ q2
       (q147 q248)) => @Eq.ndrec (NSA.Obj.El I) (q2 (q147 q247)) (fun a' => v (q2 (q147 q247)) ≍ v a') (@HEq.refl (HX.Obj C) (v (q2 (q147 q247)))) (q2 (q147 q248)) (eq_of_heq q249) :); have q252 := (RichMeta.Knot.plug (OnKernel.all q251)
       (Petit.knotted q201) :); have q261 := (fun (q253 : Probe) => have q259 := (fun (q254 : Probe) (q255 : NSA.Obj.El (Arr q254.obj q253.obj)) (q256 : NSA.Obj.El q254.obj → NSA.Obj.El q146) (q257 : Plot q256) => have q258 := (Plot.app
       (IsInternal.legal q3 q254) (Plot.app (IsInternal.legal q148 q254) q257) :); (Plot.app (hv q254) q258 :) :); (@plot_fun q253 (fun i => NSA.Obj.El q146) (fun i x => HX.Obj C) q79 q82 (fun i => instLawElInternalSpaceDyn q146)
       (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i i_1 => v (q2 (q147 i_1))) q259 :) :); have q273 := (fun (q262 : NSA.Obj.El q146) (q263 : NSA.Obj.El q146) (q264 : Obj.Sub (v (q2 (q147 q262))) ≍ Obj.Sub (v (q2 (q147 q263))))
       (q265 : HEq (α := Top (Obj.Sub (v (q2 (q147 q262))))) Sub.instTop (β := Top (Obj.Sub (v (q2 (q147 q263))))) Sub.instTop) => have q271 := (fun (q266 : Top (Obj.Sub (v (q2 (q147 q262))))) (q267 : Top (Obj.Sub (v (q2 (q147 q262)))))
       (q268 : q266 ≍ q267) => have q269 := (@HEq.refl (Obj.Sub (v (q2 (q147 q262)))) (@Top.top (Obj.Sub (v (q2 (q147 q262)))) q266) :); (@Eq.ndrec (Top (Obj.Sub (v (q2 (q147 q262))))) q266 (fun (self' : Top (Obj.Sub (v (q2
       (q147 q262))))) => @HEq (Obj.Sub (v (q2 (q147 q262)))) (@Top.top (Obj.Sub (v (q2 (q147 q262)))) q266) (Obj.Sub (v (q2 (q147 q262)))) ⊤) q269 q267 (eq_of_heq q268) :) :); (@Eq.ndrec (Type 1) (Obj.Sub (v (q2 (q147 q262)))) (fun
       (α' : Type 1) => ∀ (self : Top (Obj.Sub (v (q2 (q147 q262))))) (self' : Top α'), self ≍ self' → HEq (α := Obj.Sub (v (q2 (q147 q262)))) ⊤ (β := α') ⊤) q271 (Obj.Sub (v (q2 (q147 q263))))
       (eq_of_heq q264) Sub.instTop Sub.instTop q265 :) :); have q279 := (fun (q274 : NSA.Obj.El q146) (q275 : NSA.Obj.El q146) (q276 : v (q2 (q147 q274)) ≍ v (q2 (q147 q275))) => have q277 := (@HEq.refl (Type 1) (Obj.Sub (v (q2
       (q147 q274)))) :); (@Eq.ndrec (HX.Obj C) (v (q2 (q147 q274))) (fun X' => Obj.Sub (v (q2 (q147 q274))) ≍ Obj.Sub X') q277 (v (q2 (q147 q275))) (eq_of_heq q276) :) :); have q280 := (RichMeta.Knot.plug (OnKernel.all q273)
       (RichMeta.Knot.plug (OnKernel.all q279) q252) :); have q286 := (fun (q281 : NSA.Obj.El q146) (q282 : NSA.Obj.El q146) (q283 : v (q2 (q147 q281)) ≍ v (q2 (q147 q282))) => have q284 := (@HEq.refl (Top (Obj.Sub (v (q2
       (q147 q281))))) Sub.instTop :); (@Eq.ndrec (HX.Obj C) (v (q2 (q147 q281))) (fun (X' : HX.Obj C) => HEq (α := Top (Obj.Sub (v (q2 (q147 q281))))) Sub.instTop (β := Top (Obj.Sub X')) Sub.instTop) q284 (v (q2 (q147 q282)))
       (eq_of_heq q283) :) :); have q287 := (RichMeta.Knot.plug q280 (RichMeta.Knot.plug (OnKernel.all q286) q252) :); have q297 := (fun (q288 : Probe) => have q295 := (fun (q289 : Probe) (q290 : NSA.Obj.El (Arr q289.obj q288.obj))
       (q291 : NSA.Obj.El q289.obj → NSA.Obj.El q146) (q292 : Plot q291) => have q293 := (Plot.app (IsInternal.legal q3 q289) (Plot.app (IsInternal.legal q148 q289) q292) :); (Plot.app (@Sub.legal_top G κ C q289) (Plot.app
       (hv q289) q293) :) :); (@plot_fun q288 (fun i => NSA.Obj.El q146) (fun i x => Obj.Sub (v (q2 (q147 x)))) q79 q6 (fun i => instLawElInternalSpaceDyn q146) (fun i x => Sub.instLawZoneSpace) (fun i i_1 => ⊤) q295 :) :);
       have q298 := (@Sub.rich_petit _ _ _ (@FullStock.toWealth _ _ _ qi1) _ _ _ (Petit.of_knotted q252 q261) (Petit.of_knotted q287 q297) :); have q299 := (Richly.eval (@Richly.subtype_val q146 _ _ _ _ _ _ _
       (@Richly.pull q1 q146 _ _ _ _ _ q4 q7 q147 q148)) q150 :); (Richly.ifRule _ _ _ q246 q298 q299 :) :); have q301 := (@Richly.tuple _ _ (fun i k => Obj.Sub (v (q2 i))) q6 (fun i k => Sub.instLawZoneSpace) (rzoneSpace C) (fun i k =>
       instRLawSubRzoneSpace) (fun i k => if Grain.weight (s (q2 i)) k = Grain.lo (s (q2 i)) then ⊤ else (q4 i).val k) q145 q300 :); have q302 := (@rich_span _ _ _ (@FullStock.toWealth _ _ _ qi1) _ _ _ q9 q11 _ _ q13 q28 q45 q65
       (Petit.of_knotted q73 q84) q124 q301 :); have q360 : (∀ (q303 : NSA.Obj.El q1), On (span (Grain.weight (s (q2 q303))) (fun i => if Grain.weight (s (q2 q303)) i = Grain.lo (s (q2 q303)) then ⊤ else (q4 q303).val i) q349 (Eq.mpr (id
                                                  (q350 (fun _a => _a) (q351 (propext top_le_iff)))) (Exists.casesOn (q352 (q353 (s (q2 q303)))) fun i e => le_trans (Eq.mpr (id (congrArg (fun _a => ⊤ ≤ _a) (if_pos e))) (le_refl ⊤)) (q354
                                                  (fun i => if Grain.weight (s (q2 q303)) i = Grain.lo (s (q2 q303)) then ⊤ else (q4 q303).val i) i))) (fun I => plot_fun fun J r x a => Transfer.Prog.plot_read
                                                  ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.val) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ =>
                                                  Subtype ρ.2) (q356 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) q39 q40 (HFinset.pred (s (q2 q303)).points)) J) a)) fun I => plot_fun fun J r x a => plot_ite (Plot.app
                                                  (Plot.app (Plot.app (legal_internal_eq J) (q357 J)) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.val)
                                                  (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (q356 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) q39 q40 (HFinset.pred
                                                  (s (q2 q303)).points)) J) a))) (q358 (Grain.lo (s (q2 q303))) J)) (legal_auto ⊤ J) (Plot.app (plot_val (legal_auto (q4 q303) J)) a)) (s (q2 q303))) := (fun (q303 : NSA.Obj.El q1) =>
       have q304 := (@Grain.instSmallIndex G (s (q2 q303)) :); have q305 := (@top_le_iff (Obj.Sub (v (q2 q303))) Sub.instPartialOrder Sub.instBoundedOrder.toOrderTop (Sub.join fun i => if Grain.weight (s (q2 q303)) i = Grain.lo (s
       (q2 q303)) then ⊤ else (q4 q303).val i) :); have q306 := (@congrArg _ Prop _ _ (fun _a => _a) (Eq.symm (propext q305)) :); have q307 := (Grain.exists_weight_eq (@Grain.lo_mem G (s (q2 q303))) :); have q312 := (@le_refl (Obj.Sub (v
       (q2 q303))) Sub.instPartialOrder.toPreorder ⊤ :); have q314 := (fun (q308 : NSA.Obj.El (Grain.index (s (q2 q303)))) (q309 : Grain.weight (s (q2 q303)) q308 = Grain.lo (s (q2 q303))) => have q310 := (@if_pos _
       (LinearOrder.toDecidableEq (Grain.weight (s (q2 q303)) q308) (Grain.lo (s (q2 q303)))) q309 (Obj.Sub (v (q2 q303))) ⊤ ((q4 q303).val q308) :); have q311 := (id (@congrArg _ Prop _ _ (fun _a => ⊤ ≤ _a) q310) :);
       have q313 := (@Sub.le_join _ κ C _ q304 (v (q2 q303)) (fun i => if Grain.weight (s (q2 q303)) i = Grain.lo (s (q2 q303)) then ⊤ else (q4 q303).val i) q308 :); (le_trans (Eq.mpr q311 q312) q313 :) :); have q315 := (@Exists.casesOn _ _
       (fun x => ⊤ ≤ Sub.join fun i => if Grain.weight (s (q2 q303)) i = Grain.lo (s (q2 q303)) then ⊤ else (q4 q303).val i) q307 q314 :); let q322 := (HFinset.pred (s (q2 q303)).points :); let q324 := (Transfer.Prog.push
       ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) q39 q40 q322 :); have q328 := (fun (q316 : Probe) => have q326 := (fun (q317 : Probe) (q318 : NSA.Obj.El (Arr q317.obj q316.obj)) (q319 : NSA.Obj.El q317.obj → NSA.Obj.El (Grain.index (s
       (q2 q303)))) (q320 : Plot q319) => have q323 := (fun (q321 : NSA.Obj.El q317.obj) => @ival._proof_1 q16 q322 (q319 q321) :); have q325 := (@Transfer.Prog.plot_push _ _ (fun ρ => Subtype ρ.2) (fun i => ISub q322) _ _
       (@legal_auto _ _ _ q38 q324 q317) q320 :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q323 q325 :) :); (@plot_fun q316 (fun i => NSA.Obj.El (Grain.index (s (q2 q303)))) (fun i x => NSA.Obj.El q16) q5 q5 (fun i => instLawElInternalSpaceDyn
       (Grain.index (s (q2 q303)))) (fun i x => instLawElInternalSpaceDyn q16) (fun i i_1 => ival i_1) q326 :) :); have q341 := (@instAllLegalSubtypeLegal (NSA.Obj.El (Grain.index (s (q2 q303))) → Obj.Sub (v (q2 q303)))
       (Space.hom q5 q6) instLawForallHom :); have q345 := (fun (q329 : Probe) => have q343 := (fun (q330 : Probe) (q331 : NSA.Obj.El (Arr q330.obj q329.obj)) (q332 : NSA.Obj.El q330.obj → NSA.Obj.El (Grain.index (s (q2 q303))))
       (q333 : Plot q332) => have q334 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) q16 q330 :); have q336 := (fun (q335 : NSA.Obj.El q330.obj) => @ival._proof_1 q16 q322 (q332 q335) :);
       have q337 := (@Transfer.Prog.plot_push _ _ (fun ρ => Subtype ρ.2) (fun i => ISub q322) _ _ (@legal_auto _ _ _ q38 q324 q330) q333 :); have q338 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_internal_eq.{0} q330) q334) (fun i =>
       Grain.weight (s (q2 q303)) (q332 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q336 q337) :); have q339 := (@legal_auto _ _ _ (NSA.instAllLegalEl q16) (Grain.lo (s (q2 q303))) q330 :); have q340 := (@legal_auto _ _ _
       (@Sub.instAllLegal G κ C (v (q2 q303))) ⊤ q330 :); have q342 := (Plot.app (plot_val (@legal_auto _ _ _ q341 (q4 q303) q330)) q333 :); (plot_ite (Plot.app q338 q339) q340 q342 :) :); (@plot_fun q329 (fun i => NSA.Obj.El (Grain.index
       (s (q2 q303)))) (fun i x => Obj.Sub (v (q2 q303))) q5 q6 (fun i => instLawElInternalSpaceDyn (Grain.index (s (q2 q303)))) (fun i x => Sub.instLawZoneSpace) (fun i i_1 => if Grain.weight (s (q2 q303)) i_1 = Grain.lo (s
       (q2 q303)) then ⊤ else (q4 q303).val i_1) q343 :) :); (@span_on _ _ _ _ _ (@Grain.instSmallIndex G (s (q2 q303))) _ _ (@Grain.instNonemptyElIndex G (s (q2 q303))) _ (@Grain.weight_mem G (s (q2 q303))) (@Grain.weight_mod G (s
       (q2 q303))) (Eq.mpr (id q306) q315) q328 q345 :) :); (@Richly.subtype _ _ _ _ _ _ (fun i X => On X (s (q2 i))) _ q302 q360 :))
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q24 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Type)))
     let q25 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)
     have q97 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop))))
     exact fun (q1 : Obj) (q2 : NSA.Obj.El q1 → NSA.Obj.El I) (q3 : IsInternal q2) (q4 : (j : NSA.Obj.El q1) → { X : Flag (v (q2 j)) // On X (s (q2 j)) }) (q5 : Richly q4) => have q10 := (fun (q6 : NSA.Obj.El q1) (q7 : NSA.Obj.El q1)
       (q8 : s (q2 q6) ≍ s (q2 q7)) => @Eq.ndrec (Grain G) (s (q2 q6)) (fun s' => Grain.index (s (q2 q6)) ≍ Grain.index s') (@HEq.refl Obj (Grain.index (s (q2 q6)))) (s (q2 q7)) (eq_of_heq q8) :); have q15 := (fun (q11 : NSA.Obj.El q1)
       (q12 : NSA.Obj.El q1) (q13 : q2 q11 ≍ q2 q12) => @Eq.ndrec (NSA.Obj.El I) (q2 q11) (fun a' => s (q2 q11) ≍ s a') (@HEq.refl (Grain G) (s (q2 q11))) (q2 q12) (eq_of_heq q13) :); have q17 := (@Boxed.petit _ _ (fun
       (q16 : NSA.Obj.El q1) => qi1) _ (IsInternal.boxed q3) (@Knotted.const q1 Obj I) :); have q18 := (RichMeta.Knot.plug (OnKernel.all q15) (Petit.knotted q17) :); have q35 := (fun (q19 : Probe) => have q33 := (fun (q20 : Probe)
       (q21 : NSA.Obj.El (Arr q20.obj q19.obj)) (q22 : NSA.Obj.El q20.obj → NSA.Obj.El q1) (q23 : Plot q22) => have q28 := (fun (q26 : NSA.Obj.El q20.obj) => @HFinset.pred._proof_1 (fixed ℝ) ((s (q2 (q22 q26))).points) :);
       have q29 := (Plot.app (hs q20) (Plot.app (IsInternal.legal q3 q20) q23) :); have q30 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.2) (@legal_auto _ _ _ q24 q25 q20) (Plot.app (@Grain.legal_points G q20) q29) :);
       have q31 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.2 → Prop) _ _ (fun i => HFinset.pred (s (q2 (q22 i))).points) (@legal_auto _ _ _ q24 q25 q20) (@Transfer.Prog.plot_read _ _ _ _ _ _ q28 q30) :); (Transfer.Prog.plot_readType _
       (fun ρ => Subtype ρ.2) q31 :) :); (@plot_fun q19 (fun i => NSA.Obj.El q1) (fun i x => Obj) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn q1) (fun i x => instLawElInternalSpaceDyn
       (GermKit.U.standard Type)) (fun i i_1 => Grain.index (s (q2 i_1))) q33 :) :); have q36 := (Petit.of_knotted (RichMeta.Knot.plug (OnKernel.all q10) q18) q35 :); have q83 := (fun (q37 : Obj) (q38 : NSA.Obj.El q37 → NSA.Obj.El q1)
       (q39 : IsInternal q38) (q40 : (j : NSA.Obj.El q37) → NSA.Obj.El (Grain.index (s (q2 (q38 j))))) (q41 : Petit q40) => have q53 := (fun (q42 : NSA.Obj.El q37) (q43 : NSA.Obj.El q37) (q44 : s (q2 (q38 q42)) ≍ s (q2 (q38 q43)))
       (q45 : q40 q42 ≍ q40 q43) => have q51 := (fun (q46 : NSA.Obj.El (Grain.index (s (q2 (q38 q42))))) (q47 : NSA.Obj.El (Grain.index (s (q2 (q38 q42))))) (q48 : q46 ≍ q47) => have q49 := (@HEq.refl (NSA.Obj.El (fixed ℝ)) (Grain.weight (s
       (q2 (q38 q42))) q46) :); (@Eq.ndrec (NSA.Obj.El (Grain.index (s (q2 (q38 q42))))) q46 (fun i' => Grain.weight (s (q2 (q38 q42))) q46 ≍ Grain.weight (s (q2 (q38 q42))) i') q49 q47 (eq_of_heq q48) :) :); (@Eq.ndrec (Grain G) (s (q2
       (q38 q42))) (fun s' => ∀ (i : NSA.Obj.El (Grain.index (s (q2 (q38 q42))))) (i' : NSA.Obj.El (Grain.index s')), i ≍ i' → Grain.weight (s (q2 (q38 q42))) i ≍ Grain.weight s' i') q51 (s (q2 (q38 q43))) (eq_of_heq q44) (q40 q42)
       (q40 q43) q45 :) :); have q58 := (fun (q54 : NSA.Obj.El q37) (q55 : NSA.Obj.El q37) (q56 : q2 (q38 q54) ≍ q2 (q38 q55)) => @Eq.ndrec (NSA.Obj.El I) (q2 (q38 q54)) (fun a' => s (q2 (q38 q54)) ≍ s a') (@HEq.refl (Grain G) (s (q2
       (q38 q54)))) (q2 (q38 q55)) (eq_of_heq q56) :); have q60 := (@Boxed.petit _ _ (fun (q59 : NSA.Obj.El q37) => qi1) _ (IsInternal.boxed (IsInternal.comp q3 q39)) (@Knotted.const q37 Obj I) :); have q61 := (RichMeta.Knot.plug
       (OnKernel.all q58) (Petit.knotted q60) :); have q62 := (RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q53) q61) (Petit.knotted q41) :); have q81 := (fun (q63 : Probe) => have q79 := (fun (q64 : Probe) (q65 : NSA.Obj.El
       (Arr q64.obj q63.obj)) (q66 : NSA.Obj.El q64.obj → NSA.Obj.El q37) (q67 : Plot q66) => have q70 := (fun (q68 : NSA.Obj.El q64.obj) => @ival._proof_1 (fixed ℝ) (HFinset.pred (s (q2 (q38 (q66 q68)))).points) (q40 (q66 q68)) :);
       have q73 := (fun (q71 : NSA.Obj.El q64.obj) => @HFinset.pred._proof_1 (fixed ℝ) ((s (q2 (q38 (q66 q71)))).points) :); have q74 := (Plot.app (IsInternal.legal q3 q64) (Plot.app (IsInternal.legal q39 q64) q67) :); have q75 := (Plot.app
       (@Grain.legal_points G q64) (Plot.app (hs q64) q74) :); have q76 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.2) (@legal_auto _ _ _ q24 q25 q64) q75 :); have q77 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.2 → Prop) _ _
       (fun i => HFinset.pred (s (q2 (q38 (q66 i)))).points) (@legal_auto _ _ _ q24 q25 q64) (@Transfer.Prog.plot_read _ _ _ _ _ _ q73 q76) :); have q78 := (@Transfer.Prog.plot_push _ _ (fun ρ => Subtype ρ.2) (fun i => ISub (HFinset.pred (s
       (q2 (q38 (q66 i)))).points)) _ _ q77 (Plot.app (Petit.legal q41 q64) q67) :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q70 q78 :) :); (@plot_fun q63 (fun i => NSA.Obj.El q37) (fun i x => NSA.Obj.El (fixed ℝ)) (internalSpace Dyn)
       (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn q37) (fun i x => instLawElInternalSpaceDyn (fixed ℝ)) (fun i i_1 => Grain.weight (s (q2 (q38 i_1))) (q40 i_1)) q79 :) :); (rich_cut_apply (Richly.subtype_val
       (Richly.pull q5 _ q39)) (Petit.of_knotted q62 q81) :) :); have q84 := (@Richly.tuple _ _ (fun i k => Obj.Sub (v (q2 i))) C.zoneSpace (fun i k => Sub.instLawZoneSpace) (rzoneSpace C) (fun i k => instRLawSubRzoneSpace) (fun i k =>
       (q4 i).val.cut (Grain.weight (s (q2 i)) k)) q36 q83 :); have q103 := (fun (q85 : NSA.Obj.El q1) (q86 : Probe) => have q101 := (fun (q87 : Probe) (q88 : NSA.Obj.El (Arr q87.obj q86.obj)) (q89 : NSA.Obj.El q87.obj → NSA.Obj.El
       (Grain.index (s (q2 q85)))) (q90 : Plot q89) => have q91 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) (v (q2 q85)) q87 :); have q92 := (@legal_auto _ _ _ (@instAllLegal G κ C (v (q2 q85))) ((q4 q85).val) q87 :);
       have q93 := (Plot.app (Plot.app (@legal_cut G κ C q87) q91) q92 :); have q96 := (fun (q94 : NSA.Obj.El q87.obj) => @ival._proof_1 (fixed ℝ) (HFinset.pred (s (q2 q85)).points) (q89 q94) :); have q98 := (@legal_auto _ _ _ q97
       (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (fixed ℝ)) q25 (HFinset.pred (s (q2 q85)).points)) q87 :); have q99 := (@Transfer.Prog.plot_push _ _ (fun ρ => Subtype ρ.2) (fun i => ISub (HFinset.pred (s
       (q2 q85)).points)) _ _ q98 q90 :); (@Plot.app _ _ _ _ _ _ _ _ q93 (fun i => Grain.weight (s (q2 q85)) (q89 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q96 q99) :) :); (@plot_fun q86 (fun i => NSA.Obj.El (Grain.index (s (q2 q85))))
       (fun i x => Obj.Sub (v (q2 q85))) (internalSpace Dyn) C.zoneSpace (fun i => instLawElInternalSpaceDyn (Grain.index (s (q2 q85)))) (fun i x => Sub.instLawZoneSpace) (fun i k => (q4 q85).val.cut (Grain.weight (s
       (q2 q85)) k)) q101 :) :); (@Richly.subtype _ _ _ _ _ _ (fun i x => Legal x) _ q84 q103 :))
  · intro i X
    exact Subtype.ext (On.repair X.2)

theorem minted_on_petit (v : I → C.Obj) (s : I → Grain G)
    (hv : Petit v) (hs : Petit s) :
    Minted (fun i => {X : (v i).Flag // X.On (s i)}) := by
  (suffices q0 : ∀ (P : Probe) (r : NSA.Obj.El (Arr P.obj I)) (f : NSA.Obj.El (Arr I P.obj)), Minted fun (i : NSA.Obj.El I) => { X : Flag (v (ieval r (ieval f i))) // On X (s (ieval r (ieval f i))) } from (by
      set_option backward.isDefEq.respectTransparency false in
      have q3 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) => trivial
      have q4 := OnKernel.and (Petit.knotted hs) (OnKernel.all q3)
      have q5 := OnKernel.factor (OnKernel.and (@Petit.knotted I _ _ _ v hv) q4)
      have q27 := fun (q6 : Probe) (q7 : ∃ (u : NSA.Obj.El (Arr q6.obj I)) (r : NSA.Obj.El (Arr I q6.obj)), ∀ (i : NSA.Obj.El I), v (ieval u (ieval r i)) ≍ v i ∧ s (ieval u (ieval r i)) ≍ s i ∧ True) => have q25 := (fun (q8 : NSA.Obj.El
        (Arr q6.obj I)) (q9 : ∃ r, ∀ (i : NSA.Obj.El I), v (ieval q8 (ieval r i)) ≍ v i ∧ s (ieval q8 (ieval r i)) ≍ s i ∧ True) => have q23 := (fun (q10 : NSA.Obj.El (Arr I q6.obj)) (q11 : ∀ (i : NSA.Obj.El I), v (ieval q8
        (ieval q10 i)) ≍ v i ∧ s (ieval q8 (ieval q10 i)) ≍ s i ∧ True) => have q17 := (fun (q12 : NSA.Obj.El I → Grain G) (q13 : NSA.Obj.El I → Grain G) (q14 : q12 = q13) => have q15 := (@HEq.refl Prop (Minted fun (i : NSA.Obj.El I) =>
        { X : Flag (v (ieval q8 (ieval q10 i))) // On X (q12 i) }) :); (@Eq.ndrec (NSA.Obj.El I → Grain G) q12 (fun (s' : NSA.Obj.El I → Grain G) => (Minted fun (i : NSA.Obj.El I) =>
        { X : Flag (v (ieval q8 (ieval q10 i))) // On X (q12 i) }) ≍ Minted fun (i : NSA.Obj.El I) => { X : Flag (v (ieval q8 (ieval q10 i))) // On X (s' i) }) q15 q13 q14 :) :); have q19 := (hoistAux (fun (q18 : NSA.Obj.El I) => And.left
        (q11 q18)) :); have q21 := (fun (q20 : NSA.Obj.El I) => And.left (And.right (q11 q20)) :); have q22 := (@Eq.ndrec (NSA.Obj.El I → HX.Obj C) (fun i => v (ieval q8 (ieval q10 i))) (fun (v' : NSA.Obj.El I → HX.Obj C) =>
        ∀ (s s' : NSA.Obj.El I → Grain G), s = s' → (Minted fun (i : NSA.Obj.El I) => { X : Flag (v (ieval q8 (ieval q10 i))) // On X (s i) }) ≍ Minted fun (i : NSA.Obj.El I) => { X : Flag (v' i) // On X (s' i) }) q17 v (eq_of_heq q19)
        (fun i => s (ieval q8 (ieval q10 i))) s (eq_of_heq (hoistAux q21)) :); (Eq.mp (eq_of_heq q22) (q0 q6 q8 q10) :) :); (@Exists.casesOn _ _ (fun (x : ∃ (r : NSA.Obj.El (Arr I q6.obj)), ∀ (i : NSA.Obj.El I), v (ieval q8
        (ieval r i)) ≍ v i ∧ s (ieval q8 (ieval r i)) ≍ s i ∧ True) => Minted fun (i : NSA.Obj.El I) => { X : Flag (v i) // On X (s i) }) q9 q23 :) :);
        (@Exists.casesOn _ _ (fun (x : ∃ (u : NSA.Obj.El (Arr q6.obj I)) (r : NSA.Obj.El (Arr I q6.obj)), ∀ (i : NSA.Obj.El I), v (ieval u (ieval r i)) ≍ v i ∧ s (ieval u (ieval r i)) ≍ s i ∧ True) => Minted fun (i : NSA.Obj.El I) =>
           { X : Flag (v i) // On X (s i) }) q7 q25 :)
      exact @Exists.casesOn _ _ (fun (x : ∃ (P : Probe) (u : NSA.Obj.El (Arr P.obj I)) (r : NSA.Obj.El (Arr I P.obj)), ∀ (i : NSA.Obj.El I), v (ieval u (ieval r i)) ≍ v i ∧ s (ieval u (ieval r i)) ≍ s i ∧ True) => Minted fun
        (i : NSA.Obj.El I) => { X : Flag (v i) // On X (s i) }) q5 q27); intro P r f)
  exact (minted_on (fun i => v (r i)) (fun i => s (r i)) (by (set_option backward.isDefEq.respectTransparency false in
                                                              exact fun (q1 : Probe) => have q7 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El P.obj) (q5 : Plot q4) => Plot.app
                                                                (Petit.legal hv q2) (Plot.app (@legal_ieval_const P.obj I r q2) q5) :);
                                                                (@plot_fun q1 (fun i => NSA.Obj.El P.obj) (fun i x => HX.Obj C) (internalSpace Dyn) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G κ C)
                                                                   (@zoneSpace G κ C))) (fun i => instLawElInternalSpaceDyn P.obj) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i i_1 => v (ieval r i_1)) q7 :))) (by 
                                                                       (set_option backward.isDefEq.respectTransparency false in
                                                                        exact fun (q1 : Probe) => have q7 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El P.obj) (q5 : Plot q4) => Plot.app
                                                                          (Petit.legal hs q2) (Plot.app (@legal_ieval_const P.obj I r q2) q5) :);
                                                                          (@plot_fun q1 (fun i => NSA.Obj.El P.obj) (fun i x => Grain G) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn P.obj) (fun i x =>
                                                                             Grain.instLawInternalSpaceDyn) (fun i i_1 => s (ieval r i_1)) q7 :)))).pull
                                                                                  (hf := by (set_option backward.isDefEq.respectTransparency false in
                                                                                   have q45 := fun (q1 : ShelfModel.Stage) => have q43 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : NSA.Rep q1 I q2) =>
                                                                                     have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                                     have q41 := (fun (q4 : ShelfModel.Sample → Type 3) (q5 : NSA.Rep q1 P.obj q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                                                     (GermKit.U.standard (Type 3)) _ P.obj _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q40 := (fun
                                                                                     (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → q4 (q9.run i)) (q11 : NSA.Rep q9.stage f q10) => have q12 := (Transfer.Prog.models_push _
                                                                                     (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :);
                                                                                     have q13 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q4 (q9.run i)) q12 (Rep.reidx q5 q9) :);
                                                                                     have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q34 := (fun (q15 : NSA.Obj.El (Arr I P.obj)) (q16 : Reidx q9.stage)
                                                                                     (q17 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run i)) → q4 (q9.run (q16.run i))) (q18 : NSA.Rep q16.stage q15 q17) => have q32 := (fun
                                                                                     (q19 : NSA.Obj.El I) (q20 : Reidx q16.stage) (q21 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run (q20.run i)))) (q22 : NSA.Rep q20.stage q19 q21) =>
                                                                                     have q23 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q9.run (q16.run (q20.run i))))
                                                                                     (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q16) q20) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                                                     (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q4 (q9.run (q16.run (q20.run i)))) q23 (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q16) q20) :);
                                                                                     have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I P.obj) _ f _ (fun i => q10 (q16.run (q20.run i))) q24 (Rep.reidx
                                                                                     (Rep.reidx q11 q16) q20) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q19 _ q21 q25 q22 :);
                                                                                     have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I P.obj f q19) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
                                                                                     (Arr I P.obj) _ q15 _ (fun i => q17 (q20.run i)) q24 (@Rep.reidx _ _ _ q15 q17 q18 q20) :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                     ρ.1.1.2) I _ q19 _ q21 q28 q22 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I P.obj q15 q19) _ q29 :); (Transfer.tr_eq _ _
                                                                                     (ieval f q19) (ieval q15 q19) _ _ q27 q30 :) :); (Transfer.tr_all _ _ (fun i => ieval f i = ieval q15 i) (fun i i_1 => q10 (q16.run i) i_1 = q17 i i_1)
                                                                                     (Rep.reidx (Rep.reidx q3 q9) q16) q32 :) :); have q35 := (@Transfer.tr_ex q9.stage (Arr I P.obj) (fun i => q2 (q9.run i) → q4 (q9.run i)) (fun g =>
                                                                                     ∀ (i : NSA.Obj.El I), ieval f i = ieval g i) (fun i g => ∀ (i_1 : q2 (q9.run i)), q10 i i_1 = g i_1) q14 q34 :); have q38 := (fun
                                                                                     (q36 : ShelfModel.Sample) => @AutoInt.solve (q2 (q9.run q36)) (q4 (q9.run q36)) (q10 q36) :); (Transfer.doneBase q9.stage _
                                                                                     (Transfer.finish _ _ q35 q38) :) :); (Transfer.discharge _ _ (Arr I P.obj) _ _ q8 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                                                                                     (Type 4) (Type 3)) q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q43 :)
                                                                                   exact AutoInt.of_spec (Transfer.doneClose _ _ q45))) f

theorem stocked_on [Testable I] (v : I → C.Obj) (s : I → Grain G)
    (hv : Legal v) (hs : Legal s) :
    Stocked (fun i => {X : (v i).Flag // X.On (s i)}) :=
  (minted_on (hv := by exact fun I => hv I) (hs := by exact fun I => hs I) v s).stocked

/-- Minimize a penalty over flags on a grain. -/
theorem min_on_stock [Testable I] (v : I → C.Obj) (s : I → Grain G)
    (f : ∀ i, (v i).Flag → G.R)
    (hv : Legal v) (hs : Legal s)
    (hf : PenaltyOn f) :
    ∃ x : ∀ i, (v i).Flag, Legal x ∧ (∀ i, (x i).On (s i)) ∧
      ∀ i (Y : (v i).Flag), Y.On (s i) → f i (x i) ≤ f i Y :=
  let ⟨x,lx,m⟩ := (stocked_on (hv := by exact fun I => hv I) (hs := by exact fun I => hs I) v s).min (fun i X => f i X.1) (by 
                                                                (set_option backward.isDefEq.respectTransparency false in
                                                                 exact fun (q1 : Obj) (q2 : NSA.Obj.El q1 → NSA.Obj.El I) (q3 : IsInternal q2) (q4 : (j : NSA.Obj.El q1) → { X : Flag (v (q2 j)) // On X (s (q2 j)) }) (q5 : Richly q4) =>
                                                                   hf _ _ q3 _ (Richly.subtype_val q5)))
  ⟨fun i => (x i).1,by exact fun I_1 => plot_fun fun J r x_1 a => plot_val (Plot.app (lx J) ‹Plot x_1›),fun i => (x i).2,fun i Y h => m i ⟨Y,h⟩⟩

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
