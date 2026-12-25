-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Rich.Flag
public import OAI.NumberTheory.RankCircuits.Flags.Round

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} [C.Wealth] {I : NSA.Obj.{3}}
variable {v : I → C.Obj} {x y : ∀ i, (v i).Flag}

variable {s : I → Grain G}

theorem rich_steps {u : ∀ i, (s i).cell → (v i).Sub} {m : ∀ i, Nested (u i)}
    {l : ∀ i, Legal (u i)} (hv : Petit v) (hs : Petit s) (hu : Richly (fun i k => u i k)) :
    Richly (fun i => steps (s i) (u i) (m i) (l i)) := by
  change Richly u at hu
  unfold steps stepCuts; (set_option backward.isDefEq.respectTransparency false in
                          rename_i qi1
                          have q2 := fun (q1 : NSA.Obj.El I) => stepCuts_grained _ _ (m q1)
                          have q4 := fun (q3 : NSA.Obj.El I) => steps._proof_1 _ _ (l q3)
                          let q10 := internalSpace Dyn
                          have q14 := fun (q5 : Probe) => have q12 := (fun (q6 : Probe) (q7 : NSA.Obj.El (Arr q6.obj q5.obj)) (q8 : NSA.Obj.El q6.obj → NSA.Obj.El I) (q9 : Plot q8) => @legal_auto _ _ _ (NSA.instAllLegalEl
                            (GermKit.U.standard Type)) (fixed ℝ) q6 :); (@plot_fun q5 (fun i => NSA.Obj.El I) (fun i x => Obj) q10 (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawElInternalSpaceDyn
                                                                           (GermKit.U.standard Type)) (fun i i_1 => fixed ℝ) q12 :)
                          have q15 := Petit.of_knotted (@Knotted.const I Obj (fixed ℝ)) q14
                          let q27 := HFinset (fixed ℝ)
                          have q210 := fun (q16 : Obj) (q17 : NSA.Obj.El q16 → NSA.Obj.El I) (q18 : IsInternal q17) (q19 : NSA.Obj.El q16 → NSA.Obj.El (fixed ℝ)) (q20 : Petit q19) => have q21 := (@isInternal_const q16 (fixed
                            (Option Unit)) Transfer.Prog.empty :); have q23 := (fun (q22 : NSA.Obj.El q16) => @Grain.lo._proof_1 G (s (q17 q22)) :); have q30 := (fun (q24 : NSA.Obj.El q16) (q25 : NSA.Obj.El q16) (q26 : s (q17 q24) ≍ s
                            (q17 q25)) => have q28 := (@HEq.refl (NSA.Obj.El q27) ((s (q17 q24)).points) :); (@Eq.ndrec (Grain G) (s (q17 q24)) (fun self' => (s (q17 q24)).points ≍ self'.points) q28 (s (q17 q25)) (eq_of_heq q26) :) :);
                            have q31 := (RichMeta.Knot.plug (OnKernel.all q30) (Petit.knotted (Petit.pull hs _ q18)) :); have q40 := (fun (q32 : Probe) => have q38 := (fun (q33 : Probe) (q34 : NSA.Obj.El (Arr q33.obj q32.obj))
                            (q35 : NSA.Obj.El q33.obj → NSA.Obj.El q16) (q36 : Plot q35) => have q37 := (Plot.app (Petit.legal hs q33) (Plot.app (IsInternal.legal q18 q33) q36) :); (Plot.app (@Grain.legal_points G q33) q37 :) :);
                            (@plot_fun q32 (fun i => NSA.Obj.El q16) (fun i x => NSA.Obj.El q27) q10 (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn q16) (fun i x => instLawElInternalSpaceDyn q27) (fun i i_1 => (s
                            (q17 i_1)).points) q38 :) :); have q41 := (Petit.boxed (Petit.of_knotted q31 q40) (@Knotted.const q16 Obj q27) :); have q42 := (RichMeta.internal_push _ (fun ρ => Finset ℝ) q21 q41 :);
                            have q43 := (@RichMeta.internal_push _ _ (fun ρ => ℝ) _ _ (fun i => Grain.lo (s (q17 i))) q21 (@RichMeta.boxed_read _ _ _ _ _ _ q23 q42) :); have q44 := (Petit.boxed q20 (@Knotted.const q16 Obj (fixed ℝ)) :);
                            have q45 := (RichMeta.predicate_readProp _ (fun ρ => ρ.1.2 < ρ.2) (RichMeta.internal_push _ (fun ρ => ℝ) q43 q44) :); have q47 := (fun (q46 : NSA.Obj.El q16) => @Grain.hi._proof_1 G (s (q17 q46)) :);
                            have q48 := (@RichMeta.internal_push _ _ (fun ρ => ℝ) _ _ (fun i => Grain.hi (s (q17 i))) (RichMeta.internal_push _ (fun ρ => ℝ) q21 q44) (@RichMeta.boxed_read _ _ _ _ _ _ q47 q42) :);
                            have q49 := (RichMeta.predicate_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) q48 :); have q108 := (fun (q50 : Obj) (q51 : NSA.Obj.El q50 → NSA.Obj.El q16) (q52 : IsInternal q51) (q53 : ∀ (j : NSA.Obj.El q50), Grain.Inside
                            (s (q17 (q51 j))) (q19 (q51 j))) => have q56 := (fun (q54 : NSA.Obj.El q50) => @Scale.Small.testable _ _ (@Grain.instSmallCell G (s (q17 (q51 q54)))) :); have q59 := (fun (q57 : NSA.Obj.El q50) =>
                            Grain.cellAt._proof_3 _ _ (Grain.cellAt._proof_4 _ _ (q53 q57)) (Grain.cellAt._proof_5 _ _ (q53 q57)) :); have q61 := (fun (q60 : NSA.Obj.El q50) => Grain.cellAt._proof_5 _ _ (q53 q60) :); have q63 := (fun
                            (q62 : NSA.Obj.El q50) => Grain.cellAt._proof_4 _ _ (q53 q62) :); have q64 := (@isInternal_const q50 (fixed (Option Unit)) Transfer.Prog.empty :); have q70 := (fun (q65 : NSA.Obj.El q50) (q66 : NSA.Obj.El q50)
                            (q67 : s (q17 (q51 q65)) ≍ s (q17 (q51 q66))) => have q68 := (@HEq.refl (NSA.Obj.El q27) ((s (q17 (q51 q65))).points) :); (@Eq.ndrec (Grain G) (s (q17 (q51 q65))) (fun self' => (s (q17
                            (q51 q65))).points ≍ self'.points) q68 (s (q17 (q51 q66))) (eq_of_heq q67) :) :); have q71 := (Petit.knotted (Petit.pull hs _ (IsInternal.comp q18 q52)) :); have q81 := (fun (q72 : Probe) => have q79 := (fun
                            (q73 : Probe) (q74 : NSA.Obj.El (Arr q73.obj q72.obj)) (q75 : NSA.Obj.El q73.obj → NSA.Obj.El q50) (q76 : Plot q75) => have q77 := (Plot.app (IsInternal.legal q18 q73) (Plot.app
                            (IsInternal.legal q52 q73) q76) :); (Plot.app (@Grain.legal_points G q73) (Plot.app (Petit.legal hs q73) q77) :) :); (@plot_fun q72 (fun i => NSA.Obj.El q50) (fun i x => NSA.Obj.El q27) q10 (internalSpace Dyn)
                            (fun i => instLawElInternalSpaceDyn q50) (fun i x => instLawElInternalSpaceDyn q27) (fun i i_1 => (s (q17 (q51 i_1))).points) q79 :) :); have q82 := (Petit.of_knotted (RichMeta.Knot.plug
                            (OnKernel.all q70) q71) q81 :); have q83 := (RichMeta.internal_push _ (fun ρ => Finset ℝ) q64 (Petit.boxed q82 (@Knotted.const q50 Obj q27)) :); have q84 := (Petit.boxed (Petit.pull q20 _ q52)
                            (@Knotted.const q50 Obj (fixed ℝ)) :); have q85 := (@RichMeta.internal_assumeProof _ _ (fun ρ => Grain.low ({x ∈ ρ.1.2 | ρ.2 ≤ x}) ∈ ρ.1.2) _ _ q63 (RichMeta.internal_push _ (fun ρ => ℝ) q83 q84) :);
                            have q86 := (@RichMeta.internal_assumeProof _ _ (fun ρ => Grain.low ρ.1.1.2 < Grain.low ({x ∈ ρ.1.1.2 | ρ.1.2 ≤ x})) _ _ q61 q85 :); have q91 := (fun (q87 : NSA.Obj.El q50) (q88 : NSA.Obj.El q50) (q89 : s (q17
                            (q51 q87)) ≍ s (q17 (q51 q88))) => @Eq.ndrec (Grain G) (s (q17 (q51 q87))) (fun s' => Grain.cell (s (q17 (q51 q87))) ≍ Grain.cell s') (@HEq.refl Obj (Grain.cell (s (q17 (q51 q87))))) (s (q17 (q51 q88)))
                            (eq_of_heq q89) :); have q92 := (@Boxed.knotted _ _ q56 (fun i => Grain.cellAt (s (q17 (q51 i))) (q19 (q51 i)) (q53 i)) (@RichMeta.boxed_read _ _ _ _ _ _ q59 q86) (RichMeta.Knot.plug (OnKernel.all q91) q71) :);
                            have q106 := (fun (q93 : Probe) => have q104 := (fun (q94 : Probe) (q95 : NSA.Obj.El (Arr q94.obj q93.obj)) (q96 : NSA.Obj.El q94.obj → NSA.Obj.El q50) (q97 : Plot q96) => have q98 := (Plot.app
                            (IsInternal.legal q18 q94) (Plot.app (IsInternal.legal q52 q94) q97) :); have q99 := (Plot.app (@Grain.legal_cellAt G q94) (Plot.app (Petit.legal hs q94) q98) :); have q100 := (Plot.app (Petit.legal q20 q94)
                            (Plot.app (IsInternal.legal q52 q94) q97) :); have q102 := (fun (q101 : NSA.Obj.El q94.obj) => q53 (q96 q101) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q99 q100) q102 (plot_proof q102) :) :); (@plot_fun q93
                            (fun i => NSA.Obj.El q50) (fun i x => NSA.Obj.El (Grain.cell (s (q17 (q51 x))))) q10 (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn q50) (fun i x => instLawElInternalSpaceDyn (Grain.cell (s (q17
                            (q51 x))))) (fun i i_1 => Grain.cellAt (s (q17 (q51 i_1))) (q19 (q51 i_1)) (q53 i_1)) q104 :) :); (Richly.eval (Richly.pull hu _ (IsInternal.comp q18 q52)) (Petit.of_knotted q92 q106) :) :); have q208 := (fun
                            (q109 : Obj) (q110 : NSA.Obj.El q109 → NSA.Obj.El q16) (q111 : IsInternal q110) (q112 : ∀ (j : NSA.Obj.El q109), ¬Grain.Inside (s (q17 (q110 j))) (q19 (q110 j))) => have q113 := (@isInternal_const q109 (fixed
                            (Option Unit)) Transfer.Prog.empty :); have q114 := (Petit.boxed (Petit.pull q20 _ q111) (@Knotted.const q109 Obj (fixed ℝ)) :); have q116 := (fun (q115 : NSA.Obj.El q109) => @Grain.lo._proof_1 G (s (q17
                            (q110 q115))) :); have q122 := (fun (q117 : NSA.Obj.El q109) (q118 : NSA.Obj.El q109) (q119 : s (q17 (q110 q117)) ≍ s (q17 (q110 q118))) => have q120 := (@HEq.refl (NSA.Obj.El q27) ((s (q17
                            (q110 q117))).points) :); (@Eq.ndrec (Grain G) (s (q17 (q110 q117))) (fun self' => (s (q17 (q110 q117))).points ≍ self'.points) q120 (s (q17 (q110 q118))) (eq_of_heq q119) :) :); have q123 := (Petit.knotted
                            (Petit.pull hs _ (IsInternal.comp q18 q111)) :); have q133 := (fun (q124 : Probe) => have q131 := (fun (q125 : Probe) (q126 : NSA.Obj.El (Arr q125.obj q124.obj)) (q127 : NSA.Obj.El q125.obj → NSA.Obj.El q109)
                            (q128 : Plot q127) => have q129 := (Plot.app (IsInternal.legal q18 q125) (Plot.app (IsInternal.legal q111 q125) q128) :); (Plot.app (@Grain.legal_points G q125) (Plot.app (Petit.legal hs q125) q129) :) :);
                            (@plot_fun q124 (fun i => NSA.Obj.El q109) (fun i x => NSA.Obj.El q27) q10 (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn q109) (fun i x => instLawElInternalSpaceDyn q27) (fun i i_1 => (s (q17
                            (q110 i_1))).points) q131 :) :); have q134 := (Petit.of_knotted (RichMeta.Knot.plug (OnKernel.all q122) q123) q133 :); have q135 := (RichMeta.internal_push _ (fun ρ => Finset ℝ) q113 (Petit.boxed q134
                            (@Knotted.const q109 Obj q27)) :); have q136 := (@RichMeta.internal_push _ _ (fun ρ => ℝ) _ _ (fun i => Grain.lo (s (q17 (q110 i)))) (RichMeta.internal_push _ (fun ρ => ℝ) q113 q114)
                            (@RichMeta.boxed_read _ _ _ _ _ _ q116 q135) :); have q137 := (RichMeta.predicate_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) q136 :); have q149 := (fun (q138 : NSA.Obj.El q109) (q139 : NSA.Obj.El q109) (q140 : Obj.Sub (v
                            (q17 (q110 q138))) ≍ Obj.Sub (v (q17 (q110 q139)))) (q141 : HEq (α := Top (Obj.Sub (v (q17 (q110 q138))))) Sub.instTop (β := Top (Obj.Sub (v (q17 (q110 q139))))) Sub.instTop) => have q147 := (fun (q142 : Top
                            (Obj.Sub (v (q17 (q110 q138))))) (q143 : Top (Obj.Sub (v (q17 (q110 q138))))) (q144 : q142 ≍ q143) => have q145 := (@HEq.refl (Obj.Sub (v (q17 (q110 q138)))) (@Top.top (Obj.Sub (v (q17 (q110 q138)))) q142) :);
                            (@Eq.ndrec (Top (Obj.Sub (v (q17 (q110 q138))))) q142 (fun (self' : Top (Obj.Sub (v (q17 (q110 q138))))) => @HEq (Obj.Sub (v (q17 (q110 q138)))) (@Top.top (Obj.Sub (v (q17 (q110 q138)))) q142) (Obj.Sub (v (q17
                            (q110 q138)))) ⊤) q145 q143 (eq_of_heq q144) :) :); (@Eq.ndrec (Type 1) (Obj.Sub (v (q17 (q110 q138)))) (fun (α' : Type 1) => ∀ (self : Top (Obj.Sub (v (q17 (q110 q138))))) (self' : Top α'), self ≍ self' → HEq
                            (α := Obj.Sub (v (q17 (q110 q138)))) ⊤ (β := α') ⊤) q147 (Obj.Sub (v (q17 (q110 q139)))) (eq_of_heq q140) Sub.instTop Sub.instTop q141 :) :); have q155 := (fun (q150 : NSA.Obj.El q109) (q151 : NSA.Obj.El q109)
                            (q152 : v (q17 (q110 q150)) ≍ v (q17 (q110 q151))) => have q153 := (@HEq.refl (Type 1) (Obj.Sub (v (q17 (q110 q150)))) :); (@Eq.ndrec (HX.Obj C) (v (q17 (q110 q150))) (fun X' => Obj.Sub (v (q17
                            (q110 q150))) ≍ Obj.Sub X') q153 (v (q17 (q110 q151))) (eq_of_heq q152) :) :); have q156 := (RichMeta.Knot.plug (OnKernel.all q155) (@Petit.knotted q109 _ _ _ _ (@Petit.pull I _ _ _ v hv q109 _
                            (IsInternal.comp q18 q111))) :); have q162 := (fun (q157 : NSA.Obj.El q109) (q158 : NSA.Obj.El q109) (q159 : v (q17 (q110 q157)) ≍ v (q17 (q110 q158))) => have q160 := (@HEq.refl (Top (Obj.Sub (v (q17
                            (q110 q157))))) Sub.instTop :); (@Eq.ndrec (HX.Obj C) (v (q17 (q110 q157))) (fun (X' : HX.Obj C) => HEq (α := Top (Obj.Sub (v (q17 (q110 q157))))) Sub.instTop (β := Top (Obj.Sub X')) Sub.instTop) q160 (v (q17
                            (q110 q158))) (eq_of_heq q159) :) :); have q163 := (RichMeta.Knot.plug (OnKernel.all q162) (@Petit.knotted q109 _ _ _ _ (@Petit.pull I _ _ _ v hv q109 _ (IsInternal.comp q18 q111))) :);
                            have q164 := (RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q149) q156) q163 :); have q174 := (fun (q165 : Probe) => have q172 := (fun (q166 : Probe) (q167 : NSA.Obj.El (Arr q166.obj q165.obj))
                            (q168 : NSA.Obj.El q166.obj → NSA.Obj.El q109) (q169 : Plot q168) => have q170 := (Plot.app (IsInternal.legal q18 q166) (Plot.app (IsInternal.legal q111 q166) q169) :); (Plot.app (@Sub.legal_top G κ C q166)
                            (Plot.app (Petit.legal hv q166) q170) :) :); (@plot_fun q165 (fun i => NSA.Obj.El q109) (fun i x => Obj.Sub (v (q17 (q110 x)))) q10 C.zoneSpace (fun i => instLawElInternalSpaceDyn q109) (fun i x =>
                            Sub.instLawZoneSpace) (fun i i_1 => ⊤) q172 :) :); have q175 := (@Sub.rich_petit _ _ _ qi1 _ _ _ (@Petit.pull I _ _ _ v hv q109 _ (IsInternal.comp q18 q111)) (Petit.of_knotted q164 q174) :); have q187 := (fun
                            (q176 : NSA.Obj.El q109) (q177 : NSA.Obj.El q109) (q178 : Obj.Sub (v (q17 (q110 q176))) ≍ Obj.Sub (v (q17 (q110 q177)))) (q179 : HEq (α := Bot (Obj.Sub (v (q17 (q110 q176))))) Sub.instBot (β := Bot (Obj.Sub (v
                            (q17 (q110 q177))))) Sub.instBot) => have q185 := (fun (q180 : Bot (Obj.Sub (v (q17 (q110 q176))))) (q181 : Bot (Obj.Sub (v (q17 (q110 q176))))) (q182 : q180 ≍ q181) => have q183 := (@HEq.refl (Obj.Sub (v (q17
                            (q110 q176)))) (@Bot.bot (Obj.Sub (v (q17 (q110 q176)))) q180) :); (@Eq.ndrec (Bot (Obj.Sub (v (q17 (q110 q176))))) q180 (fun (self' : Bot (Obj.Sub (v (q17 (q110 q176))))) => @HEq (Obj.Sub (v (q17 (q110 q176))))
                            (@Bot.bot (Obj.Sub (v (q17 (q110 q176)))) q180) (Obj.Sub (v (q17 (q110 q176)))) ⊥) q183 q181 (eq_of_heq q182) :) :); (@Eq.ndrec (Type 1) (Obj.Sub (v (q17 (q110 q176)))) (fun (α' : Type 1) => ∀ (self : Bot
                            (Obj.Sub (v (q17 (q110 q176))))) (self' : Bot α'), self ≍ self' → HEq (α := Obj.Sub (v (q17 (q110 q176)))) ⊥ (β := α') ⊥) q185 (Obj.Sub (v (q17 (q110 q177)))) (eq_of_heq q178) Sub.instBot Sub.instBot q179 :) :);
                            have q193 := (fun (q188 : NSA.Obj.El q109) (q189 : NSA.Obj.El q109) (q190 : v (q17 (q110 q188)) ≍ v (q17 (q110 q189))) => have q191 := (@HEq.refl (Bot (Obj.Sub (v (q17 (q110 q188))))) Sub.instBot :); (@Eq.ndrec
                            (HX.Obj C) (v (q17 (q110 q188))) (fun (X' : HX.Obj C) => HEq (α := Bot (Obj.Sub (v (q17 (q110 q188))))) Sub.instBot (β := Bot (Obj.Sub X')) Sub.instBot) q191 (v (q17 (q110 q189))) (eq_of_heq q190) :) :);
                            have q194 := (RichMeta.Knot.plug (OnKernel.all q193) (@Petit.knotted q109 _ _ _ _ (@Petit.pull I _ _ _ v hv q109 _ (IsInternal.comp q18 q111))) :); have q195 := (RichMeta.Knot.plug (RichMeta.Knot.plug
                            (OnKernel.all q187) q156) q194 :); have q205 := (fun (q196 : Probe) => have q203 := (fun (q197 : Probe) (q198 : NSA.Obj.El (Arr q197.obj q196.obj)) (q199 : NSA.Obj.El q197.obj → NSA.Obj.El q109)
                            (q200 : Plot q199) => have q201 := (Plot.app (IsInternal.legal q18 q197) (Plot.app (IsInternal.legal q111 q197) q200) :); (Plot.app (@Sub.legal_bot G κ C q197) (Plot.app (Petit.legal hv q197) q201) :) :);
                            (@plot_fun q196 (fun i => NSA.Obj.El q109) (fun i x => Obj.Sub (v (q17 (q110 x)))) q10 C.zoneSpace (fun i => instLawElInternalSpaceDyn q109) (fun i x => Sub.instLawZoneSpace) (fun i i_1 => ⊥) q203 :) :);
                            have q206 := (@Sub.rich_petit _ _ _ qi1 _ _ _ (@Petit.pull I _ _ _ v hv q109 _ (IsInternal.comp q18 q111)) (Petit.of_knotted q195 q205) :); (@Richly.ifRule _ _ _ _ _ _ _ (fun i => LinearOrder.toDecidableLE (q19
                            (q110 i)) (Grain.lo (s (q17 (q110 i))))) _ _ q137 q175 q206 :) :); (@Richly.difRule _ (fun i => Obj.Sub (v (q17 i))) C.zoneSpace (fun i => Sub.instLawZoneSpace) (rzoneSpace C) (fun i => instRLawSubRzoneSpace)
                                                                                                  (fun i => Grain.Inside (s (q17 i)) (q19 i)) (fun i => Classical.propDecidable (Grain.Inside (s (q17 i)) (q19 i))) (fun i h => u (q17 i)
                                                                                                  (Grain.cellAt (s (q17 i)) (q19 i) h)) (fun i h => if q19 i ≤ Grain.lo (s (q17 i)) then ⊤ else ⊥) (IsPredicate.and q45 q49) q108 q208 :)
                          have q211 := @Richly.tuple _ _ (fun i k => Obj.Sub (v i)) C.zoneSpace (fun i k => Sub.instLawZoneSpace) (rzoneSpace C) (fun i k => instRLawSubRzoneSpace) (fun (i : NSA.Obj.El I) => fun (k : NSA.Obj.El (fixed ℝ)) =>
                            @dite (Obj.Sub (v i)) (Grain.Inside (s i) k) (Classical.propDecidable (Grain.Inside (s i) k)) (fun h => u i (Grain.cellAt (s i) k h)) (fun h => if k ≤ Grain.lo (s i) then ⊤ else ⊥)) q15 q210
                          exact @rich_make _ _ _ _ _ _ (fun (i : NSA.Obj.El I) => fun (k : NSA.Obj.El (fixed ℝ)) => @dite (Obj.Sub (v i)) (Grain.Inside (s i) k) (Classical.propDecidable (Grain.Inside (s i) k)) (fun h => u i (Grain.cellAt
                            (s i) k h)) (fun h => if k ≤ Grain.lo (s i) then ⊤ else ⊥)) q2 q4 hv hs q211)

theorem rich_round {p : ∀ i, (s i).Pick}
    (hs : Petit s) (hx : Richly x) (hp : Petit p) :
    Richly (fun i => (x i).round (p i)) := by
  have := petit_ambient hx
  unfold round; (set_option backward.isDefEq.respectTransparency false in
                 rename_i qi1
                 have q3 := fun (q1 : NSA.Obj.El I) => @round._proof_2 G κ C (v q1) (s q1) (x q1) (p q1)
                 have q6 := fun (q4 : NSA.Obj.El I) => @round._proof_1 G κ C (v q4) (s q4) (x q4) (p q4)
                 have q11 := fun (q7 : NSA.Obj.El I) (q8 : NSA.Obj.El I) (q9 : s q7 ≍ s q8) => @Eq.ndrec (Grain G) (s q7) (fun s' => Grain.cell (s q7) ≍ Grain.cell s') (@HEq.refl Obj (Grain.cell (s q7))) (s q8) (eq_of_heq q9)
                 have q12 := RichMeta.Knot.plug (OnKernel.all q11) (Petit.knotted hs)
                 have q19 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Type)))
                 have q36 := fun (q13 : Probe) => have q34 := (fun (q14 : Probe) (q15 : NSA.Obj.El (Arr q14.obj q13.obj)) (q16 : NSA.Obj.El q14.obj → NSA.Obj.El I) (q17 : Plot q16) => have q18 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                   (fixed (Option Unit))) Transfer.Prog.empty q14 :); have q20 := (@legal_auto _ _ _ q19 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) q14 :); have q23 := (fun
                   (q21 : NSA.Obj.El q14.obj) => @HFinset.pred._proof_1 (fixed ℝ) ((s (q16 q21)).points) :); have q24 := (Plot.app (@Grain.legal_points G q14) (Plot.app (Petit.legal hs q14) q17) :); have q25 := (Transfer.Prog.plot_push _
                   (fun ρ => Finset ρ.2) q20 q24 :); have q26 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.2 → Prop) _ _ (fun i => HFinset.pred (s (q16 i)).points) q20 (@Transfer.Prog.plot_read _ _ _ _ _ _ q23 q25) :);
                   have q27 := (Transfer.Prog.plot_readType _ (fun ρ => Subtype ρ.2) q26 :); have q28 := (@Transfer.Prog.plot_push _ _ (fun ρ => Type) _ _ (fun i => Grain.index (s (q16 i))) q18 q27 :); have q30 := (fun
                   (q29 : NSA.Obj.El q14.obj) => @Grain.cellPred._proof_1 G (s (q16 q29)) :); have q31 := (Transfer.Prog.plot_push _ (fun ρ => Finset ℝ) q18 q24 :); have q32 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.2 → Prop) _ _
                   (fun i => Grain.cellPred (s (q16 i))) q28 (@Transfer.Prog.plot_read _ _ _ _ _ _ q30 q31) :); (Transfer.Prog.plot_readType _ (fun ρ => Subtype ρ.2) q32 :) :);
                   (@plot_fun q13 (fun i => NSA.Obj.El I) (fun i x => Obj) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawElInternalSpaceDyn (GermKit.U.standard Type)) (fun i i_1 =>
                      Grain.cell (s i_1)) q34 :)
                 have q75 := fun (q37 : Obj) (q38 : NSA.Obj.El q37 → NSA.Obj.El I) (q39 : IsInternal q38) (q40 : (j : NSA.Obj.El q37) → NSA.Obj.El (Grain.cell (s (q38 j)))) (q41 : Petit q40) => have q59 := (fun (q42 : NSA.Obj.El q37)
                   (q43 : NSA.Obj.El q37) (q44 : s (q38 q42) ≍ s (q38 q43)) (q45 : p (q38 q42) ≍ p (q38 q43)) (q46 : q40 q42 ≍ q40 q43) => have q57 := (fun (q47 : Grain.Pick (s (q38 q42))) (q48 : Grain.Pick (s (q38 q42)))
                   (q49 : q47 ≍ q48) => have q55 := (fun (q50 : NSA.Obj.El (Grain.cell (s (q38 q42)))) (q51 : NSA.Obj.El (Grain.cell (s (q38 q42)))) (q52 : q50 ≍ q51) => have q53 := (@HEq.refl (NSA.Obj.El (fixed ℝ)) (q47.sample q50) :);
                   (@Eq.ndrec (NSA.Obj.El (Grain.cell (s (q38 q42)))) q50 (fun a' => q47.sample q50 ≍ q47.sample a') q53 q51 (eq_of_heq q52) :) :); (@Eq.ndrec _ _ (fun self' => ∀ (a a' : NSA.Obj.El (Grain.cell (s
                   (q38 q42)))), a ≍ a' → q47.sample a ≍ self'.sample a') q55 _ (eq_of_heq q49) :) :); (@Eq.ndrec (Grain G) (s (q38 q42)) (fun s' => ∀ (self : Grain.Pick (s (q38 q42)))
                   (self' : Grain.Pick s'), self ≍ self' → ∀ (a : NSA.Obj.El (Grain.cell (s (q38 q42)))) (a' : NSA.Obj.El (Grain.cell s')), a ≍ a' → self.sample a ≍ self'.sample a') q57 (s (q38 q43)) (eq_of_heq q44) (p (q38 q42)) (p
                   (q38 q43)) q45 (q40 q42) (q40 q43) q46 :) :); have q60 := (RichMeta.Knot.plug (OnKernel.all q59) (Petit.knotted (Petit.pull hs _ q39)) :); have q61 := (RichMeta.Knot.plug q60 (@Petit.knotted q37 _ _ _ _
                   (@Petit.pull I _ _ _ p hp q37 q38 q39)) :); have q73 := (fun (q62 : Probe) => have q71 := (fun (q63 : Probe) (q64 : NSA.Obj.El (Arr q63.obj q62.obj)) (q65 : NSA.Obj.El q63.obj → NSA.Obj.El q37) (q66 : Plot q65) =>
                   have q67 := (Plot.app (Petit.legal hs q63) (Plot.app (IsInternal.legal q39 q63) q66) :); have q68 := (Plot.app (Petit.legal hp q63) (Plot.app (IsInternal.legal q39 q63) q66) :); have q69 := (Plot.app (Plot.app
                   (@Grain.Pick.legal_sample G q63) q67) q68 :); (Plot.app q69 (Plot.app (Petit.legal q41 q63) q66) :) :); (@plot_fun q62 (fun i => NSA.Obj.El q37) (fun i x => NSA.Obj.El (fixed ℝ)) (internalSpace Dyn) (internalSpace Dyn)
                   (fun i => instLawElInternalSpaceDyn q37) (fun i x => instLawElInternalSpaceDyn (fixed ℝ)) (fun i i_1 => (p (q38 i_1)).sample (q40 i_1)) q71 :) :); have q74 := (Petit.of_knotted (RichMeta.Knot.plug q61
                   (Petit.knotted q41)) q73 :); (rich_cut_apply (Richly.pull hx _ q39) q74 :)
                 have q76 := @Richly.tuple _ _ (fun i k => Obj.Sub (v i)) C.zoneSpace (fun i k => Sub.instLawZoneSpace) (rzoneSpace C) (fun i k => instRLawSubRzoneSpace) (fun i k => (x i).cut ((p i).sample k)) (Petit.of_knotted q12 q36) q75
                 exact @rich_steps _ _ _ qi1 _ _ _ _ q3 q6 this hs q76)

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
