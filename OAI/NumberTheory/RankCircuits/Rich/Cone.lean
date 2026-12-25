-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Rich.Zip
public import OAI.NumberTheory.RankCircuits.Rich.Join
public import OAI.NumberTheory.RankCircuits.Flags.Cone

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} [C.Wealth] {I : NSA.Obj.{3}}
variable {v : I → C.Obj} {x y : ∀ i, (v i).Flag}

theorem rich_span {D : I → NSA.Obj.{0}} [∀ i, G.Small (D i)]
    [∀ i, Nonempty (D i)] {w : ∀ i, D i → ℝˢ} {u : ∀ i, D i → (v i).Sub}
    {m : ∀ i k, G.Mod (w i k)} {g : ∀ i, Sub.join (u i) = ⊤}
    {lw : ∀ i, Legal (w i)} {lu : ∀ i, Legal (u i)}
    (hv : Petit v) (hw : Petit w) (hu : Richly (fun i k => u i k)) :
    Richly (fun i => span (w i) (u i) (m i) (g i) (lw i) (lu i)) := by
  change Richly u at hu
  have hd := hu.petit_index
  unfold span spanCuts
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3
   have q3 := fun (q1 : NSA.Obj.El I) => @span._proof_4 _ _ _ _ _ (qi2 q1) (qi3 q1) _ _ (m q1) (g q1) (lw q1) (lu q1)
   have q6 := fun (q4 : NSA.Obj.El I) => @span._proof_3 _ _ _ _ _ (qi2 q4) _ _ (lw q4) (lu q4)
   have q38 := fun (q7 : NSA.Obj.El I) (q8 : NSA.Obj.El I) (q9 : D q7 ≍ D q8) (q10 : w q7 ≍ w q8) => have q35 := (fun (q11 : Scale.Small G (D q7)) (q12 : Scale.Small G (D q7)) (q13 : q11 ≍ q12) => have q33 := (fun (q14 : Nonempty
     (NSA.Obj.El (D q7))) (q15 : Nonempty (NSA.Obj.El (D q7))) (q16 : q14 ≍ q15) => have q31 := (fun (q17 : NSA.Obj.El (D q7) → NSA.Obj.El (fixed ℝ)) (q18 : NSA.Obj.El (D q7) → NSA.Obj.El (fixed ℝ)) (q19 : q17 ≍ q18) => have q29 := (fun
     (q20 : ∀ (i : NSA.Obj.El (D q7)), Scale.Mod G (q17 i)) (q21 : ∀ (i : NSA.Obj.El (D q7)), Scale.Mod G (q17 i)) (q22 : q20 ≍ q21) => have q27 := (fun (q23 : Legal q17) (q24 : Legal q17) (q25 : q23 ≍ q24) => @Eq.ndrec _ q23 (fun l' =>
     Grain.image q17 q20 q23 ≍ Grain.image q17 q20 l') (@HEq.refl (Grain G) (Grain.image q17 q20 q23)) q24 (@eq_of_heq _ q23 q24 q25) :); (@Eq.ndrec _ q20 (fun m' =>
     ∀ (l l' : Legal q17), l ≍ l' → Grain.image q17 q20 l ≍ Grain.image q17 m' l') q27 q21 (@eq_of_heq _ q20 q21 q22) :) :); (@Eq.ndrec _ _ (fun f' => ∀ (m : ∀ (i : NSA.Obj.El (D q7)), Scale.Mod G (q17 i)) (m' : ∀ (i : NSA.Obj.El
     (D q7)), Scale.Mod G (f' i)), m ≍ m' → ∀ (l : Legal q17) (l' : Legal f'), l ≍ l' → Grain.image q17 m l ≍ Grain.image f' m' l') q29 _ (eq_of_heq q19) :) :); (@Eq.ndrec _ q14 (fun inst' => ∀ (f f' : NSA.Obj.El (D q7) → NSA.Obj.El
     (fixed ℝ)), f ≍ f' → ∀ (m : ∀ (i : NSA.Obj.El (D q7)), Scale.Mod G (f i)) (m' : ∀ (i : NSA.Obj.El (D q7)), Scale.Mod G (f' i)), m ≍ m' → ∀ (l : Legal f) (l' : Legal f'), l ≍ l' → Grain.image f m l ≍ Grain.image f' m' l') q31 q15
     (@eq_of_heq _ q14 q15 q16) :) :); (@Eq.ndrec _ q11 (fun inst' => ∀ (inst inst'_1 : Nonempty (NSA.Obj.El (D q7))), inst ≍ inst'_1 → ∀ (f f' : NSA.Obj.El (D q7) → NSA.Obj.El (fixed ℝ)), f ≍ f' → ∀ (m : ∀ (i : NSA.Obj.El
     (D q7)), Scale.Mod G (f i)) (m' : ∀ (i : NSA.Obj.El (D q7)), Scale.Mod G (f' i)), m ≍ m' → ∀ (l : Legal f) (l' : Legal f'), l ≍ l' → Grain.image f m l ≍ Grain.image f' m' l') q33 q12 (@eq_of_heq _ q11 q12 q13) :) :);
     have q36 := (RichMeta.Knot.proof (span._proof_1 _ (lw q7)) (span._proof_1 _ (lw q8)) :); (@Eq.ndrec Obj (D q7) (fun I' => ∀ (inst : Scale.Small G (D q7)) (inst' : Scale.Small G I'), inst ≍ inst' → ∀ (inst_1 : Nonempty (NSA.Obj.El
                                                                                                 (D q7))) (inst'_1 : Nonempty (NSA.Obj.El I')), inst_1 ≍ inst'_1 → ∀ (f : NSA.Obj.El (D q7) → NSA.Obj.El (fixed ℝ))
                                                                                                 (f' : NSA.Obj.El I' → NSA.Obj.El (fixed ℝ)), f ≍ f' → ∀ (m : ∀ (i : NSA.Obj.El (D q7)), Scale.Mod G (f i))
                                                                                                 (m' : ∀ (i : NSA.Obj.El I'), Scale.Mod G (f' i)), m ≍ m' → ∀ (l : Legal f)
                                                                                                 (l' : Legal f'), l ≍ l' → Grain.image f m l ≍ Grain.image f' m' l') q35 (D q8) (eq_of_heq q9) (qi2 q7) (qi2 q8) (RichMeta.Knot.proof (qi2 q7)
                                                                                                 (qi2 q8)) (qi3 q7) (qi3 q8) (RichMeta.Knot.proof (qi3 q7) (qi3 q8)) (w q7) (w q8) q10 (m q7) (m q8) (RichMeta.Knot.proof (m q7) (m q8))
                                                                                                 (span._proof_1 _ (lw q7)) (span._proof_1 _ (lw q8)) q36 :)
   have q39 := RichMeta.Knot.plug (OnKernel.all q38) (Petit.knotted hd)
   have q40 := RichMeta.Knot.plug q39 (@Petit.knotted I _ _ _ w hw)
   have q61 := fun (q41 : Probe) => have q59 := (fun (q42 : Probe) (q43 : NSA.Obj.El (Arr q42.obj q41.obj)) (q44 : NSA.Obj.El q42.obj → NSA.Obj.El I) (q45 : Plot q44) => have q46 := (Plot.app (@Grain.legal_image G q42) (Plot.app
     (Petit.legal hd q42) q45) :); have q48 := (plot_proof (fun (q47 : NSA.Obj.El q42.obj) => qi2 (q44 q47)) :); have q49 := (@Plot.app _ _ _ _ _ _ _ _ q46 (fun (q47 : NSA.Obj.El q42.obj) => qi2 (q44 q47)) q48 :); have q51 := (plot_proof
     (fun (q50 : NSA.Obj.El q42.obj) => qi3 (q44 q50)) :); have q52 := (@Plot.app _ _ _ _ _ _ _ _ q49 (fun (q50 : NSA.Obj.El q42.obj) => qi3 (q44 q50)) q51 :); have q54 := (plot_proof (fun (q53 : NSA.Obj.El q42.obj) => m (q44 q53)) :);
     have q55 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q52 (Plot.app (Petit.legal hw q42) q45)) (fun (q53 : NSA.Obj.El q42.obj) => m (q44 q53)) q54 :); have q57 := (fun (q56 : NSA.Obj.El q42.obj) => span._proof_1 _ (lw (q44 q56)) :);
     (@Plot.app _ _ _ _ _ _ _ _ q55 q57 (plot_proof q57) :) :); (@plot_fun q41 (fun i => NSA.Obj.El I) (fun i x => Grain G) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x =>
                                                                   Grain.instLawInternalSpaceDyn) (fun i i_1 => Grain.image (w i_1) (m i_1) (span._proof_1 (w i_1) (lw i_1))) q59 :)
   have q70 := fun (q62 : Probe) => have q68 := (fun (q63 : Probe) (q64 : NSA.Obj.El (Arr q63.obj q62.obj)) (q65 : NSA.Obj.El q63.obj → NSA.Obj.El I) (q66 : Plot q65) => @legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type))
     (fixed ℝ) q63 :); (@plot_fun q62 (fun i => NSA.Obj.El I) (fun i x => Obj) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawElInternalSpaceDyn (GermKit.U.standard Type)) (fun i i_1 =>
                          fixed ℝ) q68 :)
   have q71 := Petit.of_knotted (@Knotted.const I Obj (fixed ℝ)) q70
   have q153 := fun (q72 : Obj) (q73 : NSA.Obj.El q72 → NSA.Obj.El I) (q74 : IsInternal q73) (q75 : NSA.Obj.El q72 → NSA.Obj.El (fixed ℝ)) (q76 : Petit q75) => have q150 := (fun (q78 : Obj) (q79 : NSA.Obj.El q78 → NSA.Obj.El q72)
     (q80 : IsInternal q79) (q81 : (j : NSA.Obj.El q78) → NSA.Obj.El (D (q73 (q79 j)))) (q82 : Petit q81) => have q83 := (@isInternal_const q78 (fixed (Option Unit)) Transfer.Prog.empty :); have q84 := (Petit.boxed (Petit.pull q76 _ q80)
     (@Knotted.const q78 Obj (fixed ℝ)) :); have q94 := (fun (q85 : NSA.Obj.El q78) (q86 : NSA.Obj.El q78) (q87 : w (q73 (q79 q85)) ≍ w (q73 (q79 q86))) (q88 : q81 q85 ≍ q81 q86) => have q92 := (fun (q89 : NSA.Obj.El (D (q73 (q79 q85))))
     (q90 : NSA.Obj.El (D (q73 (q79 q86)))) (q91 : q89 ≍ q90) => @HEq.refl Type (NSA.Obj.El (fixed ℝ)) :); (RichMeta.Knot.applyEq _ _ _ _ _ _ _ _ q87 q88 q92 :) :); have q95 := (RichMeta.Knot.plug (OnKernel.all q94)
     (@Petit.knotted q78 _ _ _ _ (@Petit.pull I _ _ _ w hw q78 _ (@IsInternal.comp q78 q72 I q73 q74 q79 q80))) :); have q105 := (fun (q96 : Probe) => have q103 := (fun (q97 : Probe) (q98 : NSA.Obj.El (Arr q97.obj q96.obj))
     (q99 : NSA.Obj.El q97.obj → NSA.Obj.El q78) (q100 : Plot q99) => have q101 := (Plot.app (IsInternal.legal q74 q97) (Plot.app (IsInternal.legal q80 q97) q100) :); (Plot.app (Plot.app (Petit.legal hw q97) q101) (Plot.app
     (Petit.legal q82 q97) q100) :) :); (@plot_fun q96 (fun i => NSA.Obj.El q78) (fun i x => NSA.Obj.El (fixed ℝ)) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn q78) (fun i x => instLawElInternalSpaceDyn
     (fixed ℝ)) (fun i i_1 => w (q73 (q79 i_1)) (q81 i_1)) q103 :) :); have q106 := (Petit.of_knotted (RichMeta.Knot.plug q95 (Petit.knotted q82)) q105 :); have q107 := (Petit.boxed q106 (@Knotted.const q78 Obj (fixed ℝ)) :);
     have q108 := (RichMeta.internal_push _ (fun ρ => ℝ) (RichMeta.internal_push _ (fun ρ => ℝ) q83 q84) q107 :); have q109 := (RichMeta.predicate_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) q108 :); have q110 := (Richly.eval (Richly.pull hu _
     (IsInternal.comp q74 q80)) q82 :); have q122 := (fun (q111 : NSA.Obj.El q78) (q112 : NSA.Obj.El q78) (q113 : Obj.Sub (v (q73 (q79 q111))) ≍ Obj.Sub (v (q73 (q79 q112)))) (q114 : HEq (α := Bot (Obj.Sub (v (q73 (q79 q111))))) Sub.instBot
     (β := Bot (Obj.Sub (v (q73 (q79 q112))))) Sub.instBot) => have q120 := (fun (q115 : Bot (Obj.Sub (v (q73 (q79 q111))))) (q116 : Bot (Obj.Sub (v (q73 (q79 q111))))) (q117 : q115 ≍ q116) => have q118 := (@HEq.refl (Obj.Sub (v (q73
     (q79 q111)))) (@Bot.bot (Obj.Sub (v (q73 (q79 q111)))) q115) :); (@Eq.ndrec (Bot (Obj.Sub (v (q73 (q79 q111))))) q115 (fun (self' : Bot (Obj.Sub (v (q73 (q79 q111))))) => @HEq (Obj.Sub (v (q73 (q79 q111)))) (@Bot.bot (Obj.Sub (v (q73
     (q79 q111)))) q115) (Obj.Sub (v (q73 (q79 q111)))) ⊥) q118 q116 (eq_of_heq q117) :) :); (@Eq.ndrec (Type 1) (Obj.Sub (v (q73 (q79 q111)))) (fun (α' : Type 1) => ∀ (self : Bot (Obj.Sub (v (q73 (q79 q111)))))
     (self' : Bot α'), self ≍ self' → HEq (α := Obj.Sub (v (q73 (q79 q111)))) ⊥ (β := α') ⊥) q120 (Obj.Sub (v (q73 (q79 q112)))) (eq_of_heq q113) Sub.instBot Sub.instBot q114 :) :); have q128 := (fun (q123 : NSA.Obj.El q78)
     (q124 : NSA.Obj.El q78) (q125 : v (q73 (q79 q123)) ≍ v (q73 (q79 q124))) => have q126 := (@HEq.refl (Type 1) (Obj.Sub (v (q73 (q79 q123)))) :); (@Eq.ndrec (HX.Obj C) (v (q73 (q79 q123))) (fun X' => Obj.Sub (v (q73
     (q79 q123))) ≍ Obj.Sub X') q126 (v (q73 (q79 q124))) (eq_of_heq q125) :) :); have q129 := (RichMeta.Knot.plug (OnKernel.all q128) (@Petit.knotted q78 _ _ _ _ (@Petit.pull I _ _ _ v hv q78 _ (IsInternal.comp q74 q80))) :);
     have q135 := (fun (q130 : NSA.Obj.El q78) (q131 : NSA.Obj.El q78) (q132 : v (q73 (q79 q130)) ≍ v (q73 (q79 q131))) => have q133 := (@HEq.refl (Bot (Obj.Sub (v (q73 (q79 q130))))) Sub.instBot :); (@Eq.ndrec (HX.Obj C) (v (q73
     (q79 q130))) (fun (X' : HX.Obj C) => HEq (α := Bot (Obj.Sub (v (q73 (q79 q130))))) Sub.instBot (β := Bot (Obj.Sub X')) Sub.instBot) q133 (v (q73 (q79 q131))) (eq_of_heq q132) :) :); have q136 := (RichMeta.Knot.plug (OnKernel.all q135)
     (@Petit.knotted q78 _ _ _ _ (@Petit.pull I _ _ _ v hv q78 _ (IsInternal.comp q74 q80))) :); have q137 := (RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q122) q129) q136 :); have q147 := (fun (q138 : Probe) => have q145 := (fun
     (q139 : Probe) (q140 : NSA.Obj.El (Arr q139.obj q138.obj)) (q141 : NSA.Obj.El q139.obj → NSA.Obj.El q78) (q142 : Plot q141) => have q143 := (Plot.app (IsInternal.legal q74 q139) (Plot.app (IsInternal.legal q80 q139) q142) :); (Plot.app
     (@Sub.legal_bot G κ C q139) (Plot.app (Petit.legal hv q139) q143) :) :); (@plot_fun q138 (fun i => NSA.Obj.El q78) (fun i x => Obj.Sub (v (q73 (q79 x)))) (internalSpace Dyn) C.zoneSpace (fun i => instLawElInternalSpaceDyn q78)
     (fun i x => Sub.instLawZoneSpace) (fun i i_1 => ⊥) q145 :) :); have q148 := (@Sub.rich_petit _ _ _ qi1 _ _ _ (@Petit.pull I _ _ _ v hv q78 _ (IsInternal.comp q74 q80)) (Petit.of_knotted q137 q147) :); (@Richly.ifRule _ _ _ _ _ _ _
     (fun i => LinearOrder.toDecidableLE (q75 (q79 i)) (w (q73 (q79 i)) (q81 i))) _ _ q109 q110 q148 :) :); have q151 := (@Richly.tuple _ _ (fun i k => Obj.Sub (v (q73 i))) C.zoneSpace (fun i k => Sub.instLawZoneSpace) (rzoneSpace C)
     (fun i k => instRLawSubRzoneSpace) (fun i k => if q75 i ≤ w (q73 i) k then u (q73 i) k else ⊥) (Petit.pull hd _ q74) q150 :);
     (@Sub.rich_join _ _ _ qi1 _ _ (fun (q77 : NSA.Obj.El q72) => qi2 (q73 q77)) _ _ (@Petit.pull I _ _ _ v hv q72 q73 q74) q151 :)
   have q154 := @Richly.tuple _ _ (fun i k => Obj.Sub (v i)) C.zoneSpace (fun i k => Sub.instLawZoneSpace) (rzoneSpace C) (fun i k => instRLawSubRzoneSpace) (fun i k => Sub.join fun i_1 => if k ≤ w i i_1 then u i i_1 else ⊥) q71 q153
   exact @rich_make _ _ _ _ _ _ (fun i k => Sub.join fun i_1 => if k ≤ w i i_1 then u i i_1 else ⊥) q3 q6 hv (Petit.of_knotted q40 q61) q154)

theorem rich_combine {f : I → ℝˢ → ℝˢ → ℝˢ} {h : ∀ i, CanCombine G (f i)}
    (hx : Richly x) (hy : Richly y) (hf : Petit f) :
    Richly (fun i => (x i).combine (y i) (f i) (h i)) := by
  obtain ⟨s,_,a,b⟩ := petit_common hx hy
  rw [funext fun i => combine_eq (h i) (a i) (b i)]
  have := petit_ambient hx
  unfold combineVia Rect.lo
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q2 := fun (q1 : NSA.Obj.El I) => @combineVia._proof_3 G (s q1) (s q1)
   have q4 := fun (q3 : NSA.Obj.El I) => @Rect.instNonemptyElGrid G (s q3) (s q3)
   have q6 := fun (q5 : NSA.Obj.El I) => @combineVia._proof_4 _ _ (s q5) (s q5) (h q5)
   have q8 := fun (q7 : NSA.Obj.El I) => Rect.join_lo (a q7) (b q7)
   have q11 := fun (q9 : NSA.Obj.El I) => @combineVia._proof_1 G _ (s q9) (s q9) (CanCombine.legal (h q9))
   have q14 := fun (q12 : NSA.Obj.El I) => @combineVia._proof_2 G κ C (v q12) (x q12) (y q12) (s q12) (s q12)
   let q19 := fixed ℝ
   have q24 := fun (q15 : NSA.Obj.El I) (q16 : NSA.Obj.El I) (q17 : NSA.Obj.El (Rect.grid (s q15) (s q15)) ≍ NSA.Obj.El (Rect.grid (s q16) (s q16))) (q18 : ∀ (x : NSA.Obj.El (Rect.grid (s q15) (s q15))) (y : NSA.Obj.El (Rect.grid (s q16)
     (s q16))), x ≍ y → f q15 (Rect.x x) (Rect.y x) ≍ f q16 (Rect.x y) (Rect.y y)) => have q23 := (fun (q20 : NSA.Obj.El (Rect.grid (s q15) (s q15))) (q21 : NSA.Obj.El (Rect.grid (s q16) (s q16))) (q22 : q20 ≍ q21) => q18 _ _ q22 :);
     (RichMeta.Knot.lambdaEq _ _ _ _ _ _ q17 q23 :)
   have q30 := fun (q25 : NSA.Obj.El I) (q26 : NSA.Obj.El I) (q27 : Rect.grid (s q25) (s q25) ≍ Rect.grid (s q26) (s q26)) => have q28 := (@HEq.refl Type (NSA.Obj.El (Rect.grid (s q25) (s q25))) :);
     (@Eq.ndrec Obj (Rect.grid (s q25) (s q25)) (fun I' => NSA.Obj.El (Rect.grid (s q25) (s q25)) ≍ NSA.Obj.El I') q28 (Rect.grid (s q26) (s q26)) (eq_of_heq q27) :)
   have q41 := fun (q31 : NSA.Obj.El I) (q32 : NSA.Obj.El I) (q33 : Grain.index (s q31) ≍ Grain.index (s q32)) => have q39 := (fun (q34 : Obj) (q35 : Obj) (q36 : q34 = q35) => have q37 := (@HEq.refl Obj (ProdObj (Grain.index
     (s q31)) q34) :); (@Eq.ndrec _ q34 (fun B' => ProdObj (Grain.index (s q31)) q34 ≍ ProdObj (Grain.index (s q31)) B') q37 q35 q36 :) :);
     (@Eq.ndrec Obj (Grain.index (s q31)) (fun A' => ∀ (B B' : Obj), B = B' → ProdObj (Grain.index (s q31)) B ≍ ProdObj A' B') q39 (Grain.index (s q32)) (eq_of_heq q33) (Grain.index (s q31)) (Grain.index (s q32)) (eq_of_heq q33) :)
   have q46 := fun (q42 : NSA.Obj.El I) (q43 : NSA.Obj.El I) (q44 : s q42 ≍ s q43) => @Eq.ndrec (Grain G) (s q42) (fun s' => Grain.index (s q42) ≍ Grain.index s') (@HEq.refl Obj (Grain.index (s q42))) (s q43) (eq_of_heq q44)
   have q47 := RichMeta.Knot.plug (OnKernel.all q46) (Petit.knotted qi2)
   have q54 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Type)))
   let q55 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q19
   have q68 := fun (q48 : Probe) => have q66 := (fun (q49 : Probe) (q50 : NSA.Obj.El (Arr q49.obj q48.obj)) (q51 : NSA.Obj.El q49.obj → NSA.Obj.El I) (q52 : Plot q51) => have q53 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed
     (Option Unit))) Transfer.Prog.empty q49 :); have q58 := (fun (q56 : NSA.Obj.El q49.obj) => @HFinset.pred._proof_1 q19 ((s (q51 q56)).points) :); have q59 := (Plot.app (@Grain.legal_points G q49) (Plot.app (Petit.legal qi2 q49) q52) :);
     have q60 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.2) (@legal_auto _ _ _ q54 q55 q49) q59 :); have q61 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.2 → Prop) _ _ (fun i => HFinset.pred (s (q51 i)).points)
     (@legal_auto _ _ _ q54 q55 q49) (@Transfer.Prog.plot_read _ _ _ _ _ _ q58 q60) :); have q62 := (Transfer.Prog.plot_readType _ (fun ρ => Subtype ρ.2) q61 :); have q63 := (@Transfer.Prog.plot_push _ _ (fun ρ => Type) _ _ (fun i =>
     Grain.index (s (q51 i))) q53 q62 :); have q64 := (@Transfer.Prog.plot_push _ _ (fun ρ => Type) _ _ (fun i => Grain.index (s (q51 i))) q63 q62 :); (Transfer.Prog.plot_readType _ (fun ρ => ρ.1.2 × ρ.2) q64 :) :);
     (@plot_fun q48 (fun i => NSA.Obj.El I) (fun i x => Obj) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawElInternalSpaceDyn (GermKit.U.standard Type)) (fun i i_1 => ProdObj (Grain.index
        (s i_1)) (Grain.index (s i_1))) q66 :)
   have q69 := Petit.of_knotted (RichMeta.Knot.plug (OnKernel.all q41) q47) q68
   have q70 := RichMeta.Knot.plug (OnKernel.all q30) (Petit.knotted q69)
   have q81 := fun (q78 : NSA.Obj.El q19) (q79 : NSA.Obj.El q19) (q80 : q78 ≍ q79) => @HEq.refl Type (NSA.Obj.El q19)
   have q83 := fun (q71 : NSA.Obj.El I) (q72 : NSA.Obj.El I) (q73 : ∀ (x : NSA.Obj.El (Rect.grid (s q71) (s q71))) (y : NSA.Obj.El (Rect.grid (s q72) (s q72))), x ≍ y → f q71 (Rect.x x) ≍ f q72 (Rect.x y)) (q74 : ∀ (x : NSA.Obj.El
     (Rect.grid (s q71) (s q71))) (y : NSA.Obj.El (Rect.grid (s q72) (s q72))), x ≍ y → Rect.y x ≍ Rect.y y) (q75 : NSA.Obj.El (Rect.grid (s q71) (s q71))) (q76 : NSA.Obj.El (Rect.grid (s q72) (s q72))) (q77 : q75 ≍ q76) =>
     RichMeta.Knot.applyEq _ _ _ _ _ _ _ _ (q73 _ _ q77) (q74 _ _ q77) q81
   have q94 := fun (q91 : NSA.Obj.El q19) (q92 : NSA.Obj.El q19) (q93 : q91 ≍ q92) => @HEq.refl Type (NSA.Obj.El q19 → NSA.Obj.El q19)
   have q96 := fun (q84 : NSA.Obj.El I) (q85 : NSA.Obj.El I) (q86 : f q84 ≍ f q85) (q87 : ∀ (x : NSA.Obj.El (Rect.grid (s q84) (s q84))) (y : NSA.Obj.El (Rect.grid (s q85) (s q85))), x ≍ y → Rect.x x ≍ Rect.x y) (q88 : NSA.Obj.El (Rect.grid
     (s q84) (s q84))) (q89 : NSA.Obj.El (Rect.grid (s q85) (s q85))) (q90 : q88 ≍ q89) => RichMeta.Knot.applyEq _ _ _ _ _ _ _ _ q86 (q87 _ _ q90) q94
   have q97 := RichMeta.Knot.plug (OnKernel.all q96) (@Petit.knotted I _ _ _ f hf)
   have q115 := fun (q98 : NSA.Obj.El I) (q99 : NSA.Obj.El I) (q100 : s q98 ≍ s q99) (q101 : NSA.Obj.El (Rect.grid (s q98) (s q98))) (q102 : NSA.Obj.El (Rect.grid (s q99) (s q99))) (q103 : q101 ≍ q102) => have q113 := (fun (q104 : Grain G)
     (q105 : Grain G) (q106 : q104 = q105) => have q111 := (fun (q107 : NSA.Obj.El (Rect.grid (s q98) q104)) (q108 : NSA.Obj.El (Rect.grid (s q98) q104)) (q109 : q107 ≍ q108) => @Eq.ndrec (NSA.Obj.El (Rect.grid (s q98) q104)) q107
     (fun p' => Rect.x q107 ≍ Rect.x p') (@HEq.refl (NSA.Obj.El q19) (Rect.x q107)) q108 (eq_of_heq q109) :); (@Eq.ndrec _ _ (fun r' => ∀ (p : NSA.Obj.El (Rect.grid (s q98) q104)) (p' : NSA.Obj.El (Rect.grid
     (s q98) r')), p ≍ p' → Rect.x p ≍ Rect.x p') q111 _ q106 :) :); (@Eq.ndrec (Grain G) (s q98) (fun s' => ∀ (r r' : Grain G), r = r' → ∀ (p : NSA.Obj.El (Rect.grid (s q98) r)) (p' : NSA.Obj.El
                                                                        (Rect.grid s' r')), p ≍ p' → Rect.x p ≍ Rect.x p') q113 (s q99) (eq_of_heq q100) (s q98) (s q99) (eq_of_heq q100) q101 q102 q103 :)
   have q116 := RichMeta.Knot.plug (OnKernel.all q115) (Petit.knotted qi2)
   have q117 := RichMeta.Knot.plug (OnKernel.all q83) (RichMeta.Knot.plug q97 q116)
   have q135 := fun (q118 : NSA.Obj.El I) (q119 : NSA.Obj.El I) (q120 : s q118 ≍ s q119) (q121 : NSA.Obj.El (Rect.grid (s q118) (s q118))) (q122 : NSA.Obj.El (Rect.grid (s q119) (s q119))) (q123 : q121 ≍ q122) => have q133 := (fun
     (q124 : Grain G) (q125 : Grain G) (q126 : q124 = q125) => have q131 := (fun (q127 : NSA.Obj.El (Rect.grid (s q118) q124)) (q128 : NSA.Obj.El (Rect.grid (s q118) q124)) (q129 : q127 ≍ q128) => @Eq.ndrec (NSA.Obj.El (Rect.grid
     (s q118) q124)) q127 (fun p' => Rect.y q127 ≍ Rect.y p') (@HEq.refl (NSA.Obj.El q19) (Rect.y q127)) q128 (eq_of_heq q129) :); (@Eq.ndrec _ _ (fun r' => ∀ (p : NSA.Obj.El (Rect.grid (s q118) q124)) (p' : NSA.Obj.El (Rect.grid
     (s q118) r')), p ≍ p' → Rect.y p ≍ Rect.y p') q131 _ q126 :) :); (@Eq.ndrec (Grain G) (s q118) (fun s' => ∀ (r r' : Grain G), r = r' → ∀ (p : NSA.Obj.El (Rect.grid (s q118) r)) (p' : NSA.Obj.El
                                                                         (Rect.grid s' r')), p ≍ p' → Rect.y p ≍ Rect.y p') q133 (s q119) (eq_of_heq q120) (s q118) (s q119) (eq_of_heq q120) q121 q122 q123 :)
   have q136 := RichMeta.Knot.plug (OnKernel.all q135) (Petit.knotted qi2)
   have q137 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q24) q70) (RichMeta.Knot.plug q117 q136)
   let q147 := internalSpace Dyn
   have q180 := fun (q138 : Probe) => have q178 := (fun (q139 : Probe) (q140 : NSA.Obj.El (Arr q139.obj q138.obj)) (q141 : NSA.Obj.El q139.obj → NSA.Obj.El I) (q142 : Plot q141) => have q176 := (fun (q143 : Probe) (q144 : NSA.Obj.El
     (Arr q143.obj q139.obj)) (q145 : (j : NSA.Obj.El q143.obj) → NSA.Obj.El (Rect.grid (s (q141 (ieval q144 j))) (s (q141 (ieval q144 j))))) (q146 : Plot q145) => have q148 := (Plot.app (@legal_ieval_const q143.obj q139.obj q144 q143)
     (plot_id q143) :); have q149 := (Plot.app (Petit.legal hf q143) (Plot.app (Plot.asLegal q142 q143) q148) :); have q152 := (fun (q150 : NSA.Obj.El q143.obj) => @ival._proof_1 q19 (HFinset.pred (s (q141 (ieval q144 q150))).points) (ifst
     (q145 q150)) :); have q155 := (fun (q153 : NSA.Obj.El q143.obj) => @HFinset.pred._proof_1 q19 ((s (q141 (ieval q144 q153))).points) :); have q156 := (Plot.app (Petit.legal qi2 q143) (Plot.app (Plot.asLegal q142 q143) q148) :);
     have q157 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.2) (@legal_auto _ _ _ q54 q55 q143) (Plot.app (@Grain.legal_points G q143) q156) :); have q158 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.2 → Prop) _ _ (fun i => HFinset.pred
     (s (q141 (ieval q144 i))).points) (@legal_auto _ _ _ q54 q55 q143) (@Transfer.Prog.plot_read _ _ _ _ _ _ q155 q157) :); have q161 := (fun (q159 : NSA.Obj.El q143.obj) => @ifst._proof_1 (Grain.index (s (q141 (ieval q144 q159))))
     (Grain.index (s (q141 (ieval q144 q159)))) (q145 q159) :); have q162 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q143 :); have q163 := (@Transfer.Prog.plot_push _ _ (fun ρ => Type) _ _ (fun i =>
     Grain.index (s (q141 (ieval q144 i)))) q162 (@Transfer.Prog.plot_readType q143 _ _ _ q158) :); have q164 := (@Transfer.Prog.plot_push _ _ (fun ρ => Type) _ _ (fun i => Grain.index (s (q141 (ieval q144 i)))) q163
     (@Transfer.Prog.plot_readType q143 _ _ _ q158) :); have q165 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 × ρ.2) q164 q146 :); have q166 := (@Transfer.Prog.plot_push _ _ (fun ρ => Subtype ρ.2) (fun i => ISub (HFinset.pred (s (q141
     (ieval q144 i))).points)) _ (fun i => ifst (q145 i)) q158 (@Transfer.Prog.plot_read _ _ _ _ _ _ q161 q165) :); have q167 := (@Plot.app _ _ _ _ _ _ _ _ q149 (fun i => Rect.x (q145 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q152 q166) :);
     have q170 := (fun (q168 : NSA.Obj.El q143.obj) => @ival._proof_1 q19 (HFinset.pred (s (q141 (ieval q144 q168))).points) (isnd (q145 q168)) :); have q173 := (fun (q171 : NSA.Obj.El q143.obj) => @isnd._proof_1 (Grain.index (s (q141
     (ieval q144 q171)))) (Grain.index (s (q141 (ieval q144 q171)))) (q145 q171) :); have q174 := (@Transfer.Prog.plot_push _ _ (fun ρ => Subtype ρ.2) (fun i => ISub (HFinset.pred (s (q141 (ieval q144 i))).points)) _ (fun i => isnd
     (q145 i)) q158 (@Transfer.Prog.plot_read _ _ _ _ _ _ q173 q165) :); (@Plot.app _ _ _ _ _ _ _ _ q167 (fun i => Rect.y (q145 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q170 q174) :) :); (@plot_fun q139 (fun i => NSA.Obj.El (Rect.grid (s
     (q141 i)) (s (q141 i)))) (fun i x => NSA.Obj.El q19) q147 q147 (fun i => instLawElInternalSpaceDyn (Rect.grid (s (q141 i)) (s (q141 i)))) (fun i x => instLawElInternalSpaceDyn q19) (fun i p => f (q141 i) (Rect.x p)
     (Rect.y p)) q176 :) :); (@plot_fun q138 (fun i => NSA.Obj.El I) (fun i x => NSA.Obj.El (Rect.grid (s x) (s x)) → NSA.Obj.El q19) (internalSpace Dyn) (Space.hom q147 q147) (fun i => instLawElInternalSpaceDyn I) (fun i x =>
                                instLawForallHom) (fun i i_1 p => f i_1 (Rect.x p) (Rect.y p)) q178 :)
   have q273 := fun (q181 : Obj) (q182 : NSA.Obj.El q181 → NSA.Obj.El I) (q183 : IsInternal q182) (q184 : (j : NSA.Obj.El q181) → NSA.Obj.El (Rect.grid (s (q182 j)) (s (q182 j)))) (q185 : Petit q184) => have q201 := (fun
     (q186 : NSA.Obj.El q181) (q187 : NSA.Obj.El q181) (q188 : s (q182 q186) ≍ s (q182 q187)) (q189 : q184 q186 ≍ q184 q187) => have q199 := (fun (q190 : Grain G) (q191 : Grain G) (q192 : q190 = q191) => have q197 := (fun (q193 : NSA.Obj.El
     (Rect.grid (s (q182 q186)) q190)) (q194 : NSA.Obj.El (Rect.grid (s (q182 q186)) q190)) (q195 : q193 ≍ q194) => @Eq.ndrec (NSA.Obj.El (Rect.grid (s (q182 q186)) q190)) q193 (fun p' => Rect.x q193 ≍ Rect.x p') (@HEq.refl (NSA.Obj.El q19)
     (Rect.x q193)) q194 (eq_of_heq q195) :); (@Eq.ndrec _ _ (fun r' => ∀ (p : NSA.Obj.El (Rect.grid (s (q182 q186)) q190)) (p' : NSA.Obj.El (Rect.grid (s (q182 q186)) r')), p ≍ p' → Rect.x p ≍ Rect.x p') q197 _ q192 :) :); (@Eq.ndrec
     (Grain G) (s (q182 q186)) (fun s' => ∀ (r r' : Grain G), r = r' → ∀ (p : NSA.Obj.El (Rect.grid (s (q182 q186)) r)) (p' : NSA.Obj.El (Rect.grid s' r')), p ≍ p' → Rect.x p ≍ Rect.x p') q199 (s (q182 q187)) (eq_of_heq q188) (s
     (q182 q186)) (s (q182 q187)) (eq_of_heq q188) (q184 q186) (q184 q187) q189 :) :); have q202 := (RichMeta.Knot.plug (OnKernel.all q201) (Petit.knotted (Petit.pull qi2 _ q183)) :); have q227 := (fun (q203 : Probe) => have q225 := (fun
     (q204 : Probe) (q205 : NSA.Obj.El (Arr q204.obj q203.obj)) (q206 : NSA.Obj.El q204.obj → NSA.Obj.El q181) (q207 : Plot q206) => have q210 := (fun (q208 : NSA.Obj.El q204.obj) => @ival._proof_1 q19 (HFinset.pred (s (q182
     (q206 q208))).points) (ifst (q184 (q206 q208))) :); have q213 := (fun (q211 : NSA.Obj.El q204.obj) => @HFinset.pred._proof_1 q19 ((s (q182 (q206 q211))).points) :); have q214 := (Plot.app (Petit.legal qi2 q204) (Plot.app
     (IsInternal.legal q183 q204) q207) :); have q215 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.2) (@legal_auto _ _ _ q54 q55 q204) (Plot.app (@Grain.legal_points G q204) q214) :); have q216 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
     ρ.2 → Prop) _ _ (fun i => HFinset.pred (s (q182 (q206 i))).points) (@legal_auto _ _ _ q54 q55 q204) (@Transfer.Prog.plot_read _ _ _ _ _ _ q213 q215) :); have q219 := (fun (q217 : NSA.Obj.El q204.obj) => @ifst._proof_1 (Grain.index (s
     (q182 (q206 q217)))) (Grain.index (s (q182 (q206 q217)))) (q184 (q206 q217)) :); have q220 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q204 :); have q221 := (@Transfer.Prog.plot_push _ _
     (fun ρ => Type) _ _ (fun i => Grain.index (s (q182 (q206 i)))) q220 (@Transfer.Prog.plot_readType q204 _ _ _ q216) :); have q222 := (@Transfer.Prog.plot_push _ _ (fun ρ => Type) _ _ (fun i => Grain.index (s (q182 (q206 i)))) q221
     (@Transfer.Prog.plot_readType q204 _ _ _ q216) :); have q223 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 × ρ.2) q222 (Plot.app (Petit.legal q185 q204) q207) :); have q224 := (@Transfer.Prog.plot_push _ _ (fun ρ => Subtype ρ.2)
     (fun i => ISub (HFinset.pred (s (q182 (q206 i))).points)) _ (fun i => ifst (q184 (q206 i))) q216 (@Transfer.Prog.plot_read _ _ _ _ _ _ q219 q223) :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q210 q224 :) :); (@plot_fun q203 (fun i =>
     NSA.Obj.El q181) (fun i x => NSA.Obj.El q19) (internalSpace Dyn) q147 (fun i => instLawElInternalSpaceDyn q181) (fun i x => instLawElInternalSpaceDyn q19) (fun i i_1 => Rect.x (q184 i_1)) q225 :) :); have q228 := (Petit.of_knotted
     (RichMeta.Knot.plug q202 (Petit.knotted q185)) q227 :); have q244 := (fun (q229 : NSA.Obj.El q181) (q230 : NSA.Obj.El q181) (q231 : s (q182 q229) ≍ s (q182 q230)) (q232 : q184 q229 ≍ q184 q230) => have q242 := (fun (q233 : Grain G)
     (q234 : Grain G) (q235 : q233 = q234) => have q240 := (fun (q236 : NSA.Obj.El (Rect.grid (s (q182 q229)) q233)) (q237 : NSA.Obj.El (Rect.grid (s (q182 q229)) q233)) (q238 : q236 ≍ q237) => @Eq.ndrec (NSA.Obj.El (Rect.grid (s
     (q182 q229)) q233)) q236 (fun p' => Rect.y q236 ≍ Rect.y p') (@HEq.refl (NSA.Obj.El q19) (Rect.y q236)) q237 (eq_of_heq q238) :); (@Eq.ndrec _ _ (fun r' => ∀ (p : NSA.Obj.El (Rect.grid (s (q182 q229)) q233)) (p' : NSA.Obj.El (Rect.grid
     (s (q182 q229)) r')), p ≍ p' → Rect.y p ≍ Rect.y p') q240 _ q235 :) :); (@Eq.ndrec (Grain G) (s (q182 q229)) (fun s' => ∀ (r r' : Grain G), r = r' → ∀ (p : NSA.Obj.El (Rect.grid (s (q182 q229)) r)) (p' : NSA.Obj.El
     (Rect.grid s' r')), p ≍ p' → Rect.y p ≍ Rect.y p') q242 (s (q182 q230)) (eq_of_heq q231) (s (q182 q229)) (s (q182 q230)) (eq_of_heq q231) (q184 q229) (q184 q230) q232 :) :); have q245 := (RichMeta.Knot.plug (OnKernel.all q244)
     (Petit.knotted (Petit.pull qi2 _ q183)) :); have q270 := (fun (q246 : Probe) => have q268 := (fun (q247 : Probe) (q248 : NSA.Obj.El (Arr q247.obj q246.obj)) (q249 : NSA.Obj.El q247.obj → NSA.Obj.El q181) (q250 : Plot q249) =>
     have q253 := (fun (q251 : NSA.Obj.El q247.obj) => @ival._proof_1 q19 (HFinset.pred (s (q182 (q249 q251))).points) (isnd (q184 (q249 q251))) :); have q256 := (fun (q254 : NSA.Obj.El q247.obj) => @HFinset.pred._proof_1 q19 ((s (q182
     (q249 q254))).points) :); have q257 := (Plot.app (Petit.legal qi2 q247) (Plot.app (IsInternal.legal q183 q247) q250) :); have q258 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.2) (@legal_auto _ _ _ q54 q55 q247) (Plot.app
     (@Grain.legal_points G q247) q257) :); have q259 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.2 → Prop) _ _ (fun i => HFinset.pred (s (q182 (q249 i))).points) (@legal_auto _ _ _ q54 q55 q247)
     (@Transfer.Prog.plot_read _ _ _ _ _ _ q256 q258) :); have q262 := (fun (q260 : NSA.Obj.El q247.obj) => @isnd._proof_1 (Grain.index (s (q182 (q249 q260)))) (Grain.index (s (q182 (q249 q260)))) (q184 (q249 q260)) :);
     have q263 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q247 :); have q264 := (@Transfer.Prog.plot_push _ _ (fun ρ => Type) _ _ (fun i => Grain.index (s (q182 (q249 i)))) q263
     (@Transfer.Prog.plot_readType q247 _ _ _ q259) :); have q265 := (@Transfer.Prog.plot_push _ _ (fun ρ => Type) _ _ (fun i => Grain.index (s (q182 (q249 i)))) q264 (@Transfer.Prog.plot_readType q247 _ _ _ q259) :);
     have q266 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 × ρ.2) q265 (Plot.app (Petit.legal q185 q247) q250) :); have q267 := (@Transfer.Prog.plot_push _ _ (fun ρ => Subtype ρ.2) (fun i => ISub (HFinset.pred (s (q182
     (q249 i))).points)) _ (fun i => isnd (q184 (q249 i))) q259 (@Transfer.Prog.plot_read _ _ _ _ _ _ q262 q266) :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q253 q267 :) :); (@plot_fun q246 (fun i => NSA.Obj.El q181) (fun i x =>
     NSA.Obj.El q19) (internalSpace Dyn) q147 (fun i => instLawElInternalSpaceDyn q181) (fun i x => instLawElInternalSpaceDyn q19) (fun i i_1 => Rect.y (q184 i_1)) q268 :) :); have q271 := (Petit.of_knotted (RichMeta.Knot.plug q245
     (Petit.knotted q185)) q270 :); (@Sub.rich_inf _ _ _ qi1 _ _ _ _ (rich_cut_apply (Richly.pull hx _ q183) q228) (rich_cut_apply (Richly.pull hy _ q183) q271) :)
   have q274 := @Richly.tuple _ _ (fun i k => Obj.Sub (v i)) C.zoneSpace (fun i k => Sub.instLawZoneSpace) (rzoneSpace C) (fun i k => instRLawSubRzoneSpace) (fun i k => (x i).cut (Rect.x k) ⊓ (y i).cut (Rect.y k)) q69 q273
   exact @rich_span _ _ _ qi1 _ _ _ q2 q4 _ (fun i k => (x i).cut (Rect.x k) ⊓ (y i).cut (Rect.y k)) q6 q8 q11 q14 this (Petit.of_knotted q137 q180) q274)

theorem rich_add (hx : Richly x) (hy : Richly y) :
    Richly (fun i => x i + y i) :=
  rich_combine hx hy (by (set_option backward.isDefEq.respectTransparency false in
                          let q10 := internalSpace Dyn
                          have q28 := fun (q1 : Probe) => have q26 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El I) (q5 : Plot q4) => have q24 := (fun (q6 : Probe) (q7 : NSA.Obj.El
                            (Arr q6.obj q2.obj)) (q8 : NSA.Obj.El q6.obj → NSA.Obj.El (fixed ℝ)) (q9 : Plot q8) => have q22 := (fun (q11 : Probe) (q12 : NSA.Obj.El (Arr q11.obj q6.obj)) (q13 : NSA.Obj.El q11.obj → NSA.Obj.El (fixed ℝ))
                            (q14 : Plot q13) => have q17 := (fun (q15 : NSA.Obj.El q11.obj) => @instAddHy._proof_1 ℝ Real.instAdd (q8 (ieval q12 q15)) (q13 q15) :); have q18 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed
                            (Option Unit))) Transfer.Prog.empty q11 :); have q19 := (Plot.app (@legal_ieval_const q11.obj q6.obj q12 q11) (plot_id q11) :); have q20 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q18 (Plot.app
                            (Plot.asLegal q9 q11) q19) :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q17 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q20 q14) :) :); (@plot_fun q6 (fun i => NSA.Obj.El (fixed ℝ)) (fun i x => NSA.Obj.El
                            (fixed ℝ)) q10 q10 (fun i => instLawElInternalSpaceDyn (fixed ℝ)) (fun i x => instLawElInternalSpaceDyn (fixed ℝ)) (fun i x2 => q8 i + x2) q22 :) :); (@plot_fun q2 (fun i => NSA.Obj.El (fixed ℝ)) (fun i x =>
                            NSA.Obj.El (fixed ℝ) → NSA.Obj.El (fixed ℝ)) q10 (Space.hom q10 q10) (fun i => instLawElInternalSpaceDyn (fixed ℝ)) (fun i x => instLawForallHom) (fun i x1 x2 => x1 + x2) q24 :) :);
                            (@plot_fun q1 (fun i => NSA.Obj.El I) (fun i x => NSA.Obj.El (fixed ℝ) → NSA.Obj.El (fixed ℝ) → NSA.Obj.El (fixed ℝ)) (internalSpace Dyn) (Space.hom q10 (Space.hom q10 q10)) (fun i => instLawElInternalSpaceDyn I)
                               (fun i x => instLawForallHom) (fun i i_1 x1 x2 => x1 + x2) q26 :)
                          exact Petit.of_knotted (@Knotted.const I _ _) q28))

theorem rich_rescore {f : I → ℝˢ → ℝˢ} {m : ∀ i, Monotone (f i)}
    {b : ∀ i ⦃x⦄, G.Mod x → G.Mod (f i x)} {l : ∀ i, Legal (f i)}
    (hx : Richly x) (hf : Petit f) :
    Richly (fun i => (x i).rescore (f i) (m i) (b i) (l i)) := by unfold rescore; (set_option backward.isDefEq.respectTransparency false in
                                                                                   rename_i qi1
                                                                                   have q2 := fun (q1 : NSA.Obj.El I) => rescore._proof_2 _ (m q1) (b q1) (l q1)
                                                                                   let q6 := fixed ℝ
                                                                                   have q12 := fun (q3 : NSA.Obj.El I) (q4 : NSA.Obj.El I) (q5 : ∀ (x y : NSA.Obj.El q6), x ≍ y → (fun (x_1 : NSA.Obj.El q6) => f q3 x) ≍ fun
                                                                                     (x : NSA.Obj.El q6) => f q4 y) => have q10 := (fun (q7 : NSA.Obj.El q6) (q8 : NSA.Obj.El q6) (q9 : q7 ≍ q8) => q5 _ _ q9 :);
                                                                                     (RichMeta.Knot.lambdaEq _ _ _ _ _ _ (@HEq.refl Type (NSA.Obj.El q6)) q10 :)
                                                                                   have q24 := fun (q13 : NSA.Obj.El I) (q14 : NSA.Obj.El I) (q15 : ∀ (x y : NSA.Obj.El q6), x ≍ y → f q13 x ≍ f q14 y) (q16 : NSA.Obj.El q6)
                                                                                     (q17 : NSA.Obj.El q6) (q18 : q16 ≍ q17) => have q22 := (fun (q19 : NSA.Obj.El q6) (q20 : NSA.Obj.El q6) (q21 : q19 ≍ q20) => q15 _ _ q18 :);
                                                                                     (RichMeta.Knot.lambdaEq _ _ _ _ _ _ (@HEq.refl Type (NSA.Obj.El q6)) q22 :)
                                                                                   have q34 := fun (q31 : NSA.Obj.El q6) (q32 : NSA.Obj.El q6) (q33 : q31 ≍ q32) => @HEq.refl Type (NSA.Obj.El q6)
                                                                                   have q36 := fun (q25 : NSA.Obj.El I) (q26 : NSA.Obj.El I) (q27 : f q25 ≍ f q26) (q28 : NSA.Obj.El q6) (q29 : NSA.Obj.El q6) (q30 : q28 ≍ q29) =>
                                                                                     RichMeta.Knot.applyEq _ _ _ _ _ _ _ _ q27 q30 q34
                                                                                   have q37 := RichMeta.Knot.plug (OnKernel.all q36) (@Petit.knotted I _ _ _ f hf)
                                                                                   have q38 := RichMeta.Knot.plug (OnKernel.all q12) (RichMeta.Knot.plug (OnKernel.all q24) q37)
                                                                                   let q48 := internalSpace Dyn
                                                                                   have q63 := fun (q39 : Probe) => have q61 := (fun (q40 : Probe) (q41 : NSA.Obj.El (Arr q40.obj q39.obj)) (q42 : NSA.Obj.El q40.obj → NSA.Obj.El I)
                                                                                     (q43 : Plot q42) => have q59 := (fun (q44 : Probe) (q45 : NSA.Obj.El (Arr q44.obj q40.obj)) (q46 : NSA.Obj.El q44.obj → NSA.Obj.El q6) (q47 : Plot q46) =>
                                                                                     have q57 := (fun (q49 : Probe) (q50 : NSA.Obj.El (Arr q49.obj q44.obj)) (q51 : NSA.Obj.El q49.obj → NSA.Obj.El q6) (q52 : Plot q51) =>
                                                                                     have q53 := (Plot.app (@legal_ieval_const q49.obj q44.obj q50 q49) (plot_id q49) :); have q54 := (Plot.app
                                                                                     (@legal_ieval_const q44.obj q40.obj q45 q49) q53 :); have q55 := (Plot.app (Petit.legal hf q49) (Plot.app (Plot.asLegal q43 q49) q54) :); (Plot.app q55
                                                                                     (Plot.app (Plot.asLegal q47 q49) q53) :) :); (@plot_fun q44 (fun i => NSA.Obj.El q6) (fun i x => NSA.Obj.El q6) q48 q48 (fun i =>
                                                                                     instLawElInternalSpaceDyn q6) (fun i x => instLawElInternalSpaceDyn q6) (fun i x => f (q42 (ieval q45 i)) (q46 i)) q57 :) :); (@plot_fun q40 (fun i =>
                                                                                     NSA.Obj.El q6) (fun i x => NSA.Obj.El q6 → NSA.Obj.El q6) q48 (Space.hom q48 q48) (fun i => instLawElInternalSpaceDyn q6) (fun i x => instLawForallHom)
                                                                                     (fun i x x_1 => f (q42 i) x) q59 :) :); (@plot_fun q39 (fun i => NSA.Obj.El I) (fun i x => NSA.Obj.El q6 → NSA.Obj.El q6 → NSA.Obj.El q6)
                                                                                                                                (internalSpace Dyn) (Space.hom q48 (Space.hom q48 q48)) (fun i => instLawElInternalSpaceDyn I) (fun i x =>
                                                                                                                                instLawForallHom) (fun i i_1 x x_1 => f i_1 x) q61 :)
                                                                                   exact @rich_combine _ _ _ qi1 _ _ _ _ _ q2 hx hx (Petit.of_knotted q38 q63))

variable {a b : I → ℝˢ} {ma : ∀ i, G.Mod (a i)} {mb : ∀ i, G.Mod (b i)}

theorem rich_shift (hx : Richly x) (ha : Petit a) :
    Richly (fun i => (x i).shift (a i) (ma i)) := by unfold shift; (set_option backward.isDefEq.respectTransparency false in
                                                                    rename_i qi1
                                                                    let q4 := fixed ℝ
                                                                    have q6 := fun (q2 : NSA.Obj.El I) (q3 : NSA.Obj.El q4) (q5 : Scale.Mod G q3) => Scale.Mod.add q5 (ma q2)
                                                                    have q16 := fun (q8 : NSA.Obj.El I) (q9 : NSA.Obj.El I) (q10 : ∀ (x y : NSA.Obj.El q4), x ≍ y → x + a q8 ≍ y + a q9) => have q14 := (fun (q11 : NSA.Obj.El q4)
                                                                      (q12 : NSA.Obj.El q4) (q13 : q11 ≍ q12) => q10 _ _ q13 :); (RichMeta.Knot.lambdaEq _ _ _ _ _ _ (@HEq.refl Type (NSA.Obj.El q4)) q14 :)
                                                                    have q29 := fun (q17 : NSA.Obj.El I) (q18 : NSA.Obj.El I) (q19 : a q17 ≍ a q18) (q20 : NSA.Obj.El q4) (q21 : NSA.Obj.El q4) (q22 : q20 ≍ q21) => have q27 := (fun
                                                                      (q23 : NSA.Obj.El q4) (q24 : NSA.Obj.El q4) (q25 : q23 = q24) => @Eq.ndrec _ q23 (fun a' => q20 + q23 ≍ q20 + a') (@HEq.refl (NSA.Obj.El q4) (q20 + q23)) q24 q25 :);
                                                                      (@Eq.ndrec (NSA.Obj.El q4) q20 (fun a' => ∀ (a a'_1 : NSA.Obj.El q4), a = a'_1 → q20 + a ≍ a' + a'_1) q27 q21 (eq_of_heq q22) (a q17) (a q18) (eq_of_heq q19) :)
                                                                    have q30 := RichMeta.Knot.plug (OnKernel.all q29) (Petit.knotted ha)
                                                                    have q51 := fun (q31 : Probe) => have q49 := (fun (q32 : Probe) (q33 : NSA.Obj.El (Arr q32.obj q31.obj)) (q34 : NSA.Obj.El q32.obj → NSA.Obj.El I) (q35 : Plot q34) =>
                                                                      have q47 := (fun (q36 : Probe) (q37 : NSA.Obj.El (Arr q36.obj q32.obj)) (q38 : NSA.Obj.El q36.obj → NSA.Obj.El q4) (q39 : Plot q38) => have q42 := (fun
                                                                      (q40 : NSA.Obj.El q36.obj) => @instAddHy._proof_1 ℝ Real.instAdd (q38 q40) (a (q34 (ieval q37 q40))) :); have q43 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed
                                                                      (Option Unit))) Transfer.Prog.empty q36 :); have q44 := (Plot.app (@legal_ieval_const q36.obj q32.obj q37 q36) (plot_id q36) :); have q45 := (Plot.app
                                                                      (Petit.legal ha q36) (Plot.app (Plot.asLegal q35 q36) q44) :); have q46 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ =>
                                                                      ℝ) q43 q39) q45 :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q42 q46 :) :); (@plot_fun q32 (fun i => NSA.Obj.El q4) (fun i x => NSA.Obj.El q4) (internalSpace Dyn)
                                                                      (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn q4) (fun i x => instLawElInternalSpaceDyn q4) (fun i x => x + a (q34 i)) q47 :) :);
                                                                      (@plot_fun q31 (fun i => NSA.Obj.El I) (fun i x => NSA.Obj.El q4 → NSA.Obj.El q4) (internalSpace Dyn) (Space.hom (internalSpace Dyn) (internalSpace Dyn)) (fun i =>
                                                                         instLawElInternalSpaceDyn I) (fun i x => instLawForallHom) (fun i i_1 x => x + a i_1) q49 :)
                                                                    have q52 := Petit.of_knotted (RichMeta.Knot.plug (OnKernel.all q16) q30) q51
                                                                    exact @rich_rescore _ _ _ qi1 _ _ _ _ (fun (q1 : NSA.Obj.El I) => shift._proof_2 (a q1)) q6 (fun (q7 : NSA.Obj.El I) => shift._proof_1 (a q7)) hx q52)

theorem rich_scale (hx : Richly x) (ha : Petit a) :
    Richly (fun i => (x i).scale (a i) (ma i)) := by unfold scale; (set_option backward.isDefEq.respectTransparency false in
                                                                    rename_i qi1
                                                                    have q3 := fun (q2 : NSA.Obj.El I) => scale._proof_3 _ (ma q2)
                                                                    let q8 := fixed ℝ
                                                                    have q14 := fun (q5 : NSA.Obj.El I) (q6 : NSA.Obj.El I) (q7 : ∀ (x y : NSA.Obj.El q8), x ≍ y → max (a q5) 0 * x ≍ max (a q6) 0 * y) => have q12 := (fun (q9 : NSA.Obj.El q8)
                                                                      (q10 : NSA.Obj.El q8) (q11 : q9 ≍ q10) => q7 _ _ q11 :); (RichMeta.Knot.lambdaEq _ _ _ _ _ _ (@HEq.refl Type (NSA.Obj.El q8)) q12 :)
                                                                    have q27 := fun (q15 : NSA.Obj.El I) (q16 : NSA.Obj.El I) (q17 : max (a q15) 0 ≍ max (a q16) 0) (q18 : NSA.Obj.El q8) (q19 : NSA.Obj.El q8) (q20 : q18 ≍ q19) =>
                                                                      have q25 := (fun (q21 : NSA.Obj.El q8) (q22 : NSA.Obj.El q8) (q23 : q21 = q22) => @Eq.ndrec _ q21 (fun a' => max (a q15) 0 * q21 ≍ max (a q15) 0 * a') (@HEq.refl
                                                                      (NSA.Obj.El q8) (max (a q15) 0 * q21)) q22 q23 :); (@Eq.ndrec (NSA.Obj.El q8) (max (a q15) 0) (fun a' => ∀ (a_1 a'_1 : NSA.Obj.El q8), a_1 = a'_1 → max
                                                                                                                            (a q15) 0 * a_1 ≍ a' * a'_1) q25 (max (a q16) 0) (eq_of_heq q17) q18 q19 (eq_of_heq q20) :)
                                                                    have q37 := fun (q28 : NSA.Obj.El I) (q29 : NSA.Obj.El I) (q30 : a q28 ≍ a q29) => have q35 := (fun (q31 : NSA.Obj.El q8) (q32 : NSA.Obj.El q8) (q33 : q31 = q32) =>
                                                                      @Eq.ndrec _ q31 (fun a' => max (a q28) q31 ≍ max (a q28) a') (@HEq.refl (NSA.Obj.El q8) (max (a q28) q31)) q32 q33 :);
                                                                      (@Eq.ndrec (NSA.Obj.El q8) (a q28) (fun a' => ∀ (a_1 a'_1 : NSA.Obj.El q8), a_1 = a'_1 → max (a q28) a_1 ≍ max a' a'_1) q35 (a q29) (eq_of_heq q30) 0 0 (eq_of_heq
                                                                      (@HEq.refl (NSA.Obj.El q8) 0)) :)
                                                                    have q38 := RichMeta.Knot.plug (OnKernel.all q37) (Petit.knotted ha)
                                                                    have q39 := RichMeta.Knot.plug (OnKernel.all q14) (RichMeta.Knot.plug (OnKernel.all q27) q38)
                                                                    have q65 := fun (q40 : Probe) => have q63 := (fun (q41 : Probe) (q42 : NSA.Obj.El (Arr q41.obj q40.obj)) (q43 : NSA.Obj.El q41.obj → NSA.Obj.El I) (q44 : Plot q43) =>
                                                                      have q61 := (fun (q45 : Probe) (q46 : NSA.Obj.El (Arr q45.obj q41.obj)) (q47 : NSA.Obj.El q45.obj → NSA.Obj.El q8) (q48 : Plot q47) => have q51 := (fun
                                                                      (q49 : NSA.Obj.El q45.obj) => @instMulHy._proof_1 ℝ Real.instMul (max (a (q43 (ieval q46 q49))) 0) (q47 q49) :); have q52 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed
                                                                      (Option Unit))) Transfer.Prog.empty q45 :); have q55 := (fun (q53 : NSA.Obj.El q45.obj) => @instMaxHy._proof_1 ℝ Real.instMax (a (q43 (ieval q46 q53))) 0 :);
                                                                      have q56 := (Plot.app (@legal_ieval_const q45.obj q41.obj q46 q45) (plot_id q45) :); have q57 := (Plot.app (Petit.legal ha q45) (Plot.app (Plot.asLegal q44 q45) q56) :);
                                                                      have q58 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q52 q57) (@legal_auto _ _ _ (NSA.instAllLegalEl q8) 0 q45) :);
                                                                      have q59 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q52 (@Transfer.Prog.plot_read _ _ _ _ _ _ q55 q58) :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q51
                                                                      (Transfer.Prog.plot_push _ (fun ρ => ℝ) q59 q48) :) :); (@plot_fun q41 (fun i => NSA.Obj.El q8) (fun i x => NSA.Obj.El q8) (internalSpace Dyn) (internalSpace Dyn)
                                                                      (fun i => instLawElInternalSpaceDyn q8) (fun i x => instLawElInternalSpaceDyn q8) (fun i x => max (a (q43 i)) 0 * x) q61 :) :);
                                                                      (@plot_fun q40 (fun i => NSA.Obj.El I) (fun i x => NSA.Obj.El q8 → NSA.Obj.El q8) (internalSpace Dyn) (Space.hom (internalSpace Dyn) (internalSpace Dyn)) (fun i =>
                                                                         instLawElInternalSpaceDyn I) (fun i x => instLawForallHom) (fun i i_1 x => max (a i_1) 0 * x) q63 :)
                                                                    exact @rich_rescore _ _ _ qi1 _ _ _ _ (fun (q1 : NSA.Obj.El I) => scale._proof_2 (a q1)) q3 (fun (q4 : NSA.Obj.El I) => scale._proof_1 (a q4)) hx
                                                                      (Petit.of_knotted q39 q65))

theorem rich_seg (hx : Richly x) (hy : Richly y) (ha : Petit a) :
    Richly (fun i => (x i).seg (y i) (a i)) := by unfold seg; (set_option backward.isDefEq.respectTransparency false in
                                                               rename_i qi1
                                                               have q2 := fun (q1 : NSA.Obj.El I) => @seg._proof_1 G (a q1)
                                                               let q6 := fixed ℝ
                                                               have q8 := fun (q3 : NSA.Obj.El I) (q4 : NSA.Obj.El I) (q5 : min (max (a q3) 0) 1 ≍ min (max (a q4) 0) 1) => @Eq.ndrec _ (min (max (a q3) 0) 1) (fun a' => 1 - min (max
                                                                 (a q3) 0) 1 ≍ 1 - a') (@HEq.refl _ _) (min (max (a q4) 0) 1) (eq_of_heq q5)
                                                               have q19 := fun (q9 : NSA.Obj.El I) (q10 : NSA.Obj.El I) (q11 : max (a q9) 0 ≍ max (a q10) 0) => have q17 := (fun (q12 : NSA.Obj.El q6) (q13 : NSA.Obj.El q6)
                                                                 (q14 : q12 = q13) => have q15 := (@HEq.refl (NSA.Obj.El q6) (min (max (a q9) 0) q12) :); (@Eq.ndrec _ q12 (fun a' => min (max (a q9) 0) q12 ≍ min (max
                                                                 (a q9) 0) a') q15 q13 q14 :) :); (@Eq.ndrec (NSA.Obj.El q6) (max (a q9) 0) (fun a' => ∀ (a_1 a'_1 : NSA.Obj.El q6), a_1 = a'_1 → min (max (a q9) 0) a_1 ≍ min a' a'_1) q17 (max
                                                                                                     (a q10) 0) (eq_of_heq q11) 1 1 (eq_of_heq (@HEq.refl (NSA.Obj.El q6) 1)) :)
                                                               have q29 := fun (q20 : NSA.Obj.El I) (q21 : NSA.Obj.El I) (q22 : a q20 ≍ a q21) => have q27 := (fun (q23 : NSA.Obj.El q6) (q24 : NSA.Obj.El q6) (q25 : q23 = q24) =>
                                                                 @Eq.ndrec _ q23 (fun a' => max (a q20) q23 ≍ max (a q20) a') (@HEq.refl (NSA.Obj.El q6) (max (a q20) q23)) q24 q25 :);
                                                                 (@Eq.ndrec (NSA.Obj.El q6) (a q20) (fun a' => ∀ (a_1 a'_1 : NSA.Obj.El q6), a_1 = a'_1 → max (a q20) a_1 ≍ max a' a'_1) q27 (a q21) (eq_of_heq q22) 0 0 (eq_of_heq (@HEq.refl
                                                                 (NSA.Obj.El q6) 0)) :)
                                                               have q30 := RichMeta.Knot.plug (OnKernel.all q29) (Petit.knotted ha)
                                                               have q31 := RichMeta.Knot.plug (OnKernel.all q8) (RichMeta.Knot.plug (OnKernel.all q19) q30)
                                                               have q40 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℝ)))
                                                               have q56 := fun (q32 : Probe) => have q54 := (fun (q33 : Probe) (q34 : NSA.Obj.El (Arr q33.obj q32.obj)) (q35 : NSA.Obj.El q33.obj → NSA.Obj.El I) (q36 : Plot q35) =>
                                                                 have q39 := (fun (q37 : NSA.Obj.El q33.obj) => @instSubHy._proof_1 ℝ Real.instSub 1 (min (max (a (q35 q37)) 0) 1) :); have q41 := (@legal_auto _ _ _ q40
                                                                 (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q6 Transfer.Prog.empty 1) q33 :); have q44 := (fun (q42 : NSA.Obj.El q33.obj) => @instMinHy._proof_1 ℝ Real.instMin (max (a
                                                                 (q35 q42)) 0) 1 :); have q45 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q33 :); have q48 := (fun (q46 : NSA.Obj.El q33.obj) =>
                                                                 @instMaxHy._proof_1 ℝ Real.instMax (a (q35 q46)) 0 :); have q49 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q45 (Plot.app (Petit.legal ha q33) q36) :);
                                                                 have q50 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q49 (@legal_auto _ _ _ (NSA.instAllLegalEl q6) 0 q33) :); have q51 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q45
                                                                 (@Transfer.Prog.plot_read _ _ _ _ _ _ q48 q50) :); have q52 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q51 (@legal_auto _ _ _ (NSA.instAllLegalEl q6) 1 q33) :);
                                                                 have q53 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q41 (@Transfer.Prog.plot_read _ _ _ _ _ _ q44 q52) :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q39 q53 :) :);
                                                                 (@plot_fun q32 (fun i => NSA.Obj.El I) (fun i x => NSA.Obj.El q6) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x =>
                                                                    instLawElInternalSpaceDyn q6) (fun i i_1 => 1 - min (max (a i_1) 0) 1) q54 :)
                                                               have q57 := @rich_scale _ _ _ qi1 _ _ _ _ q2 hx (Petit.of_knotted q31 q56)
                                                               have q59 := fun (q58 : NSA.Obj.El I) => @seg._proof_2 G (a q58)
                                                               have q78 := fun (q60 : Probe) => have q76 := (fun (q61 : Probe) (q62 : NSA.Obj.El (Arr q61.obj q60.obj)) (q63 : NSA.Obj.El q61.obj → NSA.Obj.El I) (q64 : Plot q63) =>
                                                                 have q67 := (fun (q65 : NSA.Obj.El q61.obj) => @instMinHy._proof_1 ℝ Real.instMin (max (a (q63 q65)) 0) 1 :); have q68 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed
                                                                 (Option Unit))) Transfer.Prog.empty q61 :); have q71 := (fun (q69 : NSA.Obj.El q61.obj) => @instMaxHy._proof_1 ℝ Real.instMax (a (q63 q69)) 0 :);
                                                                 have q72 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q68 (Plot.app (Petit.legal ha q61) q64) :); have q73 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q72 (@legal_auto _ _ _
                                                                 (NSA.instAllLegalEl q6) 0 q61) :); have q74 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q68 (@Transfer.Prog.plot_read _ _ _ _ _ _ q71 q73) :);
                                                                 have q75 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q74 (@legal_auto _ _ _ (NSA.instAllLegalEl q6) 1 q61) :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q67 q75 :) :);
                                                                 (@plot_fun q60 (fun i => NSA.Obj.El I) (fun i x => NSA.Obj.El q6) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x =>
                                                                    instLawElInternalSpaceDyn q6) (fun i i_1 => min (max (a i_1) 0) 1) q76 :)
                                                               have q79 := Petit.of_knotted (RichMeta.Knot.plug (OnKernel.all q19) q30) q78
                                                               exact @rich_add _ _ _ qi1 _ _ _ _ q57 (@rich_scale _ _ _ qi1 _ _ _ _ q59 hy q79))

theorem rich_clamp (hx : Richly x) (ha : Petit a) (hb : Petit b) :
    Richly (fun i => (x i).clamp (a i) (b i) (ma i) (mb i)) := by
  have := petit_ambient hx
  unfold clamp; (set_option backward.isDefEq.respectTransparency false in
                 rename_i qi1
                 have q16 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) (q3 : v q1 ≍ v q2) (q4 : a q1 ≍ a q2) => have q14 := (fun (q5 : NSA.Obj.El (fixed ℝ)) (q6 : NSA.Obj.El (fixed ℝ)) (q7 : q5 = q6) => have q12 := (fun
                   (q8 : Scale.Mod G q5) (q9 : Scale.Mod G q5) (q10 : q8 ≍ q9) => @Eq.ndrec _ q8 (fun ma' => const (v q1) q5 q8 ≍ const (v q1) q5 ma') (@HEq.refl (Flag (v q1)) (const (v q1) q5 q8)) q9 (@eq_of_heq _ q8 q9 q10) :);
                   (@Eq.ndrec _ _ (fun a' => ∀ (ma : Scale.Mod G q5) (ma' : Scale.Mod G a'), ma ≍ ma' → const (v q1) q5 ma ≍ const (v q1) a' ma') q12 _ q7 :) :);
                   (@Eq.ndrec (HX.Obj C) (v q1) (fun V' => ∀ (a a' : NSA.Obj.El (fixed ℝ)), a = a' → ∀ (ma : Scale.Mod G a) (ma' : Scale.Mod G a'), ma ≍ ma' → const (v q1) a ma ≍ const V' a' ma') q14 (v q2) (eq_of_heq q3) (a q1) (a q2)
                      (eq_of_heq q4) (ma q1) (ma q2) (RichMeta.Knot.proof (ma q1) (ma q2)) :)
                 have q17 := RichMeta.Knot.plug (OnKernel.all q16) (@Petit.knotted I _ _ _ v this)
                 have q29 := fun (q18 : Probe) => have q27 := (fun (q19 : Probe) (q20 : NSA.Obj.El (Arr q19.obj q18.obj)) (q21 : NSA.Obj.El q19.obj → NSA.Obj.El I) (q22 : Plot q21) => have q23 := (Plot.app (@legal_const G κ C q19) (Plot.app
                   (Petit.legal this q19) q22) :); have q25 := (plot_proof (fun (q24 : NSA.Obj.El q19.obj) => ma (q21 q24)) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q23 (Plot.app (Petit.legal ha q19) q22)) (fun (q24 : NSA.Obj.El q19.obj) =>
                   ma (q21 q24)) q25 :) :); (@plot_fun q18 (fun i => NSA.Obj.El I) (fun i x => Flag (v x)) (internalSpace Dyn) (space C) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawSpace) (fun i i_1 => const (v i_1) (a i_1)
                                               (ma i_1)) q27 :)
                 have q30 := Petit.of_knotted (RichMeta.Knot.plug q17 (Petit.knotted ha)) q29
                 have q31 := @rich_sup _ _ _ _ _ _ _ qi1 hx (@rich_petit _ _ _ _ _ _ qi1 this q30)
                 have q47 := fun (q32 : NSA.Obj.El I) (q33 : NSA.Obj.El I) (q34 : v q32 ≍ v q33) (q35 : b q32 ≍ b q33) => have q45 := (fun (q36 : NSA.Obj.El (fixed ℝ)) (q37 : NSA.Obj.El (fixed ℝ)) (q38 : q36 = q37) => have q43 := (fun
                   (q39 : Scale.Mod G q36) (q40 : Scale.Mod G q36) (q41 : q39 ≍ q40) => @Eq.ndrec _ q39 (fun ma' => const (v q32) q36 q39 ≍ const (v q32) q36 ma') (@HEq.refl (Flag (v q32)) (const (v q32) q36 q39)) q40
                   (@eq_of_heq _ q39 q40 q41) :); (@Eq.ndrec _ _ (fun a' => ∀ (ma : Scale.Mod G q36) (ma' : Scale.Mod G a'), ma ≍ ma' → const (v q32) q36 ma ≍ const (v q32) a' ma') q43 _ q38 :) :);
                   (@Eq.ndrec (HX.Obj C) (v q32) (fun V' => ∀ (a a' : NSA.Obj.El (fixed ℝ)), a = a' → ∀ (ma : Scale.Mod G a) (ma' : Scale.Mod G a'), ma ≍ ma' → const (v q32) a ma ≍ const V' a' ma') q45 (v q33) (eq_of_heq q34) (b q32)
                      (b q33) (eq_of_heq q35) (mb q32) (mb q33) (RichMeta.Knot.proof (mb q32) (mb q33)) :)
                 have q48 := RichMeta.Knot.plug (OnKernel.all q47) (@Petit.knotted I _ _ _ v this)
                 have q60 := fun (q49 : Probe) => have q58 := (fun (q50 : Probe) (q51 : NSA.Obj.El (Arr q50.obj q49.obj)) (q52 : NSA.Obj.El q50.obj → NSA.Obj.El I) (q53 : Plot q52) => have q54 := (Plot.app (@legal_const G κ C q50) (Plot.app
                   (Petit.legal this q50) q53) :); have q56 := (plot_proof (fun (q55 : NSA.Obj.El q50.obj) => mb (q52 q55)) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q54 (Plot.app (Petit.legal hb q50) q53)) (fun (q55 : NSA.Obj.El q50.obj) =>
                   mb (q52 q55)) q56 :) :); (@plot_fun q49 (fun i => NSA.Obj.El I) (fun i x => Flag (v x)) (internalSpace Dyn) (space C) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawSpace) (fun i i_1 => const (v i_1) (b i_1)
                                               (mb i_1)) q58 :)
                 have q61 := Petit.of_knotted (RichMeta.Knot.plug q48 (Petit.knotted hb)) q60
                 exact @rich_inf _ _ _ _ _ _ _ qi1 q31 (@rich_petit _ _ _ _ _ _ qi1 this q61))

theorem rich_clip (hx : Richly x) (ha : Petit a) :
    Richly (fun i => (x i).clip (a i) (ma i)) := by unfold clip; (set_option backward.isDefEq.respectTransparency false in
                                                                  rename_i qi1
                                                                  have q6 := fun (q2 : NSA.Obj.El I) (q3 : NSA.Obj.El I) (q4 : a q2 ≍ a q3) => @Eq.ndrec _ (a q2) (fun a' => -a q2 ≍ -a') (@HEq.refl (NSA.Obj.El (fixed ℝ)) (-a q2)) (a q3)
                                                                    (eq_of_heq q4)
                                                                  have q7 := RichMeta.Knot.plug (OnKernel.all q6) (Petit.knotted ha)
                                                                  have q19 := fun (q8 : Probe) => have q17 := (fun (q9 : Probe) (q10 : NSA.Obj.El (Arr q9.obj q8.obj)) (q11 : NSA.Obj.El q9.obj → NSA.Obj.El I) (q12 : Plot q11) =>
                                                                    have q14 := (fun (q13 : NSA.Obj.El q9.obj) => @instNegHy._proof_1 ℝ Real.instNeg (a (q11 q13)) :); have q15 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed
                                                                    (Option Unit))) Transfer.Prog.empty q9 :); have q16 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q15 (Plot.app (Petit.legal ha q9) q12) :);
                                                                    (@Transfer.Prog.plot_read _ _ _ _ _ _ q14 q16 :) :); (@plot_fun q8 (fun i => NSA.Obj.El I) (fun i x => NSA.Obj.El (fixed ℝ)) (internalSpace Dyn) (internalSpace Dyn)
                                                                                                                            (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawElInternalSpaceDyn (fixed ℝ)) (fun i i_1 => -a i_1) q17 :)
                                                                  exact @rich_clamp _ _ _ qi1 _ _ _ _ _ (fun (q1 : NSA.Obj.El I) => Scale.Mod.neg (ma q1)) ma hx (Petit.of_knotted q7 q19) ha)

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
