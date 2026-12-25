-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Rich.Flag
public import OAI.NumberTheory.RankCircuits.Flags.Zip

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {I : NSA.Obj.{3}}
variable {v : I → C.Obj} {x y : ∀ i, (v i).Flag}

variable {κ' : HX.Sig G} {D : HX G κ'} {w : I → D.Obj}
    {κ'' : HX.Sig G} {E : HX G κ''} {u : I → E.Obj}

theorem rich_zip {z : ∀ i, (w i).Flag}
    {f : ∀ i, (v i).Sub → (w i).Sub → (u i).Sub}
    {h : ∀ i, ZipOK (f i)} {l : ∀ i, Legal (f i)}
    (hu : Petit u) (hx : Richly x) (hz : Richly z)
    (hf : ∀ (J : NSA.Obj.{3}) (r : J → I), IsInternal r →
      ∀ a b, Richly a → Richly b → Richly (fun j => f (r j) (a j) (b j))) :
    Richly (fun i => zip (x i) (z i) (f i) (h i) (l i)) := by
  obtain ⟨s,_,a⟩ := petit_grain hx
  obtain ⟨t,_,b⟩ := petit_grain hz
  refine rich_of (hv := by (set_option backward.isDefEq.respectTransparency false in
                 exact hu)) (hs := by (set_option backward.isDefEq.respectTransparency false in
                 rename_i qi1 qi2
                 have q11 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) (q3 : s q1 ≍ s q2) (q4 : t q1 ≍ t q2) => have q9 := (fun (q5 : Grain G) (q6 : Grain G) (q7 : q5 = q6) => @Eq.ndrec _ q5 (fun a' => s q1 ∪ q5 ≍ s q1 ∪ a') (@HEq.refl
                   (Grain G) (s q1 ∪ q5)) q6 q7 :); (@Eq.ndrec (Grain G) (s q1) (fun a' => ∀ (a a'_1 : Grain G), a = a'_1 → s q1 ∪ a ≍ a' ∪ a'_1) q9 (s q2) (eq_of_heq q3) (t q1) (t q2) (eq_of_heq q4) :)
                 have q12 := RichMeta.Knot.plug (OnKernel.all q11) (Petit.knotted qi1)
                 have q22 := fun (q13 : Probe) => have q20 := (fun (q14 : Probe) (q15 : NSA.Obj.El (Arr q14.obj q13.obj)) (q16 : NSA.Obj.El q14.obj → NSA.Obj.El I) (q17 : Plot q16) => have q18 := (Plot.app (@Grain.legal_union G q14)
                   (Plot.app (Petit.legal qi1 q14) q17) :); (Plot.app q18 (Plot.app (Petit.legal qi2 q14) q17) :) :);
                   (@plot_fun q13 (fun i => NSA.Obj.El I) (fun i x => Grain G) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x => Grain.instLawInternalSpaceDyn) (fun i i_1 => s i_1 ∪ t i_1) q20 :)
                 exact Petit.of_knotted (RichMeta.Knot.plug q12 (Petit.knotted qi2)) q22)) (fun i => s i ∪ t i) (fun i => .zip
    ((a i).mono Grain.subset_union_left) ((b i).mono Grain.subset_union_right)) ?_
  simp only [cut_zip]
  (set_option backward.isDefEq.respectTransparency false in
   have q9 := fun (q1 : Probe) => have q7 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El I) (q5 : Plot q4) => @legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (fixed ℝ) q2 :);
     (@plot_fun q1 (fun i => NSA.Obj.El I) (fun i x => Obj) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawElInternalSpaceDyn (GermKit.U.standard Type)) (fun i i_1 => fixed ℝ) q7 :)
   have q10 := Petit.of_knotted (@Knotted.const I Obj (fixed ℝ)) q9
   have q17 := fun (q11 : Obj) (q12 : NSA.Obj.El q11 → NSA.Obj.El I) (q13 : IsInternal q12) (q14 : NSA.Obj.El q11 → NSA.Obj.El (fixed ℝ)) (q15 : Petit q14) => hf _ _ q13 _ _ (rich_cut_apply (Richly.pull hx _ q13) q15) (rich_cut_apply
     (Richly.pull hz _ q13) q15)
   exact @Richly.tuple _ _ (fun i k => Obj.Sub (u i)) E.zoneSpace (fun i k => Sub.instLawZoneSpace) (rzoneSpace E) (fun i k => instRLawSubRzoneSpace) (fun i k => f i ((x i).cut k) ((z i).cut k)) q10 q17)

theorem rich_map {f : ∀ i, CutMap (v i) (w i)}
    (hw : Petit w) (hf : SendsRich (fun i => (f i).toFun)) (hx : Richly x) :
    Richly (fun i => (f i).map (x i)) := by unfold CutMap.map; (set_option backward.isDefEq.respectTransparency false in
                                                                have q3 := fun (q1 : NSA.Obj.El I) => @CutMap.map._proof_2 G κ C κ' D (v q1) (w q1) (f q1)
                                                                have q6 := fun (q4 : NSA.Obj.El I) => @CutMap.map._proof_1 G κ C κ' D (v q4) (w q4) (f q4)
                                                                have q14 := fun (q7 : Obj) (q8 : NSA.Obj.El q7 → NSA.Obj.El I) (q9 : IsInternal q8) (q10 : (i : NSA.Obj.El q7) → Obj.Sub (v (q8 i))) (q11 : (i : NSA.Obj.El q7) → Obj.Sub (v
                                                                  (q8 i))) (q12 : Richly q10) (q13 : Richly q11) => hf _ _ q9 _ q12
                                                                exact @rich_zip _ _ _ _ _ _ _ _ _ _ _ _ _ _ q3 q6 hw hx hx q14)

theorem rich_boxMap [D.Wealth] {a b} {f : ∀ i, (v i).Sub → (w i).Sub}
    {m : ∀ i, Monotone (f i)} {l : ∀ i, Legal (f i)}
    {ma : ∀ i, G.Mod (a i)} {mb : ∀ i, G.Mod (b i)}
    (hw : Petit w) (hx : Richly x) (ha : Petit a) (hb : Petit b) (hf : SendsRich f) :
    Richly (fun i => (x i).boxMap (f i) (a i) (b i) (m i) (l i) (ma i) (mb i)) := by
  obtain ⟨s,_,h⟩ := petit_grain hx
  refine rich_of (hv := by (set_option backward.isDefEq.respectTransparency false in
                 exact hw)) (hs := by (set_option backward.isDefEq.respectTransparency false in
                 rename_i qi1
                 have q17 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) (q3 : s q1 ≍ s q2) => have q5 := (ma q1 :); have q6 := (mb q1 :); let q7 := (Grain.single (a q1) q5 ∪ Grain.single (b q1) q6 :); have q8 := (ma q2 :);
                   have q9 := (mb q2 :); let q10 := (Grain.single (a q2) q8 ∪ Grain.single (b q2) q9 :); fun (q4 : q7 ≍ q10) => have q15 := (fun (q11 : Grain G) (q12 : Grain G) (q13 : q11 = q12) => @Eq.ndrec _ q11 (fun a' =>
                   s q1 ∪ q11 ≍ s q1 ∪ a') (@HEq.refl (Grain G) (s q1 ∪ q11)) q12 q13 :); (@Eq.ndrec (Grain G) (s q1) (fun a' => ∀ (a a'_1 : Grain G), a = a'_1 → s q1 ∪ a ≍ a' ∪ a'_1) q15 (s q2) (eq_of_heq q3) q7 q10 (eq_of_heq q4) :)
                 have q18 := @OnKernel.all.{3} I (fun i j => s i ≍ s j → Grain.single (a i) (ma i) ∪ Grain.single (b i) (mb i) ≍ Grain.single (a j) (ma j) ∪ Grain.single (b j) (mb j) → s i ∪ (Grain.single (a i) (ma i) ∪ Grain.single (b i)
                   (mb i)) ≍ s j ∪ (Grain.single (a j) (ma j) ∪ Grain.single (b j) (mb j))) q17
                 have q34 := fun (q19 : NSA.Obj.El I) (q20 : NSA.Obj.El I) => have q22 := (ma q19 :); have q23 := (ma q20 :); fun (q21 : Grain.single (a q19) q22 ≍ Grain.single (a q20) q23) => have q25 := (mb q19 :); have q26 := (mb q20 :);
                   fun (q24 : Grain.single (b q19) q25 ≍ Grain.single (b q20) q26) => have q32 := (fun (q27 : Grain G) (q28 : Grain G) (q29 : q27 = q28) => have q30 := (@HEq.refl (Grain G) (Grain.single (a q19) q22 ∪ q27) :);
                   (@Eq.ndrec _ q27 (fun a' => Grain.single (a q19) q22 ∪ q27 ≍ Grain.single (a q19) q22 ∪ a') q30 q28 q29 :) :);
                   (@Eq.ndrec (Grain G) (Grain.single (a q19) q22) (fun a' => ∀ (a_1 a'_1 : Grain G), a_1 = a'_1 → Grain.single (a q19) q22 ∪ a_1 ≍ a' ∪ a'_1) q32 (Grain.single (a q20) q23) (eq_of_heq q21) (Grain.single (b q19) q25)
                      (Grain.single (b q20) q26) (eq_of_heq q24) :)
                 have q35 := @OnKernel.all I (fun i j => Grain.single (a i) (ma i) ≍ Grain.single (a j) (ma j) → Grain.single (b i) (mb i) ≍ Grain.single (b j) (mb j) → Grain.single (a i) (ma i) ∪ Grain.single (b i) (mb i) ≍ Grain.single
                   (a j) (ma j) ∪ Grain.single (b j) (mb j)) q34
                 have q45 := fun (q36 : NSA.Obj.El I) (q37 : NSA.Obj.El I) (q38 : a q36 ≍ a q37) => have q43 := (fun (q39 : Scale.Mod G (a q36)) (q40 : Scale.Mod G (a q36)) (q41 : q39 ≍ q40) => @Eq.ndrec _ q39 (fun m' => Grain.single
                   (a q36) q39 ≍ Grain.single (a q36) m') (@HEq.refl (Grain G) (Grain.single (a q36) q39)) q40 (@eq_of_heq _ q39 q40 q41) :);
                   (@Eq.ndrec (NSA.Obj.El (fixed ℝ)) (a q36) (fun x' => ∀ (m : Scale.Mod G (a q36)) (m' : Scale.Mod G x'), m ≍ m' → Grain.single (a q36) m ≍ Grain.single x' m') q43 (a q37) (eq_of_heq q38) (ma q36) (ma q37)
                      (RichMeta.Knot.proof (ma q36) (ma q37)) :)
                 have q46 := RichMeta.Knot.plug (OnKernel.all q45) (Petit.knotted ha)
                 have q56 := fun (q47 : NSA.Obj.El I) (q48 : NSA.Obj.El I) (q49 : b q47 ≍ b q48) => have q54 := (fun (q50 : Scale.Mod G (b q47)) (q51 : Scale.Mod G (b q47)) (q52 : q50 ≍ q51) => @Eq.ndrec _ q50 (fun m' => Grain.single
                   (b q47) q50 ≍ Grain.single (b q47) m') (@HEq.refl (Grain G) (Grain.single (b q47) q50)) q51 (@eq_of_heq _ q50 q51 q52) :);
                   (@Eq.ndrec (NSA.Obj.El (fixed ℝ)) (b q47) (fun x' => ∀ (m : Scale.Mod G (b q47)) (m' : Scale.Mod G x'), m ≍ m' → Grain.single (b q47) m ≍ Grain.single x' m') q54 (b q48) (eq_of_heq q49) (mb q47) (mb q48)
                      (RichMeta.Knot.proof (mb q47) (mb q48)) :)
                 have q57 := RichMeta.Knot.plug (OnKernel.all q56) (Petit.knotted hb)
                 have q58 := RichMeta.Knot.plug (RichMeta.Knot.plug q35 q46) q57
                 have q59 := RichMeta.Knot.plug (RichMeta.Knot.plug q18 (Petit.knotted qi1)) q58
                 have q77 := fun (q60 : Probe) => have q75 := (fun (q61 : Probe) (q62 : NSA.Obj.El (Arr q61.obj q60.obj)) (q63 : NSA.Obj.El q61.obj → NSA.Obj.El I) (q64 : Plot q63) => have q65 := (Plot.app (@Grain.legal_union G q61)
                   (Plot.app (Petit.legal qi1 q61) q64) :); have q66 := (Plot.app (@Grain.legal_single G q61) (Plot.app (Petit.legal ha q61) q64) :); have q68 := (plot_proof (fun (q67 : NSA.Obj.El q61.obj) => ma (q63 q67)) :);
                   have q69 := (@Plot.app _ _ _ _ _ _ _ _ q66 (fun (q67 : NSA.Obj.El q61.obj) => ma (q63 q67)) q68 :); have q70 := (Plot.app (@Grain.legal_single G q61) (Plot.app (Petit.legal hb q61) q64) :); have q72 := (plot_proof (fun
                   (q71 : NSA.Obj.El q61.obj) => mb (q63 q71)) :); have q73 := (@Plot.app _ _ _ _ _ _ _ _ q70 (fun (q71 : NSA.Obj.El q61.obj) => mb (q63 q71)) q72 :); have q74 := (Plot.app (Plot.app (@Grain.legal_union G q61) q69) q73 :);
                   (Plot.app q65 q74 :) :); (@plot_fun q60 (fun i => NSA.Obj.El I) (fun i x => Grain G) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x => Grain.instLawInternalSpaceDyn) (fun i i_1 =>
                                               s i_1 ∪ (Grain.single (a i_1) (ma i_1) ∪ Grain.single (b i_1) (mb i_1))) q75 :)
                 exact Petit.of_knotted q59 q77)) (fun i => s i ∪ (.single _ (ma i) ∪ .single _ (mb i))) (fun i =>
    ((h i).mono Grain.subset_union_left).boxMap (by simp) (by simp)) ?_
  simp only [cut_boxMap]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _
   have q9 := fun (q1 : Probe) => have q7 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El I) (q5 : Plot q4) => @legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (fixed ℝ) q2 :);
     (@plot_fun q1 (fun i => NSA.Obj.El I) (fun i x => Obj) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawElInternalSpaceDyn (GermKit.U.standard Type)) (fun i i_1 => fixed ℝ) q7 :)
   have q10 := Petit.of_knotted (@Knotted.const I Obj (fixed ℝ)) q9
   have q93 := fun (q11 : Obj) (q12 : NSA.Obj.El q11 → NSA.Obj.El I) (q13 : IsInternal q12) (q14 : NSA.Obj.El q11 → NSA.Obj.El (fixed ℝ)) (q15 : Petit q14) => have q16 := (@isInternal_const q11 (fixed (Option Unit)) Transfer.Prog.empty :);
     have q17 := (Petit.boxed (Petit.pull hb _ q13) (@Knotted.const q11 Obj (fixed ℝ)) :); have q18 := (Petit.boxed q15 (@Knotted.const q11 Obj (fixed ℝ)) :); have q19 := (RichMeta.internal_push _ (fun ρ => ℝ) (RichMeta.internal_push _
     (fun ρ => ℝ) q16 q17) q18 :); have q20 := (RichMeta.predicate_readProp _ (fun ρ => ρ.1.2 < ρ.2) q19 :); have q32 := (fun (q21 : NSA.Obj.El q11) (q22 : NSA.Obj.El q11) (q23 : Obj.Sub (w (q12 q21)) ≍ Obj.Sub (w (q12 q22))) (q24 : HEq
     (α := Bot (Obj.Sub (w (q12 q21)))) Sub.instBot (β := Bot (Obj.Sub (w (q12 q22)))) Sub.instBot) => have q30 := (fun (q25 : Bot (Obj.Sub (w (q12 q21)))) (q26 : Bot (Obj.Sub (w (q12 q21)))) (q27 : q25 ≍ q26) => have q28 := (@HEq.refl
     (Obj.Sub (w (q12 q21))) (@Bot.bot (Obj.Sub (w (q12 q21))) q25) :); (@Eq.ndrec (Bot (Obj.Sub (w (q12 q21)))) q25 (fun (self' : Bot (Obj.Sub (w (q12 q21)))) => @HEq (Obj.Sub (w (q12 q21))) (@Bot.bot (Obj.Sub (w (q12 q21))) q25) (Obj.Sub
     (w (q12 q21))) ⊥) q28 q26 (eq_of_heq q27) :) :); (@Eq.ndrec (Type 1) (Obj.Sub (w (q12 q21))) (fun (α' : Type 1) => ∀ (self : Bot (Obj.Sub (w (q12 q21)))) (self' : Bot α'), self ≍ self' → HEq (α := Obj.Sub (w
     (q12 q21))) ⊥ (β := α') ⊥) q30 (Obj.Sub (w (q12 q22))) (eq_of_heq q23) Sub.instBot Sub.instBot q24 :) :); have q37 := (fun (q33 : NSA.Obj.El q11) (q34 : NSA.Obj.El q11) (q35 : w (q12 q33) ≍ w (q12 q34)) => @Eq.ndrec (HX.Obj D) (w
     (q12 q33)) (fun X' => Obj.Sub (w (q12 q33)) ≍ Obj.Sub X') (@HEq.refl (Type 1) (Obj.Sub (w (q12 q33)))) (w (q12 q34)) (eq_of_heq q35) :); have q38 := (RichMeta.Knot.plug (OnKernel.all q37) (@Petit.knotted q11 _ _ _ _
     (@Petit.pull I _ _ _ w hw q11 q12 q13)) :); have q44 := (fun (q39 : NSA.Obj.El q11) (q40 : NSA.Obj.El q11) (q41 : w (q12 q39) ≍ w (q12 q40)) => have q42 := (@HEq.refl (Bot (Obj.Sub (w (q12 q39)))) Sub.instBot :); (@Eq.ndrec (HX.Obj D)
     (w (q12 q39)) (fun (X' : HX.Obj D) => HEq (α := Bot (Obj.Sub (w (q12 q39)))) Sub.instBot (β := Bot (Obj.Sub X')) Sub.instBot) q42 (w (q12 q40)) (eq_of_heq q41) :) :); have q45 := (RichMeta.Knot.plug (OnKernel.all q44)
     (@Petit.knotted q11 _ _ _ _ (@Petit.pull I _ _ _ w hw q11 q12 q13)) :); have q46 := (RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q32) q38) q45 :); have q55 := (fun (q47 : Probe) => have q53 := (fun (q48 : Probe)
     (q49 : NSA.Obj.El (Arr q48.obj q47.obj)) (q50 : NSA.Obj.El q48.obj → NSA.Obj.El q11) (q51 : Plot q50) => have q52 := (Plot.app (Petit.legal hw q48) (Plot.app (IsInternal.legal q13 q48) q51) :); (Plot.app
     (@Sub.legal_bot G κ' D q48) q52 :) :); (@plot_fun q47 (fun i => NSA.Obj.El q11) (fun i x => Obj.Sub (w (q12 x))) (internalSpace Dyn) D.zoneSpace (fun i => instLawElInternalSpaceDyn q11) (fun i x => Sub.instLawZoneSpace) (fun i i_1 =>
     ⊥) q53 :) :); have q56 := (@Sub.rich_petit _ _ _ qi1 _ _ _ (@Petit.pull I _ _ _ w hw q11 q12 q13) (Petit.of_knotted q46 q55) :); have q57 := (Petit.boxed (Petit.pull ha _ q13) (@Knotted.const q11 Obj (fixed ℝ)) :);
     have q58 := (RichMeta.internal_push _ (fun ρ => ℝ) (RichMeta.internal_push _ (fun ρ => ℝ) q16 q18) q57 :); have q59 := (RichMeta.predicate_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) q58 :); have q71 := (fun (q60 : NSA.Obj.El q11)
     (q61 : NSA.Obj.El q11) (q62 : Obj.Sub (w (q12 q60)) ≍ Obj.Sub (w (q12 q61))) (q63 : HEq (α := Top (Obj.Sub (w (q12 q60)))) Sub.instTop (β := Top (Obj.Sub (w (q12 q61)))) Sub.instTop) => have q69 := (fun (q64 : Top (Obj.Sub (w
     (q12 q60)))) (q65 : Top (Obj.Sub (w (q12 q60)))) (q66 : q64 ≍ q65) => have q67 := (@HEq.refl (Obj.Sub (w (q12 q60))) (@Top.top (Obj.Sub (w (q12 q60))) q64) :); (@Eq.ndrec (Top (Obj.Sub (w (q12 q60)))) q64 (fun (self' : Top (Obj.Sub (w
     (q12 q60)))) => @HEq (Obj.Sub (w (q12 q60))) (@Top.top (Obj.Sub (w (q12 q60))) q64) (Obj.Sub (w (q12 q60))) ⊤) q67 q65 (eq_of_heq q66) :) :); (@Eq.ndrec (Type 1) (Obj.Sub (w (q12 q60))) (fun (α' : Type 1) => ∀ (self : Top (Obj.Sub (w
     (q12 q60)))) (self' : Top α'), self ≍ self' → HEq (α := Obj.Sub (w (q12 q60))) ⊤ (β := α') ⊤) q69 (Obj.Sub (w (q12 q61))) (eq_of_heq q62) Sub.instTop Sub.instTop q63 :) :); have q77 := (fun (q72 : NSA.Obj.El q11) (q73 : NSA.Obj.El q11)
     (q74 : w (q12 q72) ≍ w (q12 q73)) => have q75 := (@HEq.refl (Top (Obj.Sub (w (q12 q72)))) Sub.instTop :); (@Eq.ndrec (HX.Obj D) (w (q12 q72)) (fun (X' : HX.Obj D) => HEq (α := Top (Obj.Sub (w (q12 q72)))) Sub.instTop (β := Top
     (Obj.Sub X')) Sub.instTop) q75 (w (q12 q73)) (eq_of_heq q74) :) :); have q78 := (RichMeta.Knot.plug (OnKernel.all q77) (@Petit.knotted q11 _ _ _ _ (@Petit.pull I _ _ _ w hw q11 q12 q13)) :); have q79 := (RichMeta.Knot.plug
     (RichMeta.Knot.plug (OnKernel.all q71) q38) q78 :); have q88 := (fun (q80 : Probe) => have q86 := (fun (q81 : Probe) (q82 : NSA.Obj.El (Arr q81.obj q80.obj)) (q83 : NSA.Obj.El q81.obj → NSA.Obj.El q11) (q84 : Plot q83) =>
     have q85 := (Plot.app (Petit.legal hw q81) (Plot.app (IsInternal.legal q13 q81) q84) :); (Plot.app (@Sub.legal_top G κ' D q81) q85 :) :); (@plot_fun q80 (fun i => NSA.Obj.El q11) (fun i x => Obj.Sub (w (q12 x)))
     (internalSpace Dyn) D.zoneSpace (fun i => instLawElInternalSpaceDyn q11) (fun i x => Sub.instLawZoneSpace) (fun i i_1 => ⊤) q86 :) :); have q89 := (@Sub.rich_petit _ _ _ qi1 _ _ _ (@Petit.pull I _ _ _ w hw q11 q12 q13)
     (Petit.of_knotted q79 q88) :); have q90 := (hf _ _ q13 _ (rich_cut_apply (Richly.pull hx _ q13) q15) :); have q91 := (@Richly.ifRule _ _ _ _ _ _ _ (fun i => LinearOrder.toDecidableLE (q14 i) (a (q12 i))) _ _ q59 q89 q90 :);
     (@Richly.ifRule _ _ _ _ _ _ _ (fun i => LinearOrder.toDecidableLT (b (q12 i)) (q14 i)) _ _ q20 q56 q91 :)
   exact @Richly.tuple _ _ (fun i k => Obj.Sub (w i)) D.zoneSpace (fun i k => Sub.instLawZoneSpace) (rzoneSpace D) (fun i k => instRLawSubRzoneSpace) (fun i k => if b i < k then ⊥ else if k ≤ a i then ⊤ else f i ((x i).cut k)) q10 q93)

variable [C.Wealth]

theorem rich_inf (hx : Richly x) (hy : Richly y) :
    Richly (fun i => x i ⊓ y i) := by
  obtain ⟨s,_,a,b⟩ := petit_common hx hy
  have := petit_ambient hx
  refine rich_of (hv := by (set_option backward.isDefEq.respectTransparency false in
                 exact this)) (hs := by (set_option backward.isDefEq.respectTransparency false in
                 rename_i qi1
                 exact qi1)) s (fun i => (a i).inf (b i)) ?_
  simp only [cut_inf]; (set_option backward.isDefEq.respectTransparency false in
                        rename_i qi1 _
                        have q9 := fun (q1 : Probe) => have q7 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El I) (q5 : Plot q4) => @legal_auto _ _ _ (NSA.instAllLegalEl
                          (GermKit.U.standard Type)) (fixed ℝ) q2 :); (@plot_fun q1 (fun i => NSA.Obj.El I) (fun i x => Obj) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x =>
                                                                         instLawElInternalSpaceDyn (GermKit.U.standard Type)) (fun i i_1 => fixed ℝ) q7 :)
                        have q10 := Petit.of_knotted (@Knotted.const I Obj (fixed ℝ)) q9
                        have q17 := fun (q11 : Obj) (q12 : NSA.Obj.El q11 → NSA.Obj.El I) (q13 : IsInternal q12) (q14 : NSA.Obj.El q11 → NSA.Obj.El (fixed ℝ)) (q15 : Petit q14) => @Sub.rich_inf _ _ _ qi1 _ _ _ _ (rich_cut_apply
                          (Richly.pull hx _ q13) q15) (rich_cut_apply (Richly.pull hy _ q13) q15)
                        exact @Richly.tuple _ _ (fun i k => Obj.Sub (v i)) C.zoneSpace (fun i k => Sub.instLawZoneSpace) (rzoneSpace C) (fun i k => instRLawSubRzoneSpace) (fun i k => (x i).cut k ⊓ (y i).cut k) q10 q17)

theorem rich_sup (hx : Richly x) (hy : Richly y) :
    Richly (fun i => x i ⊔ y i) := by
  obtain ⟨s,_,a,b⟩ := petit_common hx hy
  have := petit_ambient hx
  refine rich_of (hv := by (set_option backward.isDefEq.respectTransparency false in
                 exact this)) (hs := by (set_option backward.isDefEq.respectTransparency false in
                 rename_i qi1
                 exact qi1)) s (fun i => (a i).sup (b i)) ?_
  simp only [cut_sup]; (set_option backward.isDefEq.respectTransparency false in
                        rename_i qi1 _
                        have q9 := fun (q1 : Probe) => have q7 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El I) (q5 : Plot q4) => @legal_auto _ _ _ (NSA.instAllLegalEl
                          (GermKit.U.standard Type)) (fixed ℝ) q2 :); (@plot_fun q1 (fun i => NSA.Obj.El I) (fun i x => Obj) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x =>
                                                                         instLawElInternalSpaceDyn (GermKit.U.standard Type)) (fun i i_1 => fixed ℝ) q7 :)
                        have q10 := Petit.of_knotted (@Knotted.const I Obj (fixed ℝ)) q9
                        have q17 := fun (q11 : Obj) (q12 : NSA.Obj.El q11 → NSA.Obj.El I) (q13 : IsInternal q12) (q14 : NSA.Obj.El q11 → NSA.Obj.El (fixed ℝ)) (q15 : Petit q14) => @Sub.rich_sup _ _ _ qi1 _ _ _ _ (rich_cut_apply
                          (Richly.pull hx _ q13) q15) (rich_cut_apply (Richly.pull hy _ q13) q15)
                        exact @Richly.tuple _ _ (fun i k => Obj.Sub (v i)) C.zoneSpace (fun i k => Sub.instLawZoneSpace) (rzoneSpace C) (fun i k => instRLawSubRzoneSpace) (fun i k => (x i).cut k ⊔ (y i).cut k) q10 q17)

theorem rich_flag {p : ∀ i, (v i).Sub} (hv : Petit v) (hp : Richly p) :
    Richly (fun i => (p i).flag) := by unfold Sub.flag; (set_option backward.isDefEq.respectTransparency false in
                                                         rename_i qi1
                                                         have q2 := fun (q1 : NSA.Obj.El I) => @Sub.flag._proof_4 G κ C (v q1) (p q1)
                                                         have q4 := fun (q3 : NSA.Obj.El I) => @Sub.flag._proof_1 G κ C (v q3) (p q3)
                                                         have q23 := fun (q7 : NSA.Obj.El I) (q8 : NSA.Obj.El I) (q9 : Flag (v q7) ≍ Flag (v q8)) (q10 : HEq (α := OfNat (Flag (v q7)) (nat_lit 0)) Zero.toOfNat0 (β := OfNat (Flag (v q8))
                                                           (nat_lit 0)) Zero.toOfNat0) => have q21 := (fun (q11 : ℕ) (q12 : ℕ) (q13 : q11 = q12) => have q19 := (fun (q14 : OfNat (Flag (v q7)) q11) (q15 : OfNat (Flag (v q7)) q11)
                                                           (q16 : q14 ≍ q15) => have q17 := (@HEq.refl (Flag (v q7)) (@OfNat.ofNat (Flag (v q7)) q11 q14) :); (@Eq.ndrec (OfNat (Flag (v q7)) q11) q14 (fun (self' : OfNat (Flag (v q7)) q11) =>
                                                           @HEq (Flag (v q7)) (@OfNat.ofNat (Flag (v q7)) q11 q14) (Flag (v q7)) (OfNat.ofNat q11)) q17 q15 (eq_of_heq q16) :) :); (@Eq.ndrec _ _ (fun (x20 : ℕ) => ∀ (self : OfNat (Flag
                                                           (v q7)) q11), ∀ (self' : OfNat (Flag (v q7)) x20), (self ≍ self') → @HEq (Flag (v q7)) (OfNat.ofNat q11) (Flag (v q7)) (OfNat.ofNat x20)) q19 _ q13 :) :);
                                                           (@Eq.ndrec (Type 1) (Flag (v q7)) (fun (α' : Type 1) => ∀ (x18 : ℕ), ∀ (x19 : ℕ), (x18 = x19) → ∀ (self : OfNat (Flag (v q7)) x18), ∀ (self' : OfNat α' x19), (self ≍ self') → @HEq
                                                              (Flag (v q7)) (OfNat.ofNat x18) α' (OfNat.ofNat x19)) q21 (Flag (v q8)) (eq_of_heq q9) 0 0 (eq_of_heq (@HEq.refl ℕ 0)) Zero.toOfNat0 Zero.toOfNat0 q10 :)
                                                         have q28 := fun (q24 : NSA.Obj.El I) (q25 : NSA.Obj.El I) (q26 : v q24 ≍ v q25) => @Eq.ndrec (HX.Obj C) (v q24) (fun V' => Flag (v q24) ≍ Flag V') (@HEq.refl (Type 1) (Flag (v q24)))
                                                           (v q25) (eq_of_heq q26)
                                                         have q29 := RichMeta.Knot.plug (OnKernel.all q28) (@Petit.knotted I _ _ _ v hv)
                                                         have q41 := fun (q30 : NSA.Obj.El I) (q31 : NSA.Obj.El I) (q32 : Flag (v q30) ≍ Flag (v q31)) (q33 : HEq (α := Zero (Flag (v q30))) instZero (β := Zero (Flag (v q31))) instZero) =>
                                                           have q39 := (fun (q34 : Zero (Flag (v q30))) (q35 : Zero (Flag (v q30))) (q36 : q34 ≍ q35) => have q37 := (@HEq.refl (OfNat (Flag (v q30)) 0) (@Zero.toOfNat0 (Flag (v q30)) q34) :);
                                                           (@Eq.ndrec (Zero (Flag (v q30))) q34 (fun (x23 : Zero (Flag (v q30))) => @HEq (OfNat (Flag (v q30)) 0) (@Zero.toOfNat0 (Flag (v q30)) q34) (OfNat (Flag
                                                           (v q30)) 0) Zero.toOfNat0) q37 q35 (eq_of_heq q36) :) :);
                                                           (@Eq.ndrec (Type 1) (Flag (v q30)) (fun (α' : Type 1) => ∀ (inst : Zero (Flag (v q30))) (inst' : Zero α'), inst ≍ inst' → HEq (α := OfNat (Flag (v q30)) (nat_lit 0)) Zero.toOfNat0
                                                              (β := OfNat α' (nat_lit 0)) Zero.toOfNat0) q39 (Flag (v q31)) (eq_of_heq q32) instZero instZero q33 :)
                                                         have q46 := fun (q42 : NSA.Obj.El I) (q43 : NSA.Obj.El I) (q44 : v q42 ≍ v q43) => @Eq.ndrec (HX.Obj C) (v q42) (fun (V' : HX.Obj C) => HEq (α := Zero (Flag (v q42))) instZero
                                                           (β := Zero (Flag V')) instZero) (@HEq.refl (Zero (Flag (v q42))) instZero) (v q43) (eq_of_heq q44)
                                                         have q47 := RichMeta.Knot.plug (OnKernel.all q46) (@Petit.knotted I _ _ _ v hv)
                                                         have q48 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q41) q29) q47
                                                         have q49 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q23) q29) q48
                                                         have q58 := fun (q50 : Probe) => have q56 := (fun (q51 : Probe) (q52 : NSA.Obj.El (Arr q51.obj q50.obj)) (q53 : NSA.Obj.El q51.obj → NSA.Obj.El I) (q54 : Plot q53) => Plot.app
                                                           (@legal_zero G κ C q51) (Plot.app (Petit.legal hv q51) q54) :); (@plot_fun q50 (fun i => NSA.Obj.El I) (fun i x => Flag (v x)) (internalSpace Dyn) (space C) (fun i =>
                                                                                                                              instLawElInternalSpaceDyn I) (fun i x => instLawSpace) (fun i i_1 => 0) q56 :)
                                                         have q59 := @rich_petit _ _ _ _ _ _ qi1 hv (Petit.of_knotted q49 q58)
                                                         have q68 := fun (q60 : Probe) => have q66 := (fun (q61 : Probe) (q62 : NSA.Obj.El (Arr q61.obj q60.obj)) (q63 : NSA.Obj.El q61.obj → NSA.Obj.El I) (q64 : Plot q63) =>
                                                           @legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) 0 q61 :); (@plot_fun q60 (fun i => NSA.Obj.El I) (fun i x => NSA.Obj.El (fixed ℝ)) (internalSpace Dyn) (internalSpace Dyn) (fun i =>
                                                                                                                         instLawElInternalSpaceDyn I) (fun i x => instLawElInternalSpaceDyn (fixed ℝ)) (fun i i_1 => 0) q66 :)
                                                         have q69 := Petit.of_knotted (@Knotted.const I (NSA.Obj.El (fixed ℝ)) 0) q68
                                                         have q78 := fun (q70 : Probe) => have q76 := (fun (q71 : Probe) (q72 : NSA.Obj.El (Arr q71.obj q70.obj)) (q73 : NSA.Obj.El q71.obj → NSA.Obj.El I) (q74 : Plot q73) =>
                                                           @legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) 1 q71 :); (@plot_fun q70 (fun i => NSA.Obj.El I) (fun i x => NSA.Obj.El (fixed ℝ)) (internalSpace Dyn) (internalSpace Dyn) (fun i =>
                                                                                                                         instLawElInternalSpaceDyn I) (fun i x => instLawElInternalSpaceDyn (fixed ℝ)) (fun i i_1 => 1) q76 :)
                                                         have q79 := Petit.of_knotted (@Knotted.const I (NSA.Obj.El (fixed ℝ)) 1) q78
                                                         have q85 := fun (q80 : Obj) (q81 : NSA.Obj.El q80 → NSA.Obj.El I) (q82 : IsInternal q81) (q83 : (j : NSA.Obj.El q80) → Obj.Sub (v (q81 j))) (q84 : Richly q83) => Richly.pull hp _ q82
                                                         exact @rich_boxMap _ _ _ _ _ _ _ _ _ qi1 _ _ _ q2 q4 (fun (q5 : NSA.Obj.El I) => @Sub.flag._proof_2 G) (fun (q6 : NSA.Obj.El I) => @Sub.flag._proof_3 G) hv q59 q69 q79 q85)

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
