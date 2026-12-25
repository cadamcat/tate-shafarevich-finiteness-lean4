-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.Rich.Meet
public import OAI.NumberTheory.RankCircuits.HX.Join

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} [C.Wealth] {I : NSA.Obj.{3}}

namespace Obj.Sub

theorem rich_join {D : I → NSA.Obj.{0}} [∀ i, G.Small (D i)]
    {X : I → C.Obj} {U : ∀ i, D i → (X i).Sub}
    (hx : Petit X) (hu : Richly (fun i k => U i k)) :
    Richly (fun i => join (U i)) := by
  change Richly U at hu
  have hd := hu.petit_index
  have l (i) : Legal (U i) := by (set_option backward.isDefEq.respectTransparency false in
                                  exact fun (q1 : Probe) => Plot.app (Richly.legal hu q1) (@legal_auto _ _ _ (NSA.instAllLegalEl I) i q1))
  simp only [join, if_pos (l _)]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q4 := κ.toKnobs
   have q27 := @pi._proof_2 G κ C
   have q28 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) => let q5 := (Knobs.pi fun (i : NSA.Obj.El (D q1)) => (X q1).wire :); fun (q3 : q5 ≍ Knobs.pi fun (i : NSA.Obj.El (D q2)) => (X q2).wire) => have q7 := (qi2 q1 :);
     have q8 := (qi2 q2 :); fun (q6 : (piNum fun (x : NSA.Obj.El (D q1)) => X q1) ≍ piNum fun (x : NSA.Obj.El (D q2)) => X q2) (q9 : (Zone.pi fun (i : NSA.Obj.El (D q1)) => (X q1).den) ≍ Zone.pi fun (i : NSA.Obj.El (D q2)) => (X q2).den) =>
     have q25 := (fun (q10 : C.Zone q5) (q11 : C.Zone q5) (q12 : q10 ≍ q11) => have q23 := (fun (q13 : C.Zone q5) (q14 : C.Zone q5) (q15 : q13 ≍ q14) => have q21 := (fun (q16 : q13 ≤ q10) (q17 : q13 ≤ q10) (q18 : q16 ≍ q17) =>
     have q19 := (@HEq.refl (HX.Obj C) ({ wire := q5, num := q10, den := q13, le := q16 }) :); (@Eq.ndrec _ q16 (fun (le' : q13 ≤ q10) =>
     { wire := q5, num := q10, den := q13, le := q16 : HX.Obj C } ≍ { wire := q5, num := q10, den := q13, le := le' : HX.Obj C }) q19 q17 (@eq_of_heq _ q16 q17 q18) :) :); (@Eq.ndrec _ _ (fun (den' : C.Zone q5) => ∀ (le : q13 ≤ q10)
     (le' : den' ≤ q10), le ≍ le' → { wire := q5, num := q10, den := q13, le := le : HX.Obj C } ≍ { wire := q5, num := q10, den := den', le := le' : HX.Obj C }) q21 _ (eq_of_heq q15) :) :); (@Eq.ndrec _ _ (fun (num' : C.Zone q5) =>
     ∀ (den den' : C.Zone q5), den ≍ den' → ∀ (le : den ≤ q10) (le' : den' ≤ num'), le ≍ le' → { wire := q5, num := q10, den := den, le := le : HX.Obj C } ≍ { wire := q5, num := num', den := den', le := le' : HX.Obj C }) q23 _
     (eq_of_heq q12) :) :); (@Eq.ndrec q4.Wire q5 (fun (wire' : q4.Wire) => ∀ (num : C.Zone q5) (num' : C.Zone wire'), num ≍ num' → ∀ (den : C.Zone q5) (den' : C.Zone wire'), den ≍ den' → ∀ (le : den ≤ num)
                               (le' : den' ≤ num'), le ≍ le' → { wire := q5, num := num, den := den, le := le : HX.Obj C } ≍ { wire := wire', num := num', den := den', le := le' : HX.Obj C }) q25 (Knobs.pi fun (i : NSA.Obj.El (D q2)) =>
                               (X q2).wire) (eq_of_heq q3) (piNum fun x => X q1) (piNum fun x => X q2) q6 (Zone.pi fun i => (X q1).den) (Zone.pi fun i => (X q2).den) q9 (@pi._proof_2 _ κ C _ q7 (fun x => X q1)) (@pi._proof_2 _ κ C _ q8
                               (fun x => X q2)) (@RichMeta.Knot.proof _ _ (@pi._proof_2 _ κ C _ q7 (fun x => X q1)) (@pi._proof_2 _ κ C _ q8 (fun x => X q2))) :)
   have q29 := @OnKernel.all.{3} I (fun (i j : NSA.Obj.El I) => HEq (α := q4.Wire) (Knobs.pi (I := D i) fun (i_1 : NSA.Obj.El (D i)) => (X i).wire) (β := q4.Wire) (Knobs.pi (I := D j) fun (i : NSA.Obj.El (D j)) => (X j).wire) → HEq
     (α := C.Zone (Knobs.pi (I := D i) fun (i_1 : NSA.Obj.El (D i)) => (X i).wire)) (piNum fun (x : NSA.Obj.El (D i)) => X i) (β := C.Zone (Knobs.pi (I := D j) fun (i : NSA.Obj.El (D j)) => (X j).wire)) (piNum fun (x : NSA.Obj.El (D j)) =>
     X j) → HEq (α := C.Zone (Knobs.pi (I := D i) fun (i_1 : NSA.Obj.El (D i)) => (X i).wire)) (Zone.pi fun (i_1 : NSA.Obj.El (D i)) => (X i).den) (β := C.Zone (Knobs.pi (I := D j) fun (i : NSA.Obj.El (D j)) => (X j).wire)) (Zone.pi fun
     (i : NSA.Obj.El (D j)) => (X j).den) → { wire := Knobs.pi (I := D i) fun (i_1 : NSA.Obj.El (D i)) => (X i).wire, num := piNum fun (x : NSA.Obj.El (D i)) => X i, den := Zone.pi fun (i_1 : NSA.Obj.El (D i)) => (X i).den, le := q27 fun
                                                (x : NSA.Obj.El (D i)) => X i : HX.Obj C } ≍ { wire := Knobs.pi (I := D j) fun (i : NSA.Obj.El (D j)) => (X j).wire, num := piNum fun (x : NSA.Obj.El (D j)) => X j, den := Zone.pi fun
                                                                                                 (i : NSA.Obj.El (D j)) => (X j).den, le := q27 fun (x : NSA.Obj.El (D j)) => X j : HX.Obj C }) q28
   have q40 := fun (q30 : NSA.Obj.El I) (q31 : NSA.Obj.El I) (q32 : D q30 ≍ D q31) (q33 : (fun (i : NSA.Obj.El (D q30)) => (X q30).wire) ≍ fun (i : NSA.Obj.El (D q31)) => (X q31).wire) => have q38 := (fun (q34 : NSA.Obj.El
     (D q30) → q4.Wire) (q35 : NSA.Obj.El (D q30) → q4.Wire) (q36 : q34 ≍ q35) => @Eq.ndrec (NSA.Obj.El (D q30) → q4.Wire) q34 (fun a' => Knobs.pi q34 ≍ Knobs.pi a') (@HEq.refl q4.Wire (Knobs.pi q34)) q35 (eq_of_heq q36) :);
     (@Eq.ndrec Obj (D q30) (fun I' => ∀ (a : NSA.Obj.El (D q30) → q4.Wire) (a' : NSA.Obj.El I' → q4.Wire), a ≍ a' → Knobs.pi a ≍ Knobs.pi a') q38 (D q31) (eq_of_heq q32) (fun i => (X q30).wire) (fun i => (X q31).wire) q33 :)
   have q41 := RichMeta.Knot.plug (OnKernel.all q40) (Petit.knotted hd)
   have q50 := fun (q42 : NSA.Obj.El I) (q43 : NSA.Obj.El I) (q44 : NSA.Obj.El (D q42) ≍ NSA.Obj.El (D q43)) (q45 : ∀ (x : NSA.Obj.El (D q42)) (y : NSA.Obj.El (D q43)), x ≍ y → (X q42).wire ≍ (X q43).wire) => have q49 := (fun
     (q46 : NSA.Obj.El (D q42)) (q47 : NSA.Obj.El (D q43)) (q48 : q46 ≍ q47) => q45 _ _ q48 :); (RichMeta.Knot.lambdaEq _ _ _ _ _ _ q44 q49 :)
   have q55 := fun (q51 : NSA.Obj.El I) (q52 : NSA.Obj.El I) (q53 : D q51 ≍ D q52) => @Eq.ndrec Obj (D q51) (fun I' => NSA.Obj.El (D q51) ≍ NSA.Obj.El I') (@HEq.refl Type (NSA.Obj.El (D q51))) (D q52) (eq_of_heq q53)
   have q56 := RichMeta.Knot.plug (OnKernel.all q55) (Petit.knotted hd)
   have q64 := fun (q57 : NSA.Obj.El I) (q58 : NSA.Obj.El I) (q59 : X q57 ≍ X q58) (q60 : NSA.Obj.El (D q57)) (q61 : NSA.Obj.El (D q58)) (q62 : q60 ≍ q61) => @Eq.ndrec (HX.Obj C) (X q57) (fun self' => (X q57).wire ≍ self'.wire)
     (@HEq.refl q4.Wire ((X q57).wire)) (X q58) (eq_of_heq q59)
   have q65 := RichMeta.Knot.plug (OnKernel.all q64) (@Petit.knotted I _ _ _ X hx)
   have q66 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q50) q56) q65
   have q67 := RichMeta.Knot.plug q29 (RichMeta.Knot.plug q41 q66)
   have q84 := fun (q68 : NSA.Obj.El I) (q69 : NSA.Obj.El I) (q70 : D q68 ≍ D q69) (q71 : (fun (x : NSA.Obj.El (D q68)) => X q68) ≍ fun (x : NSA.Obj.El (D q69)) => X q69) => have q82 := (fun (q72 : Scale.Small G (D q68))
     (q73 : Scale.Small G (D q68)) (q74 : q72 ≍ q73) => have q80 := (fun (q75 : NSA.Obj.El (D q68) → HX.Obj C) (q76 : NSA.Obj.El (D q68) → HX.Obj C) (q77 : q75 ≍ q76) => have q78 := (@HEq.refl (C.Zone (Knobs.pi fun i => (q75 i).wire))
     (piNum q75) :); (@Eq.ndrec (NSA.Obj.El (D q68) → HX.Obj C) q75 (fun X' => piNum q75 ≍ piNum X') q78 q76 (eq_of_heq q77) :) :); (@Eq.ndrec _ q72 (fun inst' => ∀ (X X' : NSA.Obj.El
     (D q68) → HX.Obj C), X ≍ X' → piNum X ≍ piNum X') q80 q73 (@eq_of_heq _ q72 q73 q74) :) :);
     (@Eq.ndrec Obj (D q68) (fun I' => ∀ (inst : Scale.Small G (D q68)) (inst' : Scale.Small G I'), inst ≍ inst' → ∀ (X : NSA.Obj.El (D q68) → HX.Obj C) (X' : NSA.Obj.El I' → HX.Obj C), X ≍ X' → piNum X ≍ piNum X') q82 (D q69)
        (eq_of_heq q70) (qi2 q68) (qi2 q69) (RichMeta.Knot.proof (qi2 q68) (qi2 q69)) (fun x => X q68) (fun x => X q69) q71 :)
   have q85 := RichMeta.Knot.plug (OnKernel.all q84) (Petit.knotted hd)
   have q94 := fun (q86 : NSA.Obj.El I) (q87 : NSA.Obj.El I) (q88 : NSA.Obj.El (D q86) ≍ NSA.Obj.El (D q87)) (q89 : X q86 ≍ X q87) => have q93 := (fun (q90 : NSA.Obj.El (D q86)) (q91 : NSA.Obj.El (D q87)) (q92 : q90 ≍ q91) => q89 :);
     (RichMeta.Knot.lambdaEq _ _ _ _ _ _ q88 q93 :)
   have q95 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q94) q56) (@Petit.knotted I _ _ _ X hx)
   have q96 := RichMeta.Knot.plug q67 (RichMeta.Knot.plug q85 q95)
   have q119 := fun (q97 : NSA.Obj.El I) (q98 : NSA.Obj.El I) (q99 : D q97 ≍ D q98) (q100 : (fun (i : NSA.Obj.El (D q97)) => (X q97).wire) ≍ fun (i : NSA.Obj.El (D q98)) => (X q98).wire) (q101 : (fun (i : NSA.Obj.El (D q97)) =>
     (X q97).den) ≍ fun (i : NSA.Obj.El (D q98)) => (X q98).den) => have q117 := (fun (q102 : Scale.Small G (D q97)) (q103 : Scale.Small G (D q97)) (q104 : q102 ≍ q103) => have q115 := (fun (q105 : NSA.Obj.El (D q97) → q4.Wire)
     (q106 : NSA.Obj.El (D q97) → q4.Wire) (q107 : q105 ≍ q106) => have q113 := (fun (q108 : (i : NSA.Obj.El (D q97)) → C.Zone (q105 i)) (q109 : (i : NSA.Obj.El (D q97)) → C.Zone (q105 i)) (q110 : q108 ≍ q109) => have q111 := (@HEq.refl
     (C.Zone (Knobs.pi q105)) (Zone.pi q108) :); (@Eq.ndrec ((i : NSA.Obj.El (D q97)) → C.Zone (q105 i)) q108 (fun U' => Zone.pi q108 ≍ Zone.pi U') q111 q109 (eq_of_heq q110) :) :); (@Eq.ndrec (NSA.Obj.El (D q97) → q4.Wire) q105 (fun W' =>
     ∀ (U : (i : NSA.Obj.El (D q97)) → C.Zone (q105 i)) (U' : (i : NSA.Obj.El (D q97)) → C.Zone (W' i)), U ≍ U' → Zone.pi U ≍ Zone.pi U') q113 q106 (eq_of_heq q107) :) :); (@Eq.ndrec _ q102 (fun inst' => ∀ (W W' : NSA.Obj.El
     (D q97) → q4.Wire), W ≍ W' → ∀ (U : (i : NSA.Obj.El (D q97)) → C.Zone (W i)) (U' : (i : NSA.Obj.El (D q97)) → C.Zone (W' i)), U ≍ U' → Zone.pi U ≍ Zone.pi U') q115 q103 (@eq_of_heq _ q102 q103 q104) :) :);
     (@Eq.ndrec Obj (D q97) (fun I' => ∀ (inst : Scale.Small G (D q97)) (inst' : Scale.Small G I'), inst ≍ inst' → ∀ (W : NSA.Obj.El (D q97) → q4.Wire) (W' : NSA.Obj.El I' → q4.Wire), W ≍ W' → ∀ (U : (i : NSA.Obj.El (D q97)) → C.Zone (W i))
        (U' : (i : NSA.Obj.El I') → C.Zone (W' i)), U ≍ U' → Zone.pi U ≍ Zone.pi U') q117 (D q98) (eq_of_heq q99) (qi2 q97) (qi2 q98) (RichMeta.Knot.proof (qi2 q97) (qi2 q98)) (fun i => (X q97).wire) (fun i => (X q98).wire) q100 (fun i =>
        (X q97).den) (fun i => (X q98).den) q101 :)
   have q120 := RichMeta.Knot.plug (OnKernel.all q119) (Petit.knotted hd)
   have q129 := fun (q121 : NSA.Obj.El I) (q122 : NSA.Obj.El I) (q123 : NSA.Obj.El (D q121) ≍ NSA.Obj.El (D q122)) (q124 : ∀ (x : NSA.Obj.El (D q121)) (y : NSA.Obj.El (D q122)), x ≍ y → (X q121).den ≍ (X q122).den) => have q128 := (fun
     (q125 : NSA.Obj.El (D q121)) (q126 : NSA.Obj.El (D q122)) (q127 : q125 ≍ q126) => q124 _ _ q127 :); (RichMeta.Knot.lambdaEq _ _ _ _ _ _ q123 q128 :)
   have q137 := fun (q130 : NSA.Obj.El I) (q131 : NSA.Obj.El I) (q132 : X q130 ≍ X q131) (q133 : NSA.Obj.El (D q130)) (q134 : NSA.Obj.El (D q131)) (q135 : q133 ≍ q134) => @Eq.ndrec (HX.Obj C) (X q130) (fun self' => (X q130).den ≍ self'.den)
     (@HEq.refl (C.Zone (X q130).wire) ((X q130).den)) (X q131) (eq_of_heq q132)
   have q138 := RichMeta.Knot.plug (OnKernel.all q137) (@Petit.knotted I _ _ _ X hx)
   have q139 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q129) q56) q138
   have q140 := RichMeta.Knot.plug (RichMeta.Knot.plug q120 q66) q139
   let q146 := internalSpace Dyn
   let q156 := internalSpace Dyn
   let q160 := internalSpace Dyn
   let q174 := C.zoneSpace
   let q175 := Space.prod q160 (Space.prod q174 q174)
   have q194 := fun (q141 : Probe) => have q192 := (fun (q142 : Probe) (q143 : NSA.Obj.El (Arr q142.obj q141.obj)) (q144 : NSA.Obj.El q142.obj → NSA.Obj.El I) (q145 : Plot q144) => have q147 := (@Knobs.Coherent.legal_pi _
     (@Sig.coherent G κ) q142 :); have q148 := (Plot.app q147 (Plot.app (Petit.legal hd q142) q145) :); have q150 := (fun (q149 : NSA.Obj.El q142.obj) => @Sig.arity _ κ _ (qi2 (q144 q149)) :);
     have q151 := (@Plot.app _ _ _ _ _ _ _ _ q148 q150 (plot_proof q150) :); have q159 := (fun (q152 : Probe) (q153 : NSA.Obj.El (Arr q152.obj q142.obj)) (q154 : (j : NSA.Obj.El q152.obj) → NSA.Obj.El (D (q144 (ieval q153 j))))
     (q155 : Plot q154) => have q157 := (Plot.app (@legal_ieval_const q152.obj q142.obj q153 q152) (plot_id q152) :); have q158 := (Plot.app (Petit.legal hx q152) (Plot.app (Plot.asLegal q145 q152) q157) :); (Plot.app
     (@legal_wire G κ C q152) q158 :) :); have q161 := (@plot_fun q142 (fun i => NSA.Obj.El (D (q144 i))) (fun i x => q4.Wire) q156 q160 (fun i => instLawElInternalSpaceDyn (D (q144 i))) (fun i x => q4.wireLaw) (fun i i_1 => (X
     (q144 i)).wire) q159 :); have q162 := (Plot.app (@Obj.legal_mk G κ C q142) (Plot.app q151 q161) :); have q163 := (Plot.app (@legal_piNum G κ C q142) (Plot.app (Petit.legal hd q142) q145) :); have q165 := (fun
     (q164 : NSA.Obj.El q142.obj) => qi2 (q144 q164) :); have q166 := (@Plot.app _ _ _ _ _ _ _ _ q163 q165 (plot_proof q165) :); have q173 := (fun (q167 : Probe) (q168 : NSA.Obj.El (Arr q167.obj q142.obj))
     (q169 : (j : NSA.Obj.El q167.obj) → NSA.Obj.El (D (q144 (ieval q168 j)))) (q170 : Plot q169) => have q171 := (Plot.app (@legal_ieval_const q167.obj q142.obj q168 q167) (plot_id q167) :); (Plot.app (Petit.legal hx q167) (Plot.app
     (Plot.asLegal q145 q167) q171) :) :); have q176 := (@plot_fun q142 (fun i => NSA.Obj.El (D (q144 i))) (fun i x => HX.Obj C) q156 q175 (fun i => instLawElInternalSpaceDyn (D (q144 i))) (fun i x => instLawProdInternalSpaceDynZoneSpace)
     (fun i x => X (q144 i)) q173 :); have q177 := (Plot.app (@Zone.legal_pi G κ C q142) (Plot.app (Petit.legal hd q142) q145) :); have q178 := (@Plot.app _ _ _ _ _ _ _ _ q177 q165 (plot_proof q165) :); have q185 := (fun (q179 : Probe)
     (q180 : NSA.Obj.El (Arr q179.obj q142.obj)) (q181 : (j : NSA.Obj.El q179.obj) → NSA.Obj.El (D (q144 (ieval q180 j)))) (q182 : Plot q181) => have q183 := (Plot.app (@legal_ieval_const q179.obj q142.obj q180 q179) (plot_id q179) :);
     have q184 := (Plot.app (Petit.legal hx q179) (Plot.app (Plot.asLegal q145 q179) q183) :); (Plot.app (@legal_den G κ C q179) q184 :) :); have q186 := (@plot_fun q142 (fun i => NSA.Obj.El (D (q144 i))) (fun i x => C.Zone (X
     (q144 i)).wire) q156 q174 (fun i => instLawElInternalSpaceDyn (D (q144 i))) (fun i x => C.zoneLaw (X (q144 i)).wire) (fun i i_1 => (X (q144 i)).den) q185 :); have q187 := (Plot.app (Plot.app q162 (Plot.app q166 q176)) (Plot.app
     (Plot.app q178 q161) q186) :); have q190 := (fun (q188 : NSA.Obj.El q142.obj) => @pi._proof_2 _ κ C _ (qi2 (q144 q188)) (fun x => X (q144 q188)) :); (@Plot.app _ _ _ _ _ _ _ _ q187 q190 (@plot_proof q142 _ q190) :) :);
     (@plot_fun q141 (fun i => NSA.Obj.El I) (fun i x => HX.Obj C) q146 q175 (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun (i : NSA.Obj.El q141.obj) (i_1 : NSA.Obj.El I) =>
        { wire := Knobs.pi fun (i : NSA.Obj.El (D i_1)) => (X i_1).wire, num := piNum fun (x : NSA.Obj.El (D i_1)) => X i_1, den := Zone.pi fun (i : NSA.Obj.El (D i_1)) => (X i_1).den, le := q27 fun (x : NSA.Obj.El (D i_1)) =>
            X i_1 }) q192 :)
   have q195 := Petit.of_knotted (RichMeta.Knot.plug q96 q140) q194
   have q211 := fun (q196 : Probe) => have q209 := (fun (q197 : Probe) (q198 : NSA.Obj.El (Arr q197.obj q196.obj)) (q199 : NSA.Obj.El q197.obj → NSA.Obj.El I) (q200 : Plot q199) => have q207 := (fun (q201 : Probe) (q202 : NSA.Obj.El
     (Arr q201.obj q197.obj)) (q203 : (j : NSA.Obj.El q201.obj) → NSA.Obj.El (D (q199 (ieval q202 j)))) (q204 : Plot q203) => have q205 := (Plot.app (@legal_ieval_const q201.obj q197.obj q202 q201) (plot_id q201) :); (Plot.app
     (Petit.legal hx q201) (Plot.app (Plot.asLegal q200 q201) q205) :) :); (@plot_fun q197 (fun i => NSA.Obj.El (D (q199 i))) (fun i x => HX.Obj C) q156 q175 (fun i => instLawElInternalSpaceDyn (D (q199 i))) (fun i x =>
     instLawProdInternalSpaceDynZoneSpace) (fun i x => X (q199 i)) q207 :) :); (@plot_fun q196 (fun i => NSA.Obj.El I) (fun i x => NSA.Obj.El (D x) → HX.Obj C) q146 (Space.hom q156 q175) (fun i => instLawElInternalSpaceDyn I) (fun i x =>
                                                                                  instLawForallHom) (fun i i_1 x => X i_1) q209 :)
   have q212 := @rich_pi _ _ _ qi1 _ _ qi2 _ _ (Petit.of_knotted q95 q211) hu
   have q239 := @Obj.prod._proof_1 G κ C
   have q240 := fun (q213 : NSA.Obj.El I) (q214 : NSA.Obj.El I) => have q216 := (qi2 q213 :); let q217 := (Obj.pi fun (x : NSA.Obj.El (D q213)) => X q213 :); let q218 := (Knobs.prod q217.wire (X q213).wire :); have q219 := (qi2 q214 :);
     let q220 := (Obj.pi fun (x : NSA.Obj.El (D q214)) => X q214 :); fun (q215 : q218 ≍ Knobs.prod q220.wire (X q214).wire) (q221 : Zone.prod q217.num (X q213).num ≍ Zone.prod q220.num (X q214).num) (q222 : Zone.prod q217.den
     (X q213).den ≍ Zone.prod q220.den (X q214).den) => have q237 := (fun (q223 : C.Zone q218) (q224 : C.Zone q218) (q225 : q223 ≍ q224) => have q235 := (fun (q226 : C.Zone q218) (q227 : C.Zone q218) (q228 : q226 ≍ q227) =>
     have q233 := (fun (q229 : q226 ≤ q223) (q230 : q226 ≤ q223) (q231 : q229 ≍ q230) => @Eq.ndrec _ q229 (fun (le' : q226 ≤ q223) =>
     { wire := q218, num := q223, den := q226, le := q229 : HX.Obj C } ≍ { wire := q218, num := q223, den := q226, le := le' : HX.Obj C }) (@HEq.refl _ _) q230 (@eq_of_heq _ q229 q230 q231) :); (@Eq.ndrec _ _ (fun (den' : C.Zone q218) =>
     ∀ (le : q226 ≤ q223) (le' : den' ≤ q223), le ≍ le' → { wire := q218, num := q223, den := q226, le := le : HX.Obj C } ≍ { wire := q218, num := q223, den := den', le := le' : HX.Obj C }) q233 _ (@eq_of_heq _ q226 q227 q228) :) :);
     (@Eq.ndrec _ _ (fun (num' : C.Zone q218) => ∀ (den den' : C.Zone q218), den ≍ den' → ∀ (le : den ≤ q223)
     (le' : den' ≤ num'), le ≍ le' → { wire := q218, num := q223, den := den, le := le : HX.Obj C } ≍ { wire := q218, num := num', den := den', le := le' : HX.Obj C }) q235 _ (@eq_of_heq _ q223 q224 q225) :) :);
     (@Eq.ndrec q4.Wire q218 (fun (wire' : q4.Wire) => ∀ (num : C.Zone q218) (num' : C.Zone wire'), num ≍ num' → ∀ (den : C.Zone q218) (den' : C.Zone wire'), den ≍ den' → ∀ (le : den ≤ num)
        (le' : den' ≤ num'), le ≍ le' → { wire := q218, num := num, den := den, le := le : HX.Obj C } ≍ { wire := wire', num := num', den := den', le := le' : HX.Obj C }) q237 (Knobs.prod q220.wire (X q214).wire) (eq_of_heq q215)
        (Zone.prod q217.num (X q213).num) (Zone.prod q220.num (X q214).num) q221 (Zone.prod q217.den (X q213).den) (Zone.prod q220.den (X q214).den) q222 (@Obj.prod._proof_1 G κ C q217 (X q213)) (@Obj.prod._proof_1 G κ C q220 (X q214))
        (@RichMeta.Knot.proof _ _ (@Obj.prod._proof_1 G κ C q217 (X q213)) (@Obj.prod._proof_1 G κ C q220 (X q214))) :)
   have q241 := @OnKernel.all.{3} I (fun (i j : NSA.Obj.El I) => Knobs.prod (wire (C := C) (Obj.pi (I := D i) fun (x : NSA.Obj.El (D i)) => X i)) (X i).wire ≍ Knobs.prod (wire (C := C) (Obj.pi (I := D j) fun (x : NSA.Obj.El (D j)) => X j))
     (X j).wire → HEq (α := C.Zone (Knobs.prod (wire (C := C) (Obj.pi (I := D i) fun (x : NSA.Obj.El (D i)) => X i)) (X i).wire)) (Zone.prod (num (Obj.pi (I := D i) fun (x : NSA.Obj.El (D i)) => X i)) (X i).num) (β := C.Zone (Knobs.prod
     (wire (C := C) (Obj.pi (I := D j) fun (x : NSA.Obj.El (D j)) => X j)) (X j).wire)) (Zone.prod (num (Obj.pi (I := D j) fun (x : NSA.Obj.El (D j)) => X j)) (X j).num) → HEq (α := C.Zone (Knobs.prod (wire (C := C) (Obj.pi (I := D i) fun
     (x : NSA.Obj.El (D i)) => X i)) (X i).wire)) (Zone.prod (den (Obj.pi (I := D i) fun (x : NSA.Obj.El (D i)) => X i)) (X i).den) (β := C.Zone (Knobs.prod (wire (C := C) (Obj.pi (I := D j) fun (x : NSA.Obj.El (D j)) => X j)) (X j).wire))
     (Zone.prod (den (Obj.pi (I := D j) fun (x : NSA.Obj.El (D j)) => X j)) (X j).den) → { wire := Knobs.prod (wire (C := C) (Obj.pi (I := D i) fun (x : NSA.Obj.El (D i)) => X i)) (X i).wire, num := Zone.prod (num (Obj.pi (I := D i) fun
                                                                                             (x : NSA.Obj.El (D i)) => X i)) (X i).num, den := Zone.prod (den (Obj.pi (I := D i) fun (x : NSA.Obj.El (D i)) => X i)) (X i).den, le := q239
                                                                                             (Obj.pi (I := D i) fun (x : NSA.Obj.El (D i)) => X i)
                                                                                             (X i) : HX.Obj C } ≍ { wire := Knobs.prod (wire (C := C) (Obj.pi (I := D j) fun (x : NSA.Obj.El (D j)) => X j)) (X j).wire, num := Zone.prod (num
                                                                                                                      (Obj.pi (I := D j) fun (x : NSA.Obj.El (D j)) => X j)) (X j).num, den := Zone.prod (den (Obj.pi (I := D j) fun
                                                                                                                      (x : NSA.Obj.El (D j)) => X j)) (X j).den, le := q239 (Obj.pi (I := D j) fun (x : NSA.Obj.El (D j)) => X j)
                                                                                                                      (X j) : HX.Obj C }) q240
   have q255 := fun (q242 : NSA.Obj.El I) (q243 : NSA.Obj.El I) => have q245 := (qi2 q242 :); have q246 := (qi2 q243 :); fun (q244 : (Obj.pi fun (x : NSA.Obj.El (D q242)) => X q242).wire ≍ (Obj.pi fun (x : NSA.Obj.El (D q243)) =>
     X q243).wire) (q247 : (X q242).wire ≍ (X q243).wire) => have q253 := (fun (q248 : q4.Wire) (q249 : q4.Wire) (q250 : q248 = q249) => have q251 := (@HEq.refl q4.Wire (Knobs.prod (Obj.pi fun (x : NSA.Obj.El (D q242)) =>
     X q242).wire q248) :); (@Eq.ndrec _ q248 (fun (a' : q4.Wire) => Knobs.prod (Obj.pi fun (x : NSA.Obj.El (D q242)) => X q242).wire q248 ≍ Knobs.prod (Obj.pi fun (x : NSA.Obj.El (D q242)) => X q242).wire a') q251 q249 q250 :) :);
     (@Eq.ndrec q4.Wire ((Obj.pi fun (x : NSA.Obj.El (D q242)) => X q242).wire) (fun (a' : q4.Wire) => ∀ (a a'_1 : q4.Wire), a = a'_1 → Knobs.prod (Obj.pi fun (x : NSA.Obj.El (D q242)) => X q242).wire a ≍ Knobs.prod a' a'_1) q253 ((Obj.pi
        fun (x : NSA.Obj.El (D q243)) => X q243).wire) (eq_of_heq q244) ((X q242).wire) ((X q243).wire) (eq_of_heq q247) :)
   have q276 := fun (q256 : Probe) => have q274 := (fun (q257 : Probe) (q258 : NSA.Obj.El (Arr q257.obj q256.obj)) (q259 : NSA.Obj.El q257.obj → NSA.Obj.El I) (q260 : Plot q259) => have q261 := (@Knobs.Coherent.legal_pi _
     (@Sig.coherent G κ) q257 :); have q262 := (Plot.app q261 (Plot.app (Petit.legal hd q257) q260) :); have q264 := (fun (q263 : NSA.Obj.El q257.obj) => @Sig.arity _ κ _ (qi2 (q259 q263)) :);
     have q265 := (@Plot.app _ _ _ _ _ _ _ _ q262 q264 (plot_proof q264) :); have q272 := (fun (q266 : Probe) (q267 : NSA.Obj.El (Arr q266.obj q257.obj)) (q268 : (j : NSA.Obj.El q266.obj) → NSA.Obj.El (D (q259 (ieval q267 j))))
     (q269 : Plot q268) => have q270 := (Plot.app (@legal_ieval_const q266.obj q257.obj q267 q266) (plot_id q266) :); have q271 := (Plot.app (Petit.legal hx q266) (Plot.app (Plot.asLegal q260 q266) q270) :); (Plot.app
     (@legal_wire G κ C q266) q271 :) :); have q273 := (@plot_fun q257 (fun i => NSA.Obj.El (D (q259 i))) (fun i x => q4.Wire) q156 q160 (fun i => instLawElInternalSpaceDyn (D (q259 i))) (fun i x => q4.wireLaw) (fun i i_1 => (X
     (q259 i)).wire) q272 :); (Plot.app q265 q273 :) :); (@plot_fun q256 (fun i => NSA.Obj.El I) (fun i x => q4.Wire) q146 q160 (fun i => instLawElInternalSpaceDyn I) (fun i x => q4.wireLaw) (fun (i : NSA.Obj.El q256.obj)
                                                            (i_1 : NSA.Obj.El I) => Knobs.pi fun (i : NSA.Obj.El (D i_1)) => (X i_1).wire) q274 :)
   have q277 := Petit.of_knotted (RichMeta.Knot.plug q41 q66) q276
   have q278 := RichMeta.Knot.plug (OnKernel.all q255) (Petit.knotted q277)
   have q283 := fun (q279 : NSA.Obj.El I) (q280 : NSA.Obj.El I) (q281 : X q279 ≍ X q280) => @Eq.ndrec (HX.Obj C) (X q279) (fun self' => (X q279).wire ≍ self'.wire) (@HEq.refl q4.Wire ((X q279).wire)) (X q280) (eq_of_heq q281)
   have q284 := RichMeta.Knot.plug (OnKernel.all q283) (Petit.knotted hx)
   have q285 := RichMeta.Knot.plug q241 (RichMeta.Knot.plug q278 q284)
   have q312 := fun (q286 : NSA.Obj.El I) (q287 : NSA.Obj.El I) => have q289 := (qi2 q286 :); let q290 := ((Obj.pi fun (x : NSA.Obj.El (D q286)) => X q286).wire :); have q291 := (qi2 q287 :); fun (q288 : q290 ≍ (Obj.pi fun (x : NSA.Obj.El
     (D q287)) => X q287).wire) (q292 : (X q286).wire ≍ (X q287).wire) (q293 : (Obj.pi fun (x : NSA.Obj.El (D q286)) => X q286).num ≍ (Obj.pi fun (x : NSA.Obj.El (D q287)) => X q287).num) (q294 : (X q286).num ≍ (X q287).num) =>
     have q310 := (fun (q295 : q4.Wire) (q296 : q4.Wire) (q297 : q295 = q296) => have q308 := (fun (q298 : C.Zone q290) (q299 : C.Zone q290) (q300 : q298 ≍ q299) => have q306 := (fun (q301 : C.Zone q295) (q302 : C.Zone q295)
     (q303 : q301 ≍ q302) => have q304 := (@HEq.refl (C.Zone (Knobs.prod q290 q295)) (Zone.prod q298 q301) :); (@Eq.ndrec (C.Zone q295) q301 (fun V' => Zone.prod q298 q301 ≍ Zone.prod q298 V') q304 q302 (eq_of_heq q303) :) :);
     (@Eq.ndrec _ _ (fun U' => ∀ (V V' : C.Zone q295), V ≍ V' → Zone.prod q298 V ≍ Zone.prod U' V') q306 _ (eq_of_heq q300) :) :); (@Eq.ndrec _ _ (fun B' => ∀ (U U' : C.Zone q290), U ≍ U' → ∀ (V : C.Zone q295)
     (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q308 _ q297 :) :); (@Eq.ndrec q4.Wire q290 (fun A' => ∀ (B B' : q4.Wire), B = B' → ∀ (U : C.Zone q290) (U' : C.Zone A'), U ≍ U' → ∀ (V : C.Zone B)
                                                                                       (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q310 ((Obj.pi fun (x : NSA.Obj.El (D q287)) => X q287).wire) (eq_of_heq q288) ((X q286).wire)
                                                                                       ((X q287).wire) (eq_of_heq q292) ((Obj.pi fun x => X q286).num) ((Obj.pi fun x => X q287).num) q293 ((X q286).num) ((X q287).num) q294 :)
   have q313 := @OnKernel.all.{3} I (fun (i j : NSA.Obj.El I) => (Obj.pi fun (x : NSA.Obj.El (D i)) => X i).wire ≍ (Obj.pi fun (x : NSA.Obj.El (D j)) => X j).wire → (X i).wire ≍ (X j).wire → (Obj.pi fun (x : NSA.Obj.El (D i)) =>
     X i).num ≍ (Obj.pi fun (x : NSA.Obj.El (D j)) => X j).num → (X i).num ≍ (X j).num → Zone.prod (Obj.pi fun (x : NSA.Obj.El (D i)) => X i).num (X i).num ≍ Zone.prod (Obj.pi fun (x : NSA.Obj.El (D j)) => X j).num (X j).num) q312
   have q314 := RichMeta.Knot.plug (RichMeta.Knot.plug q313 (Petit.knotted q277)) q284
   have q334 := fun (q315 : Probe) => have q332 := (fun (q316 : Probe) (q317 : NSA.Obj.El (Arr q316.obj q315.obj)) (q318 : NSA.Obj.El q316.obj → NSA.Obj.El I) (q319 : Plot q318) => have q320 := (Plot.app (@legal_piNum G κ C q316) (Plot.app
     (Petit.legal hd q316) q319) :); have q322 := (fun (q321 : NSA.Obj.El q316.obj) => qi2 (q318 q321) :); have q323 := (@Plot.app _ _ _ _ _ _ _ _ q320 q322 (plot_proof q322) :); have q330 := (fun (q324 : Probe) (q325 : NSA.Obj.El
     (Arr q324.obj q316.obj)) (q326 : (j : NSA.Obj.El q324.obj) → NSA.Obj.El (D (q318 (ieval q325 j)))) (q327 : Plot q326) => have q328 := (Plot.app (@legal_ieval_const q324.obj q316.obj q325 q324) (plot_id q324) :); (Plot.app
     (Petit.legal hx q324) (Plot.app (Plot.asLegal q319 q324) q328) :) :); have q331 := (@plot_fun q316 (fun i => NSA.Obj.El (D (q318 i))) (fun i x => HX.Obj C) q156 q175 (fun i => instLawElInternalSpaceDyn (D (q318 i))) (fun i x =>
     instLawProdInternalSpaceDynZoneSpace) (fun i x => X (q318 i)) q330 :); (Plot.app q323 q331 :) :);
     (@plot_fun q315 (fun i => NSA.Obj.El I) (fun (i : NSA.Obj.El q315.obj) (x : NSA.Obj.El I) => C.Zone (Knobs.pi fun (i : NSA.Obj.El (D x)) => (X x).wire)) q146 q174 (fun i => instLawElInternalSpaceDyn I) (fun i x => C.zoneLaw (Knobs.pi
        fun i => (X x).wire)) (fun i i_1 => piNum fun x => X i_1) q332 :)
   have q335 := Petit.of_knotted (RichMeta.Knot.plug q85 q95) q334
   have q340 := fun (q336 : NSA.Obj.El I) (q337 : NSA.Obj.El I) (q338 : X q336 ≍ X q337) => @Eq.ndrec (HX.Obj C) (X q336) (fun self' => (X q336).num ≍ self'.num) (@HEq.refl (C.Zone (X q336).wire) ((X q336).num)) (X q337) (eq_of_heq q338)
   have q341 := RichMeta.Knot.plug (OnKernel.all q340) (Petit.knotted hx)
   have q342 := RichMeta.Knot.plug (RichMeta.Knot.plug q314 (Petit.knotted q335)) q341
   have q369 := fun (q343 : NSA.Obj.El I) (q344 : NSA.Obj.El I) => have q346 := (qi2 q343 :); let q347 := ((Obj.pi fun (x : NSA.Obj.El (D q343)) => X q343).wire :); have q348 := (qi2 q344 :); fun (q345 : q347 ≍ (Obj.pi fun (x : NSA.Obj.El
     (D q344)) => X q344).wire) (q349 : (X q343).wire ≍ (X q344).wire) (q350 : (Obj.pi fun (x : NSA.Obj.El (D q343)) => X q343).den ≍ (Obj.pi fun (x : NSA.Obj.El (D q344)) => X q344).den) (q351 : (X q343).den ≍ (X q344).den) =>
     have q367 := (fun (q352 : q4.Wire) (q353 : q4.Wire) (q354 : q352 = q353) => have q365 := (fun (q355 : C.Zone q347) (q356 : C.Zone q347) (q357 : q355 ≍ q356) => have q363 := (fun (q358 : C.Zone q352) (q359 : C.Zone q352)
     (q360 : q358 ≍ q359) => have q361 := (@HEq.refl (C.Zone (Knobs.prod q347 q352)) (Zone.prod q355 q358) :); (@Eq.ndrec (C.Zone q352) q358 (fun V' => Zone.prod q355 q358 ≍ Zone.prod q355 V') q361 q359 (eq_of_heq q360) :) :);
     (@Eq.ndrec _ _ (fun U' => ∀ (V V' : C.Zone q352), V ≍ V' → Zone.prod q355 V ≍ Zone.prod U' V') q363 _ (eq_of_heq q357) :) :); (@Eq.ndrec _ _ (fun B' => ∀ (U U' : C.Zone q347), U ≍ U' → ∀ (V : C.Zone q352)
     (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q365 _ q354 :) :); (@Eq.ndrec q4.Wire q347 (fun A' => ∀ (B B' : q4.Wire), B = B' → ∀ (U : C.Zone q347) (U' : C.Zone A'), U ≍ U' → ∀ (V : C.Zone B)
                                                                                       (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q367 ((Obj.pi fun (x : NSA.Obj.El (D q344)) => X q344).wire) (eq_of_heq q345) ((X q343).wire)
                                                                                       ((X q344).wire) (eq_of_heq q349) ((Obj.pi fun x => X q343).den) ((Obj.pi fun x => X q344).den) q350 ((X q343).den) ((X q344).den) q351 :)
   have q370 := @OnKernel.all.{3} I (fun (i j : NSA.Obj.El I) => (Obj.pi fun (x : NSA.Obj.El (D i)) => X i).wire ≍ (Obj.pi fun (x : NSA.Obj.El (D j)) => X j).wire → (X i).wire ≍ (X j).wire → (Obj.pi fun (x : NSA.Obj.El (D i)) =>
     X i).den ≍ (Obj.pi fun (x : NSA.Obj.El (D j)) => X j).den → (X i).den ≍ (X j).den → Zone.prod (Obj.pi fun (x : NSA.Obj.El (D i)) => X i).den (X i).den ≍ Zone.prod (Obj.pi fun (x : NSA.Obj.El (D j)) => X j).den (X j).den) q369
   have q371 := RichMeta.Knot.plug (RichMeta.Knot.plug q370 (Petit.knotted q277)) q284
   have q399 := fun (q372 : Probe) => have q397 := (fun (q373 : Probe) (q374 : NSA.Obj.El (Arr q373.obj q372.obj)) (q375 : NSA.Obj.El q373.obj → NSA.Obj.El I) (q376 : Plot q375) => have q377 := (Plot.app (@Zone.legal_pi G κ C q373)
     (Plot.app (Petit.legal hd q373) q376) :); have q379 := (fun (q378 : NSA.Obj.El q373.obj) => qi2 (q375 q378) :); have q380 := (@Plot.app _ _ _ _ _ _ _ _ q377 q379 (plot_proof q379) :); have q387 := (fun (q381 : Probe) (q382 : NSA.Obj.El
     (Arr q381.obj q373.obj)) (q383 : (j : NSA.Obj.El q381.obj) → NSA.Obj.El (D (q375 (ieval q382 j)))) (q384 : Plot q383) => have q385 := (Plot.app (@legal_ieval_const q381.obj q373.obj q382 q381) (plot_id q381) :); have q386 := (Plot.app
     (Petit.legal hx q381) (Plot.app (Plot.asLegal q376 q381) q385) :); (Plot.app (@legal_wire G κ C q381) q386 :) :); have q388 := (@plot_fun q373 (fun i => NSA.Obj.El (D (q375 i))) (fun i x => q4.Wire) q156 q160 (fun i =>
     instLawElInternalSpaceDyn (D (q375 i))) (fun i x => q4.wireLaw) (fun i i_1 => (X (q375 i)).wire) q387 :); have q395 := (fun (q389 : Probe) (q390 : NSA.Obj.El (Arr q389.obj q373.obj)) (q391 : (j : NSA.Obj.El q389.obj) → NSA.Obj.El (D
     (q375 (ieval q390 j)))) (q392 : Plot q391) => have q393 := (Plot.app (@legal_ieval_const q389.obj q373.obj q390 q389) (plot_id q389) :); have q394 := (Plot.app (Petit.legal hx q389) (Plot.app (Plot.asLegal q376 q389) q393) :);
     (Plot.app (@legal_den G κ C q389) q394 :) :); have q396 := (@plot_fun q373 (fun i => NSA.Obj.El (D (q375 i))) (fun i x => C.Zone (X (q375 i)).wire) q156 q174 (fun i => instLawElInternalSpaceDyn (D (q375 i))) (fun i x => C.zoneLaw (X
     (q375 i)).wire) (fun i i_1 => (X (q375 i)).den) q395 :); (Plot.app (Plot.app q380 q388) q396 :) :);
     (@plot_fun q372 (fun i => NSA.Obj.El I) (fun (i : NSA.Obj.El q372.obj) (x : NSA.Obj.El I) => C.Zone (Knobs.pi fun (i : NSA.Obj.El (D x)) => (X x).wire)) q146 q174 (fun i => instLawElInternalSpaceDyn I) (fun i x => C.zoneLaw (Knobs.pi
        fun i => (X x).wire)) (fun i i_1 => Zone.pi fun i => (X i_1).den) q397 :)
   have q400 := RichMeta.Knot.plug q371 (Petit.knotted (Petit.of_knotted q140 q399))
   have q405 := fun (q401 : NSA.Obj.El I) (q402 : NSA.Obj.El I) (q403 : X q401 ≍ X q402) => @Eq.ndrec (HX.Obj C) (X q401) (fun self' => (X q401).den ≍ self'.den) (@HEq.refl (C.Zone (X q401).wire) ((X q401).den)) (X q402) (eq_of_heq q403)
   have q406 := RichMeta.Knot.plug (OnKernel.all q405) (Petit.knotted hx)
   have q407 := RichMeta.Knot.plug (RichMeta.Knot.plug q285 q342) (RichMeta.Knot.plug q400 q406)
   have q443 := fun (q408 : Probe) => have q441 := (fun (q409 : Probe) (q410 : NSA.Obj.El (Arr q409.obj q408.obj)) (q411 : NSA.Obj.El q409.obj → NSA.Obj.El I) (q412 : Plot q411) => have q413 := (@Knobs.Coherent.legal_prod _
     (@Sig.coherent G κ) q409 :); have q414 := (Plot.app (@Obj.legal_pi G κ C q409) (Plot.app (Petit.legal hd q409) q412) :); have q416 := (fun (q415 : NSA.Obj.El q409.obj) => qi2 (q411 q415) :);
     have q417 := (@Plot.app _ _ _ _ _ _ _ _ q414 q416 (plot_proof q416) :); have q424 := (fun (q418 : Probe) (q419 : NSA.Obj.El (Arr q418.obj q409.obj)) (q420 : (j : NSA.Obj.El q418.obj) → NSA.Obj.El (D (q411 (ieval q419 j))))
     (q421 : Plot q420) => have q422 := (Plot.app (@legal_ieval_const q418.obj q409.obj q419 q418) (plot_id q418) :); (Plot.app (Petit.legal hx q418) (Plot.app (Plot.asLegal q412 q418) q422) :) :); have q425 := (@plot_fun q409 (fun i =>
     NSA.Obj.El (D (q411 i))) (fun i x => HX.Obj C) q156 q175 (fun i => instLawElInternalSpaceDyn (D (q411 i))) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i x => X (q411 i)) q424 :); have q426 := (Plot.app
     (@legal_wire G κ C q409) (Plot.app q417 q425) :); have q427 := (Plot.app (@legal_wire G κ C q409) (Plot.app (Petit.legal hx q409) q412) :); have q428 := (Plot.app (@Obj.legal_mk G κ C q409) (Plot.app (Plot.app q413 q426) q427) :);
     have q429 := (Plot.app (Plot.app (@Zone.legal_prod G κ C q409) q426) q427 :); have q430 := (Plot.app (@legal_num G κ C q409) (Plot.app q417 q425) :); have q431 := (Plot.app (@legal_num G κ C q409) (Plot.app
     (Petit.legal hx q409) q412) :); have q432 := (Plot.app q428 (Plot.app (Plot.app q429 q430) q431) :); have q433 := (Plot.app (@legal_den G κ C q409) (Plot.app q417 q425) :); have q434 := (Plot.app (@legal_den G κ C q409) (Plot.app
     (Petit.legal hx q409) q412) :); have q435 := (Plot.app q432 (Plot.app (Plot.app q429 q433) q434) :); have q439 := (fun (q436 : NSA.Obj.El q409.obj) => have q437 := (qi2 (q411 q436) :); (@Obj.prod._proof_1 G κ C (Obj.pi fun
     (x : NSA.Obj.El (D (q411 q436))) => X (q411 q436)) (X (q411 q436)) :) :); (@Plot.app _ _ _ _ _ _ _ _ q435 q439 (@plot_proof q409 _ q439) :) :);
     (@plot_fun q408 (fun i => NSA.Obj.El I) (fun i x => HX.Obj C) q146 q175 (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun (i : NSA.Obj.El q408.obj) (i_1 : NSA.Obj.El I) =>
        { wire := Knobs.prod (Obj.pi fun (x : NSA.Obj.El (D i_1)) => X i_1).wire (X i_1).wire, num := Zone.prod (Obj.pi fun (x : NSA.Obj.El (D i_1)) => X i_1).num (X i_1).num, den := Zone.prod (Obj.pi fun (x : NSA.Obj.El (D i_1)) =>
            X i_1).den (X i_1).den, le := q239 (Obj.pi fun (x : NSA.Obj.El (D i_1)) => X i_1) (X i_1) }) q441 :)
   have q464 := fun (q444 : NSA.Obj.El I) (q445 : NSA.Obj.El I) => have q447 := (qi2 q444 :); let q448 := (Obj.pi fun (x : NSA.Obj.El (D q444)) => X q444 :); have q449 := (qi2 q445 :); fun (q446 : q448 ≍ Obj.pi fun (x : NSA.Obj.El
     (D q445)) => X q445) (q450 : X q444 ≍ X q445) (q451 : Hom.codiag (D q444) (X q444) ≍ Hom.codiag (D q445) (X q445)) => have q462 := (fun (q452 : HX.Obj C) (q453 : HX.Obj C) (q454 : q452 = q453) => have q460 := (fun
     (q455 : Hom q448 q452) (q456 : Hom q448 q452) (q457 : q455 ≍ q456) => have q458 := (@HEq.refl (Obj.Sub (Obj.prod q448 q452)) q455.graph :); (@Eq.ndrec (Hom q448 q452) q455 (fun self' => q455.graph ≍ self'.graph) q458 q456
     (eq_of_heq q457) :) :); (@Eq.ndrec _ _ (fun Y' => ∀ (self : Hom q448 q452) (self' : Hom q448 Y'), self ≍ self' → self.graph ≍ self'.graph) q460 _ q454 :) :);
     (@Eq.ndrec (HX.Obj C) q448 (fun X' => ∀ (Y Y' : HX.Obj C), Y = Y' → ∀ (self : Hom q448 Y) (self' : Hom X' Y'), self ≍ self' → self.graph ≍ self'.graph) q462 (Obj.pi fun (x : NSA.Obj.El (D q445)) => X q445) (eq_of_heq q446) (X q444)
        (X q445) (eq_of_heq q450) (Hom.codiag (D q444) (X q444)) (Hom.codiag (D q445) (X q445)) q451 :)
   have q465 := @OnKernel.all.{3} I (fun (i j : NSA.Obj.El I) => ((Obj.pi fun (x : NSA.Obj.El (D i)) => X i) ≍ Obj.pi fun (x : NSA.Obj.El (D j)) => X j) → X i ≍ X j → Hom.codiag (D i) (X i) ≍ Hom.codiag (D j) (X j) → (Hom.codiag (D i)
     (X i)).graph ≍ (Hom.codiag (D j) (X j)).graph) q464
   have q466 := RichMeta.Knot.plug (RichMeta.Knot.plug q465 (Petit.knotted q195)) (Petit.knotted hx)
   have q483 := fun (q467 : NSA.Obj.El I) (q468 : NSA.Obj.El I) (q469 : D q467 ≍ D q468) (q470 : X q467 ≍ X q468) => have q481 := (fun (q471 : Scale.Small G (D q467)) (q472 : Scale.Small G (D q467)) (q473 : q471 ≍ q472) => have q479 := (fun
     (q474 : HX.Obj C) (q475 : HX.Obj C) (q476 : q474 = q475) => have q477 := (@HEq.refl (Hom (Obj.pi fun (x : NSA.Obj.El (D q467)) => q474) q474) (Hom.codiag (D q467) q474) :); (@Eq.ndrec (HX.Obj C) q474 (fun X' => Hom.codiag
     (D q467) q474 ≍ Hom.codiag (D q467) X') q477 q475 q476 :) :); (@Eq.ndrec _ q471 (fun inst' => ∀ (X X' : HX.Obj C), X = X' → Hom.codiag (D q467) X ≍ Hom.codiag (D q467) X') q479 q472 (@eq_of_heq _ q471 q472 q473) :) :);
     (@Eq.ndrec Obj (D q467) (fun I' => ∀ (inst : Scale.Small G (D q467)) (inst' : Scale.Small G I'), inst ≍ inst' → ∀ (X X' : HX.Obj C), X = X' → Hom.codiag (D q467) X ≍ Hom.codiag I' X') q481 (D q468) (eq_of_heq q469) (qi2 q467)
        (qi2 q468) (RichMeta.Knot.proof (qi2 q467) (qi2 q468)) (X q467) (X q468) (eq_of_heq q470) :)
   have q484 := RichMeta.Knot.plug (OnKernel.all q483) (Petit.knotted hd)
   have q485 := RichMeta.Knot.plug q466 (RichMeta.Knot.plug q484 (Petit.knotted hx))
   have q510 := fun (q486 : Probe) => have q508 := (fun (q487 : Probe) (q488 : NSA.Obj.El (Arr q487.obj q486.obj)) (q489 : NSA.Obj.El q487.obj → NSA.Obj.El I) (q490 : Plot q489) => have q491 := (Plot.app (@Obj.legal_pi G κ C q487) (Plot.app
     (Petit.legal hd q487) q490) :); have q493 := (fun (q492 : NSA.Obj.El q487.obj) => qi2 (q489 q492) :); have q494 := (@Plot.app _ _ _ _ _ _ _ _ q491 q493 (plot_proof q493) :); have q501 := (fun (q495 : Probe) (q496 : NSA.Obj.El
     (Arr q495.obj q487.obj)) (q497 : (j : NSA.Obj.El q495.obj) → NSA.Obj.El (D (q489 (ieval q496 j)))) (q498 : Plot q497) => have q499 := (Plot.app (@legal_ieval_const q495.obj q487.obj q496 q495) (plot_id q495) :); (Plot.app
     (Petit.legal hx q495) (Plot.app (Plot.asLegal q490 q495) q499) :) :); have q502 := (@plot_fun q487 (fun i => NSA.Obj.El (D (q489 i))) (fun i x => HX.Obj C) q156 q175 (fun i => instLawElInternalSpaceDyn (D (q489 i))) (fun i x =>
     instLawProdInternalSpaceDynZoneSpace) (fun i x => X (q489 i)) q501 :); have q503 := (Plot.app (@Hom.legal_graph G κ C q487) (Plot.app q494 q502) :); have q504 := (Plot.app q503 (Plot.app (Petit.legal hx q487) q490) :);
     have q505 := (Plot.app (@Hom.legal_codiag G κ C q487) (Plot.app (Petit.legal hd q487) q490) :); have q506 := (@Plot.app _ _ _ _ _ _ _ _ q505 q493 (plot_proof q493) :); have q507 := (Plot.app q506 (Plot.app
     (Petit.legal hx q487) q490) :); (Plot.app q504 q507 :) :); (@plot_fun q486 (fun i => NSA.Obj.El I) (fun (i : NSA.Obj.El q486.obj) (x : NSA.Obj.El I) => Obj.Sub (Obj.prod (Obj.pi fun (x_1 : NSA.Obj.El (D x)) => X x) (X x))) q146 q174
                                                                   (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawZoneSpace) (fun i i_1 => (Hom.codiag (D i_1) (X i_1)).graph) q508 :)
   have q511 := @rich_petit _ _ _ qi1 _ _ _ (Petit.of_knotted q407 q443) (Petit.of_knotted q485 q510)
   exact @Hom.rich_image _ _ _ qi1 _ _ _ _ q195 hx q212 _ q511)

end Obj.Sub
end OAI.NumberTheory.RankCircuits.HX
