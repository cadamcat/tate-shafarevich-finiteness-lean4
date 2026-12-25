-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Rich.Zone
public import OAI.NumberTheory.RankCircuits.HX.Image

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} [C.Wealth] {I : NSA.Obj.{3}}

-- Keep ambient assumptions uniform
set_option linter.unusedSectionVars false
variable {X Y Z : I → C.Obj} {U : ∀ i, (X i).Sub} {V : ∀ i, (Y i).Sub}
variable (hx : Petit X) (hy : Petit Y) (hz : Petit Z) (hu : Richly U) (hv : Richly V)

namespace Descends
variable {f : ∀ i, κ.Arr (X i).wire (Y i).wire}
    (hf : Petit f) (q : ∀ i, Descends (X i) (Y i) (f i))
include hx hy hf

include hu in
theorem rich_push : Richly (fun i => (q i).push (U i)) := by unfold push; (set_option backward.isDefEq.respectTransparency false in
                                                                           rename_i qqi1
                                                                           have qq5 := fun (qq1 : NSA.Obj.El I) (qq2 : NSA.Obj.El I) (qq3 : Y qq1 ≍ Y qq2) => @Eq.ndrec (HX.Obj C) (Y qq1) (fun self' => (Y qq1).wire ≍ self'.wire)
                                                                             (@HEq.refl κ.Wire ((Y qq1).wire)) (Y qq2) (eq_of_heq qq3)
                                                                           have qq6 := RichMeta.Knot.plug (OnKernel.all qq5) (@Petit.knotted I _ _ _ Y hy)
                                                                           have qq15 := fun (qq7 : Probe) => have qq13 := (fun (qq8 : Probe) (qq9 : NSA.Obj.El (Arr qq8.obj qq7.obj)) (qq10 : NSA.Obj.El qq8.obj → NSA.Obj.El I)
                                                                             (qq11 : Plot qq10) => Plot.app (@Obj.legal_wire G κ C qq8) (Plot.app (Petit.legal hy qq8) qq11) :);
                                                                             (@plot_fun qq7 (fun i => NSA.Obj.El I) (fun i x => κ.Wire) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x => κ.wireLaw)
                                                                                (fun i i_1 => (Y i_1).wire) qq13 :)
                                                                           have qq16 := @Zone.rich_image _ _ _ qqi1 _ _ _ _ _ (Obj.Sub.rich_zone hu) (Petit.of_knotted qq6 qq15) hf
                                                                           have qq21 := fun (qq17 : NSA.Obj.El I) (qq18 : NSA.Obj.El I) (qq19 : Y qq17 ≍ Y qq18) => @Eq.ndrec (HX.Obj C) (Y qq17) (fun self' => (Y qq17).den ≍ self'.den)
                                                                             (@HEq.refl (C.Zone (Y qq17).wire) ((Y qq17).den)) (Y qq18) (eq_of_heq qq19)
                                                                           have qq22 := RichMeta.Knot.plug (OnKernel.all qq21) (@Petit.knotted I _ _ _ Y hy)
                                                                           have qq31 := fun (qq23 : Probe) => have qq29 := (fun (qq24 : Probe) (qq25 : NSA.Obj.El (Arr qq24.obj qq23.obj)) (qq26 : NSA.Obj.El qq24.obj → NSA.Obj.El I)
                                                                             (qq27 : Plot qq26) => Plot.app (@Obj.legal_den G κ C qq24) (Plot.app (Petit.legal hy qq24) qq27) :);
                                                                             (@plot_fun qq23 (fun i => NSA.Obj.El I) (fun i x => C.Zone (Y x).wire) (internalSpace Dyn) C.zoneSpace (fun i => instLawElInternalSpaceDyn I) (fun i x => C.zoneLaw
                                                                                (Y x).wire) (fun i i_1 => (Y i_1).den) qq29 :)
                                                                           have qq32 := @Zone.rich_petit _ _ _ qqi1 _ _ _ (Petit.of_knotted qq6 qq15) (Petit.of_knotted qq22 qq31)
                                                                           have qq35 := fun (qq33 : NSA.Obj.El I) => @push._proof_1 G κ C (X qq33) (Y qq33) (f qq33) (U qq33)
                                                                           have qq37 := fun (qq36 : NSA.Obj.El I) => push._proof_2 (q qq36) (U qq36)
                                                                           exact Obj.Sub.rich_mk (@Zone.rich_sup _ _ _ qqi1 _ _ _ _ qq16 qq32) qq35 qq37)

include hv in
theorem rich_pull : Richly (fun i => (q i).pull (V i)) := by unfold pull; (set_option backward.isDefEq.respectTransparency false in
                                                                           rename_i qqi1
                                                                           have qq5 := fun (qq1 : NSA.Obj.El I) (qq2 : NSA.Obj.El I) (qq3 : X qq1 ≍ X qq2) => @Eq.ndrec (HX.Obj C) (X qq1) (fun self' => (X qq1).wire ≍ self'.wire)
                                                                             (@HEq.refl κ.Wire ((X qq1).wire)) (X qq2) (eq_of_heq qq3)
                                                                           have qq6 := RichMeta.Knot.plug (OnKernel.all qq5) (@Petit.knotted I _ _ _ X hx)
                                                                           have qq15 := fun (qq7 : Probe) => have qq13 := (fun (qq8 : Probe) (qq9 : NSA.Obj.El (Arr qq8.obj qq7.obj)) (qq10 : NSA.Obj.El qq8.obj → NSA.Obj.El I)
                                                                             (qq11 : Plot qq10) => Plot.app (@Obj.legal_wire G κ C qq8) (Plot.app (Petit.legal hx qq8) qq11) :);
                                                                             (@plot_fun qq7 (fun i => NSA.Obj.El I) (fun i x => κ.Wire) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x => κ.wireLaw)
                                                                                (fun i i_1 => (X i_1).wire) qq13 :)
                                                                           have qq20 := fun (qq16 : NSA.Obj.El I) (qq17 : NSA.Obj.El I) (qq18 : X qq16 ≍ X qq17) => @Eq.ndrec (HX.Obj C) (X qq16) (fun self' => (X qq16).num ≍ self'.num)
                                                                             (@HEq.refl (C.Zone (X qq16).wire) ((X qq16).num)) (X qq17) (eq_of_heq qq18)
                                                                           have qq21 := RichMeta.Knot.plug (OnKernel.all qq20) (@Petit.knotted I _ _ _ X hx)
                                                                           have qq30 := fun (qq22 : Probe) => have qq28 := (fun (qq23 : Probe) (qq24 : NSA.Obj.El (Arr qq23.obj qq22.obj)) (qq25 : NSA.Obj.El qq23.obj → NSA.Obj.El I)
                                                                             (qq26 : Plot qq25) => Plot.app (@Obj.legal_num G κ C qq23) (Plot.app (Petit.legal hx qq23) qq26) :);
                                                                             (@plot_fun qq22 (fun i => NSA.Obj.El I) (fun i x => C.Zone (X x).wire) (internalSpace Dyn) C.zoneSpace (fun i => instLawElInternalSpaceDyn I) (fun i x => C.zoneLaw
                                                                                (X x).wire) (fun i i_1 => (X i_1).num) qq28 :)
                                                                           have qq31 := @Zone.rich_petit _ _ _ qqi1 _ _ _ (Petit.of_knotted qq6 qq15) (Petit.of_knotted qq21 qq30)
                                                                           have qq32 := @Zone.rich_whereIn _ _ _ qqi1 _ _ _ _ _ _ qq31 (Obj.Sub.rich_zone hv) hf
                                                                           have qq34 := fun (qq33 : NSA.Obj.El I) => pull._proof_1 (q qq33) (V qq33)
                                                                           have qq37 := fun (qq35 : NSA.Obj.El I) => @pull._proof_2 G κ C (X qq35) (Y qq35) (f qq35) (V qq35)
                                                                           exact Obj.Sub.rich_mk qq32 qq34 qq37)

end Descends

namespace Obj.Sub
include hu hv in
theorem rich_prod : Richly (fun i => (U i).prod (V i)) := by unfold prod; (set_option backward.isDefEq.respectTransparency false in
                                                                           rename_i qi1
                                                                           have q1 := @Zone.rich_prod _ _ _ qi1 _ _ _ _ _ (rich_zone hu) (rich_zone hv)
                                                                           have q3 := fun (q2 : NSA.Obj.El I) => @prod._proof_1 G κ C (X q2) (Y q2) (U q2) (V q2)
                                                                           have q5 := fun (q4 : NSA.Obj.El I) => @prod._proof_2 G κ C (X q4) (Y q4) (U q4) (V q4)
                                                                           exact @rich_mk G κ C I (fun i => Obj.prod (X i) (Y i)) (fun i => Zone.prod (U i).zone (V i).zone) q1 q3 q5)

variable {R : ∀ i, (X i ×ₕ Y i).Sub} (hr : Richly R)
include hx hy hr

theorem rich_dom : Richly (fun i => (R i).dom) := by unfold dom; (set_option backward.isDefEq.respectTransparency false in
                                                                  rename_i qi1
                                                                  let q4 := κ.toKnobs
                                                                  have q24 := @Obj.prod._proof_1 G κ C
                                                                  have q25 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) => let q5 := (Knobs.prod (X q1).wire (Y q1).wire :); fun (q3 : q5 ≍ Knobs.prod (X q2).wire (Y q2).wire)
                                                                    (q6 : Zone.prod (X q1).num (Y q1).num ≍ Zone.prod (X q2).num (Y q2).num) (q7 : Zone.prod (X q1).den (Y q1).den ≍ Zone.prod (X q2).den (Y q2).den) => have q22 := (fun
                                                                    (q8 : C.Zone q5) (q9 : C.Zone q5) (q10 : q8 ≍ q9) => have q20 := (fun (q11 : C.Zone q5) (q12 : C.Zone q5) (q13 : q11 ≍ q12) => have q18 := (fun (q14 : q11 ≤ q8)
                                                                    (q15 : q11 ≤ q8) (q16 : q14 ≍ q15) => @Eq.ndrec _ q14 (fun (le' : q11 ≤ q8) =>
                                                                    { wire := q5, num := q8, den := q11, le := q14 : HX.Obj C } ≍ { wire := q5, num := q8, den := q11, le := le' : HX.Obj C }) (@HEq.refl _ _) q15
                                                                    (@eq_of_heq _ q14 q15 q16) :); (@Eq.ndrec _ _ (fun (den' : C.Zone q5) => ∀ (le : q11 ≤ q8)
                                                                    (le' : den' ≤ q8), le ≍ le' → { wire := q5, num := q8, den := q11, le := le : HX.Obj C } ≍ { wire := q5, num := q8, den := den', le := le' : HX.Obj C }) q18 _
                                                                    (eq_of_heq q13) :) :); (@Eq.ndrec _ _ (fun (num' : C.Zone q5) => ∀ (den den' : C.Zone q5), den ≍ den' → ∀ (le : den ≤ q8)
                                                                    (le' : den' ≤ num'), le ≍ le' → { wire := q5, num := q8, den := den, le := le : HX.Obj C } ≍ { wire := q5, num := num', den := den', le := le' : HX.Obj C }) q20 _
                                                                    (eq_of_heq q10) :) :); (@Eq.ndrec q4.Wire q5 (fun (wire' : q4.Wire) => ∀ (num : C.Zone q5) (num' : C.Zone wire'), num ≍ num' → ∀ (den : C.Zone q5)
                                                                                              (den' : C.Zone wire'), den ≍ den' → ∀ (le : den ≤ num)
                                                                                              (le' : den' ≤ num'), le ≍ le' → { wire := q5, num := num, den := den, le := le : HX.Obj C } ≍ { wire := wire', num := num', den := den', le := le' : HX.Obj C }) q22
                                                                                              (Knobs.prod (X q2).wire (Y q2).wire) (eq_of_heq q3) (Zone.prod (X q1).num (Y q1).num) (Zone.prod (X q2).num (Y q2).num) q6 (Zone.prod (X q1).den
                                                                                              (Y q1).den) (Zone.prod (X q2).den (Y q2).den) q7 (@Obj.prod._proof_1 G κ C (X q1) (Y q1)) (@Obj.prod._proof_1 G κ C (X q2) (Y q2))
                                                                                              (@RichMeta.Knot.proof _ _ (@Obj.prod._proof_1 G κ C (X q1) (Y q1)) (@Obj.prod._proof_1 G κ C (X q2) (Y q2))) :)
                                                                  have q26 := @OnKernel.all.{3} I (fun (i j : NSA.Obj.El I) => Knobs.prod (X i).wire (Y i).wire ≍ Knobs.prod (X j).wire (Y j).wire → Zone.prod (X i).num (Y i).num ≍ Zone.prod
                                                                    (X j).num (Y j).num → Zone.prod (X i).den (Y i).den ≍ Zone.prod (X j).den
                                                                    (Y j).den → { wire := Knobs.prod (X i).wire (Y i).wire, num := Zone.prod (X i).num (Y i).num, den := Zone.prod (X i).den (Y i).den, le := q24 (X i)
                                                                                    (Y i) : HX.Obj C } ≍ { wire := Knobs.prod (X j).wire (Y j).wire, num := Zone.prod (X j).num (Y j).num, den := Zone.prod (X j).den (Y j).den, le := q24 (X j)
                                                                                                             (Y j) : HX.Obj C }) q25
                                                                  have q37 := fun (q27 : NSA.Obj.El I) (q28 : NSA.Obj.El I) (q29 : (X q27).wire ≍ (X q28).wire) (q30 : (Y q27).wire ≍ (Y q28).wire) => have q35 := (fun (q31 : q4.Wire)
                                                                    (q32 : q4.Wire) (q33 : q31 = q32) => @Eq.ndrec _ q31 (fun a' => Knobs.prod (X q27).wire q31 ≍ Knobs.prod (X q27).wire a') (@HEq.refl q4.Wire (Knobs.prod
                                                                    (X q27).wire q31)) q32 q33 :); (@Eq.ndrec q4.Wire ((X q27).wire) (fun a' => ∀ (a a'_1 : q4.Wire), a = a'_1 → Knobs.prod (X q27).wire a ≍ Knobs.prod a' a'_1) q35
                                                                                                      ((X q28).wire) (eq_of_heq q29) ((Y q27).wire) ((Y q28).wire) (eq_of_heq q30) :)
                                                                  have q42 := fun (q38 : NSA.Obj.El I) (q39 : NSA.Obj.El I) (q40 : X q38 ≍ X q39) => @Eq.ndrec (HX.Obj C) (X q38) (fun self' => (X q38).wire ≍ self'.wire) (@HEq.refl q4.Wire
                                                                    ((X q38).wire)) (X q39) (eq_of_heq q40)
                                                                  have q43 := RichMeta.Knot.plug (OnKernel.all q42) (@Petit.knotted I _ _ _ X hx)
                                                                  have q48 := fun (q44 : NSA.Obj.El I) (q45 : NSA.Obj.El I) (q46 : Y q44 ≍ Y q45) => @Eq.ndrec (HX.Obj C) (Y q44) (fun self' => (Y q44).wire ≍ self'.wire) (@HEq.refl q4.Wire
                                                                    ((Y q44).wire)) (Y q45) (eq_of_heq q46)
                                                                  have q49 := RichMeta.Knot.plug (OnKernel.all q48) (@Petit.knotted I _ _ _ Y hy)
                                                                  have q50 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q37) q43) q49
                                                                  have q74 := fun (q51 : NSA.Obj.El I) (q52 : NSA.Obj.El I) (q53 : (X q51).wire ≍ (X q52).wire) (q54 : (Y q51).wire ≍ (Y q52).wire) (q55 : (X q51).num ≍ (X q52).num)
                                                                    (q56 : (Y q51).num ≍ (Y q52).num) => have q72 := (fun (q57 : q4.Wire) (q58 : q4.Wire) (q59 : q57 = q58) => have q70 := (fun (q60 : C.Zone (X q51).wire) (q61 : C.Zone
                                                                    (X q51).wire) (q62 : q60 ≍ q61) => have q68 := (fun (q63 : C.Zone q57) (q64 : C.Zone q57) (q65 : q63 ≍ q64) => have q66 := (@HEq.refl (C.Zone (Knobs.prod (X q51).wire q57))
                                                                    (Zone.prod q60 q63) :); (@Eq.ndrec (C.Zone q57) q63 (fun V' => Zone.prod q60 q63 ≍ Zone.prod q60 V') q66 q64 (eq_of_heq q65) :) :); (@Eq.ndrec _ _ (fun U' =>
                                                                    ∀ (V V' : C.Zone q57), V ≍ V' → Zone.prod q60 V ≍ Zone.prod U' V') q68 _ (eq_of_heq q62) :) :); (@Eq.ndrec _ _ (fun B' => ∀ (U U' : C.Zone
                                                                    (X q51).wire), U ≍ U' → ∀ (V : C.Zone q57) (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q70 _ q59 :) :);
                                                                    (@Eq.ndrec q4.Wire ((X q51).wire) (fun A' => ∀ (B B' : q4.Wire), B = B' → ∀ (U : C.Zone (X q51).wire) (U' : C.Zone A'), U ≍ U' → ∀ (V : C.Zone B)
                                                                       (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q72 ((X q52).wire) (eq_of_heq q53) ((Y q51).wire) ((Y q52).wire) (eq_of_heq q54) ((X q51).num)
                                                                       ((X q52).num) q55 ((Y q51).num) ((Y q52).num) q56 :)
                                                                  have q75 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q74) q43) q49
                                                                  have q80 := fun (q76 : NSA.Obj.El I) (q77 : NSA.Obj.El I) (q78 : X q76 ≍ X q77) => @Eq.ndrec (HX.Obj C) (X q76) (fun self' => (X q76).num ≍ self'.num) (@HEq.refl (C.Zone
                                                                    (X q76).wire) ((X q76).num)) (X q77) (eq_of_heq q78)
                                                                  have q81 := RichMeta.Knot.plug (OnKernel.all q80) (@Petit.knotted I _ _ _ X hx)
                                                                  have q86 := fun (q82 : NSA.Obj.El I) (q83 : NSA.Obj.El I) (q84 : Y q82 ≍ Y q83) => @Eq.ndrec (HX.Obj C) (Y q82) (fun self' => (Y q82).num ≍ self'.num) (@HEq.refl (C.Zone
                                                                    (Y q82).wire) ((Y q82).num)) (Y q83) (eq_of_heq q84)
                                                                  have q87 := RichMeta.Knot.plug (OnKernel.all q86) (@Petit.knotted I _ _ _ Y hy)
                                                                  have q88 := RichMeta.Knot.plug (RichMeta.Knot.plug q75 q81) q87
                                                                  have q89 := RichMeta.Knot.plug (RichMeta.Knot.plug q26 q50) q88
                                                                  have q113 := fun (q90 : NSA.Obj.El I) (q91 : NSA.Obj.El I) (q92 : (X q90).wire ≍ (X q91).wire) (q93 : (Y q90).wire ≍ (Y q91).wire) (q94 : (X q90).den ≍ (X q91).den)
                                                                    (q95 : (Y q90).den ≍ (Y q91).den) => have q111 := (fun (q96 : q4.Wire) (q97 : q4.Wire) (q98 : q96 = q97) => have q109 := (fun (q99 : C.Zone (X q90).wire) (q100 : C.Zone
                                                                    (X q90).wire) (q101 : q99 ≍ q100) => have q107 := (fun (q102 : C.Zone q96) (q103 : C.Zone q96) (q104 : q102 ≍ q103) => have q105 := (@HEq.refl (C.Zone (Knobs.prod
                                                                    (X q90).wire q96)) (Zone.prod q99 q102) :); (@Eq.ndrec (C.Zone q96) q102 (fun V' => Zone.prod q99 q102 ≍ Zone.prod q99 V') q105 q103 (eq_of_heq q104) :) :); (@Eq.ndrec _ _
                                                                    (fun U' => ∀ (V V' : C.Zone q96), V ≍ V' → Zone.prod q99 V ≍ Zone.prod U' V') q107 _ (eq_of_heq q101) :) :); (@Eq.ndrec _ _ (fun B' => ∀ (U U' : C.Zone
                                                                    (X q90).wire), U ≍ U' → ∀ (V : C.Zone q96) (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q109 _ q98 :) :);
                                                                    (@Eq.ndrec q4.Wire ((X q90).wire) (fun A' => ∀ (B B' : q4.Wire), B = B' → ∀ (U : C.Zone (X q90).wire) (U' : C.Zone A'), U ≍ U' → ∀ (V : C.Zone B)
                                                                       (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q111 ((X q91).wire) (eq_of_heq q92) ((Y q90).wire) ((Y q91).wire) (eq_of_heq q93) ((X q90).den)
                                                                       ((X q91).den) q94 ((Y q90).den) ((Y q91).den) q95 :)
                                                                  have q114 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q113) q43) q49
                                                                  have q119 := fun (q115 : NSA.Obj.El I) (q116 : NSA.Obj.El I) (q117 : X q115 ≍ X q116) => @Eq.ndrec (HX.Obj C) (X q115) (fun self' => (X q115).den ≍ self'.den) (@HEq.refl
                                                                    (C.Zone (X q115).wire) ((X q115).den)) (X q116) (eq_of_heq q117)
                                                                  have q120 := RichMeta.Knot.plug (OnKernel.all q119) (@Petit.knotted I _ _ _ X hx)
                                                                  have q125 := fun (q121 : NSA.Obj.El I) (q122 : NSA.Obj.El I) (q123 : Y q121 ≍ Y q122) => @Eq.ndrec (HX.Obj C) (Y q121) (fun self' => (Y q121).den ≍ self'.den) (@HEq.refl
                                                                    (C.Zone (Y q121).wire) ((Y q121).den)) (Y q122) (eq_of_heq q123)
                                                                  have q126 := RichMeta.Knot.plug (OnKernel.all q125) (@Petit.knotted I _ _ _ Y hy)
                                                                  have q127 := RichMeta.Knot.plug (RichMeta.Knot.plug q114 q120) q126
                                                                  have q148 := fun (q128 : Probe) => have q146 := (fun (q129 : Probe) (q130 : NSA.Obj.El (Arr q129.obj q128.obj)) (q131 : NSA.Obj.El q129.obj → NSA.Obj.El I)
                                                                    (q132 : Plot q131) => have q133 := (@Knobs.Coherent.legal_prod _ (@Sig.coherent G κ) q129 :); have q134 := (Plot.app (@legal_wire G κ C q129) (Plot.app
                                                                    (Petit.legal hx q129) q132) :); have q135 := (Plot.app (@legal_wire G κ C q129) (Plot.app (Petit.legal hy q129) q132) :); have q136 := (Plot.app (@Obj.legal_mk G κ C q129)
                                                                    (Plot.app (Plot.app q133 q134) q135) :); have q137 := (Plot.app (Plot.app (@Zone.legal_prod G κ C q129) q134) q135 :); have q138 := (Plot.app (@legal_num G κ C q129)
                                                                    (Plot.app (Petit.legal hx q129) q132) :); have q139 := (Plot.app (Plot.app q137 q138) (@Plot.app q129 _ _ _ _ _ _ _ (@legal_num G κ C q129) _ (Plot.app
                                                                    (Petit.legal hy q129) q132)) :); have q140 := (Plot.app (@legal_den G κ C q129) (Plot.app (Petit.legal hx q129) q132) :); have q141 := (Plot.app (Plot.app q137 q140)
                                                                    (@Plot.app q129 _ _ _ _ _ _ _ (@legal_den G κ C q129) _ (Plot.app (Petit.legal hy q129) q132)) :); have q144 := (fun (q142 : NSA.Obj.El q129.obj) =>
                                                                    @Obj.prod._proof_1 G κ C (X (q131 q142)) (Y (q131 q142)) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q136 q139) q141) q144 (@plot_proof q129 _ q144) :) :);
                                                                    (@plot_fun q128 (fun i => NSA.Obj.El I) (fun i x => HX.Obj C) (internalSpace Dyn) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G κ C)
                                                                       (@zoneSpace G κ C))) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i i_1 =>
                                                                       { wire := Knobs.prod (X i_1).wire (Y i_1).wire, num := Zone.prod (X i_1).num (Y i_1).num, den := Zone.prod (X i_1).den (Y i_1).den, le := q24 (X i_1) (Y i_1) }) q146 :)
                                                                  have q149 := Petit.of_knotted (RichMeta.Knot.plug q89 q127) q148
                                                                  have q160 := fun (q150 : NSA.Obj.El I) (q151 : NSA.Obj.El I) (q152 : (X q150).wire ≍ (X q151).wire) (q153 : (Y q150).wire ≍ (Y q151).wire) => have q158 := (fun
                                                                    (q154 : q4.Wire) (q155 : q4.Wire) (q156 : q154 = q155) => @Eq.ndrec q4.Wire q154 (fun B' => Knobs.fst (X q150).wire q154 ≍ Knobs.fst (X q150).wire B')
                                                                    (@HEq.refl _ _) q155 q156 :); (@Eq.ndrec q4.Wire ((X q150).wire) (fun A' => ∀ (B B' : q4.Wire), B = B' → Knobs.fst (X q150).wire B ≍ Knobs.fst A' B') q158 ((X q151).wire)
                                                                                                     (eq_of_heq q152) ((Y q150).wire) ((Y q151).wire) (eq_of_heq q153) :)
                                                                  have q161 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q160) q43) q49
                                                                  have q172 := fun (q162 : Probe) => have q170 := (fun (q163 : Probe) (q164 : NSA.Obj.El (Arr q163.obj q162.obj)) (q165 : NSA.Obj.El q163.obj → NSA.Obj.El I)
                                                                    (q166 : Plot q165) => have q167 := (@Knobs.Coherent.legal_fst _ (@Sig.coherent G κ) q163 :); have q168 := (Plot.app (@legal_wire G κ C q163) (Plot.app
                                                                    (Petit.legal hx q163) q166) :); have q169 := (Plot.app (@legal_wire G κ C q163) (Plot.app (Petit.legal hy q163) q166) :); (Plot.app (Plot.app q167 q168) q169 :) :);
                                                                    (@plot_fun q162 (fun i => NSA.Obj.El I) (fun i x => q4.Arr (Knobs.prod (X x).wire (Y x).wire) (X x).wire) (internalSpace Dyn) (internalSpace Dyn) (fun i =>
                                                                       instLawElInternalSpaceDyn I) (fun i x => q4.arrLaw (Knobs.prod (X x).wire (Y x).wire) (X x).wire) (fun i i_1 => Knobs.fst (X i_1).wire (Y i_1).wire) q170 :)
                                                                  have q174 := fun (q173 : NSA.Obj.El I) => @Descends.fst G κ C (X q173) (Y q173)
                                                                  exact @Descends.rich_push _ _ _ qi1 _ _ _ _ q149 hx hr _ (Petit.of_knotted q161 q172) q174)

theorem rich_range : Richly (fun i => (R i).range) := by unfold range; (set_option backward.isDefEq.respectTransparency false in
                                                                        rename_i qi1
                                                                        let q4 := κ.toKnobs
                                                                        have q24 := @Obj.prod._proof_1 G κ C
                                                                        have q25 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) => let q5 := (Knobs.prod (X q1).wire (Y q1).wire :); fun (q3 : q5 ≍ Knobs.prod (X q2).wire (Y q2).wire)
                                                                          (q6 : Zone.prod (X q1).num (Y q1).num ≍ Zone.prod (X q2).num (Y q2).num) (q7 : Zone.prod (X q1).den (Y q1).den ≍ Zone.prod (X q2).den (Y q2).den) => have q22 := (fun
                                                                          (q8 : C.Zone q5) (q9 : C.Zone q5) (q10 : q8 ≍ q9) => have q20 := (fun (q11 : C.Zone q5) (q12 : C.Zone q5) (q13 : q11 ≍ q12) => have q18 := (fun (q14 : q11 ≤ q8)
                                                                          (q15 : q11 ≤ q8) (q16 : q14 ≍ q15) => @Eq.ndrec _ q14 (fun (le' : q11 ≤ q8) =>
                                                                          { wire := q5, num := q8, den := q11, le := q14 : HX.Obj C } ≍ { wire := q5, num := q8, den := q11, le := le' : HX.Obj C }) (@HEq.refl _ _) q15
                                                                          (@eq_of_heq _ q14 q15 q16) :); (@Eq.ndrec _ _ (fun (den' : C.Zone q5) => ∀ (le : q11 ≤ q8)
                                                                          (le' : den' ≤ q8), le ≍ le' → { wire := q5, num := q8, den := q11, le := le : HX.Obj C } ≍ { wire := q5, num := q8, den := den', le := le' : HX.Obj C }) q18 _
                                                                          (eq_of_heq q13) :) :); (@Eq.ndrec _ _ (fun (num' : C.Zone q5) => ∀ (den den' : C.Zone q5), den ≍ den' → ∀ (le : den ≤ q8)
                                                                          (le' : den' ≤ num'), le ≍ le' → { wire := q5, num := q8, den := den, le := le : HX.Obj C } ≍ { wire := q5, num := num', den := den', le := le' : HX.Obj C }) q20 _
                                                                          (eq_of_heq q10) :) :); (@Eq.ndrec q4.Wire q5 (fun (wire' : q4.Wire) => ∀ (num : C.Zone q5) (num' : C.Zone wire'), num ≍ num' → ∀ (den : C.Zone q5)
                                                                                                    (den' : C.Zone wire'), den ≍ den' → ∀ (le : den ≤ num)
                                                                                                    (le' : den' ≤ num'), le ≍ le' → { wire := q5, num := num, den := den, le := le : HX.Obj C } ≍ { wire := wire', num := num', den := den', le := le' : HX.Obj C }) q22
                                                                                                    (Knobs.prod (X q2).wire (Y q2).wire) (eq_of_heq q3) (Zone.prod (X q1).num (Y q1).num) (Zone.prod (X q2).num (Y q2).num) q6 (Zone.prod
                                                                                                    (X q1).den (Y q1).den) (Zone.prod (X q2).den (Y q2).den) q7 (@Obj.prod._proof_1 G κ C (X q1) (Y q1)) (@Obj.prod._proof_1 G κ C (X q2)
                                                                                                    (Y q2)) (@RichMeta.Knot.proof _ _ (@Obj.prod._proof_1 G κ C (X q1) (Y q1)) (@Obj.prod._proof_1 G κ C (X q2) (Y q2))) :)
                                                                        have q26 := @OnKernel.all.{3} I (fun (i j : NSA.Obj.El I) => Knobs.prod (X i).wire (Y i).wire ≍ Knobs.prod (X j).wire (Y j).wire → Zone.prod (X i).num
                                                                          (Y i).num ≍ Zone.prod (X j).num (Y j).num → Zone.prod (X i).den (Y i).den ≍ Zone.prod (X j).den
                                                                          (Y j).den → { wire := Knobs.prod (X i).wire (Y i).wire, num := Zone.prod (X i).num (Y i).num, den := Zone.prod (X i).den (Y i).den, le := q24 (X i)
                                                                                          (Y i) : HX.Obj C } ≍ { wire := Knobs.prod (X j).wire (Y j).wire, num := Zone.prod (X j).num (Y j).num, den := Zone.prod (X j).den (Y j).den, le := q24
                                                                                                                   (X j) (Y j) : HX.Obj C }) q25
                                                                        have q37 := fun (q27 : NSA.Obj.El I) (q28 : NSA.Obj.El I) (q29 : (X q27).wire ≍ (X q28).wire) (q30 : (Y q27).wire ≍ (Y q28).wire) => have q35 := (fun (q31 : q4.Wire)
                                                                          (q32 : q4.Wire) (q33 : q31 = q32) => @Eq.ndrec _ q31 (fun a' => Knobs.prod (X q27).wire q31 ≍ Knobs.prod (X q27).wire a') (@HEq.refl q4.Wire (Knobs.prod
                                                                          (X q27).wire q31)) q32 q33 :); (@Eq.ndrec q4.Wire ((X q27).wire) (fun a' => ∀ (a a'_1 : q4.Wire), a = a'_1 → Knobs.prod (X q27).wire a ≍ Knobs.prod a' a'_1) q35
                                                                                                            ((X q28).wire) (eq_of_heq q29) ((Y q27).wire) ((Y q28).wire) (eq_of_heq q30) :)
                                                                        have q42 := fun (q38 : NSA.Obj.El I) (q39 : NSA.Obj.El I) (q40 : X q38 ≍ X q39) => @Eq.ndrec (HX.Obj C) (X q38) (fun self' => (X q38).wire ≍ self'.wire)
                                                                          (@HEq.refl q4.Wire ((X q38).wire)) (X q39) (eq_of_heq q40)
                                                                        have q43 := RichMeta.Knot.plug (OnKernel.all q42) (@Petit.knotted I _ _ _ X hx)
                                                                        have q48 := fun (q44 : NSA.Obj.El I) (q45 : NSA.Obj.El I) (q46 : Y q44 ≍ Y q45) => @Eq.ndrec (HX.Obj C) (Y q44) (fun self' => (Y q44).wire ≍ self'.wire)
                                                                          (@HEq.refl q4.Wire ((Y q44).wire)) (Y q45) (eq_of_heq q46)
                                                                        have q49 := RichMeta.Knot.plug (OnKernel.all q48) (@Petit.knotted I _ _ _ Y hy)
                                                                        have q50 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q37) q43) q49
                                                                        have q74 := fun (q51 : NSA.Obj.El I) (q52 : NSA.Obj.El I) (q53 : (X q51).wire ≍ (X q52).wire) (q54 : (Y q51).wire ≍ (Y q52).wire) (q55 : (X q51).num ≍ (X q52).num)
                                                                          (q56 : (Y q51).num ≍ (Y q52).num) => have q72 := (fun (q57 : q4.Wire) (q58 : q4.Wire) (q59 : q57 = q58) => have q70 := (fun (q60 : C.Zone (X q51).wire) (q61 : C.Zone
                                                                          (X q51).wire) (q62 : q60 ≍ q61) => have q68 := (fun (q63 : C.Zone q57) (q64 : C.Zone q57) (q65 : q63 ≍ q64) => have q66 := (@HEq.refl (C.Zone (Knobs.prod
                                                                          (X q51).wire q57)) (Zone.prod q60 q63) :); (@Eq.ndrec (C.Zone q57) q63 (fun V' => Zone.prod q60 q63 ≍ Zone.prod q60 V') q66 q64 (eq_of_heq q65) :) :); (@Eq.ndrec _ _
                                                                          (fun U' => ∀ (V V' : C.Zone q57), V ≍ V' → Zone.prod q60 V ≍ Zone.prod U' V') q68 _ (eq_of_heq q62) :) :); (@Eq.ndrec _ _ (fun B' => ∀ (U U' : C.Zone
                                                                          (X q51).wire), U ≍ U' → ∀ (V : C.Zone q57) (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q70 _ q59 :) :);
                                                                          (@Eq.ndrec q4.Wire ((X q51).wire) (fun A' => ∀ (B B' : q4.Wire), B = B' → ∀ (U : C.Zone (X q51).wire) (U' : C.Zone A'), U ≍ U' → ∀ (V : C.Zone B)
                                                                             (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q72 ((X q52).wire) (eq_of_heq q53) ((Y q51).wire) ((Y q52).wire) (eq_of_heq q54) ((X q51).num)
                                                                             ((X q52).num) q55 ((Y q51).num) ((Y q52).num) q56 :)
                                                                        have q75 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q74) q43) q49
                                                                        have q80 := fun (q76 : NSA.Obj.El I) (q77 : NSA.Obj.El I) (q78 : X q76 ≍ X q77) => @Eq.ndrec (HX.Obj C) (X q76) (fun self' => (X q76).num ≍ self'.num) (@HEq.refl
                                                                          (C.Zone (X q76).wire) ((X q76).num)) (X q77) (eq_of_heq q78)
                                                                        have q81 := RichMeta.Knot.plug (OnKernel.all q80) (@Petit.knotted I _ _ _ X hx)
                                                                        have q86 := fun (q82 : NSA.Obj.El I) (q83 : NSA.Obj.El I) (q84 : Y q82 ≍ Y q83) => @Eq.ndrec (HX.Obj C) (Y q82) (fun self' => (Y q82).num ≍ self'.num) (@HEq.refl
                                                                          (C.Zone (Y q82).wire) ((Y q82).num)) (Y q83) (eq_of_heq q84)
                                                                        have q87 := RichMeta.Knot.plug (OnKernel.all q86) (@Petit.knotted I _ _ _ Y hy)
                                                                        have q88 := RichMeta.Knot.plug (RichMeta.Knot.plug q75 q81) q87
                                                                        have q89 := RichMeta.Knot.plug (RichMeta.Knot.plug q26 q50) q88
                                                                        have q113 := fun (q90 : NSA.Obj.El I) (q91 : NSA.Obj.El I) (q92 : (X q90).wire ≍ (X q91).wire) (q93 : (Y q90).wire ≍ (Y q91).wire) (q94 : (X q90).den ≍ (X q91).den)
                                                                          (q95 : (Y q90).den ≍ (Y q91).den) => have q111 := (fun (q96 : q4.Wire) (q97 : q4.Wire) (q98 : q96 = q97) => have q109 := (fun (q99 : C.Zone (X q90).wire)
                                                                          (q100 : C.Zone (X q90).wire) (q101 : q99 ≍ q100) => have q107 := (fun (q102 : C.Zone q96) (q103 : C.Zone q96) (q104 : q102 ≍ q103) => have q105 := (@HEq.refl (C.Zone
                                                                          (Knobs.prod (X q90).wire q96)) (Zone.prod q99 q102) :); (@Eq.ndrec (C.Zone q96) q102 (fun V' => Zone.prod q99 q102 ≍ Zone.prod q99 V') q105 q103
                                                                          (eq_of_heq q104) :) :); (@Eq.ndrec _ _ (fun U' => ∀ (V V' : C.Zone q96), V ≍ V' → Zone.prod q99 V ≍ Zone.prod U' V') q107 _ (eq_of_heq q101) :) :); (@Eq.ndrec _ _
                                                                          (fun B' => ∀ (U U' : C.Zone (X q90).wire), U ≍ U' → ∀ (V : C.Zone q96) (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q109 _ q98 :) :);
                                                                          (@Eq.ndrec q4.Wire ((X q90).wire) (fun A' => ∀ (B B' : q4.Wire), B = B' → ∀ (U : C.Zone (X q90).wire) (U' : C.Zone A'), U ≍ U' → ∀ (V : C.Zone B)
                                                                             (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q111 ((X q91).wire) (eq_of_heq q92) ((Y q90).wire) ((Y q91).wire) (eq_of_heq q93) ((X q90).den)
                                                                             ((X q91).den) q94 ((Y q90).den) ((Y q91).den) q95 :)
                                                                        have q114 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q113) q43) q49
                                                                        have q119 := fun (q115 : NSA.Obj.El I) (q116 : NSA.Obj.El I) (q117 : X q115 ≍ X q116) => @Eq.ndrec (HX.Obj C) (X q115) (fun self' => (X q115).den ≍ self'.den)
                                                                          (@HEq.refl (C.Zone (X q115).wire) ((X q115).den)) (X q116) (eq_of_heq q117)
                                                                        have q120 := RichMeta.Knot.plug (OnKernel.all q119) (@Petit.knotted I _ _ _ X hx)
                                                                        have q125 := fun (q121 : NSA.Obj.El I) (q122 : NSA.Obj.El I) (q123 : Y q121 ≍ Y q122) => @Eq.ndrec (HX.Obj C) (Y q121) (fun self' => (Y q121).den ≍ self'.den)
                                                                          (@HEq.refl (C.Zone (Y q121).wire) ((Y q121).den)) (Y q122) (eq_of_heq q123)
                                                                        have q126 := RichMeta.Knot.plug (OnKernel.all q125) (@Petit.knotted I _ _ _ Y hy)
                                                                        have q127 := RichMeta.Knot.plug (RichMeta.Knot.plug q114 q120) q126
                                                                        have q148 := fun (q128 : Probe) => have q146 := (fun (q129 : Probe) (q130 : NSA.Obj.El (Arr q129.obj q128.obj)) (q131 : NSA.Obj.El q129.obj → NSA.Obj.El I)
                                                                          (q132 : Plot q131) => have q133 := (@Knobs.Coherent.legal_prod _ (@Sig.coherent G κ) q129 :); have q134 := (Plot.app (@legal_wire G κ C q129) (Plot.app
                                                                          (Petit.legal hx q129) q132) :); have q135 := (Plot.app (@legal_wire G κ C q129) (Plot.app (Petit.legal hy q129) q132) :); have q136 := (Plot.app
                                                                          (@Obj.legal_mk G κ C q129) (Plot.app (Plot.app q133 q134) q135) :); have q137 := (Plot.app (Plot.app (@Zone.legal_prod G κ C q129) q134) q135 :);
                                                                          have q138 := (Plot.app (@legal_num G κ C q129) (Plot.app (Petit.legal hx q129) q132) :); have q139 := (Plot.app (Plot.app q137 q138) (@Plot.app q129 _ _ _ _ _ _ _
                                                                          (@legal_num G κ C q129) _ (Plot.app (Petit.legal hy q129) q132)) :); have q140 := (Plot.app (@legal_den G κ C q129) (Plot.app (Petit.legal hx q129) q132) :);
                                                                          have q141 := (Plot.app (Plot.app q137 q140) (@Plot.app q129 _ _ _ _ _ _ _ (@legal_den G κ C q129) _ (Plot.app (Petit.legal hy q129) q132)) :); have q144 := (fun
                                                                          (q142 : NSA.Obj.El q129.obj) => @Obj.prod._proof_1 G κ C (X (q131 q142)) (Y (q131 q142)) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q136 q139) q141) q144
                                                                          (@plot_proof q129 _ q144) :) :); (@plot_fun q128 (fun i => NSA.Obj.El I) (fun i x => HX.Obj C) (internalSpace Dyn) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1})
                                                                                                              (Space.prod.{2, 2} (@zoneSpace G κ C) (@zoneSpace G κ C))) (fun i => instLawElInternalSpaceDyn I) (fun i x =>
                                                                                                              instLawProdInternalSpaceDynZoneSpace) (fun i i_1 =>
                                                                                                              { wire := Knobs.prod (X i_1).wire (Y i_1).wire, num := Zone.prod (X i_1).num (Y i_1).num, den := Zone.prod (X i_1).den
                                                                                                                  (Y i_1).den, le := q24 (X i_1) (Y i_1) }) q146 :)
                                                                        have q149 := Petit.of_knotted (RichMeta.Knot.plug q89 q127) q148
                                                                        have q160 := fun (q150 : NSA.Obj.El I) (q151 : NSA.Obj.El I) (q152 : (X q150).wire ≍ (X q151).wire) (q153 : (Y q150).wire ≍ (Y q151).wire) => have q158 := (fun
                                                                          (q154 : q4.Wire) (q155 : q4.Wire) (q156 : q154 = q155) => @Eq.ndrec q4.Wire q154 (fun B' => Knobs.snd (X q150).wire q154 ≍ Knobs.snd (X q150).wire B')
                                                                          (@HEq.refl _ _) q155 q156 :); (@Eq.ndrec q4.Wire ((X q150).wire) (fun A' => ∀ (B B' : q4.Wire), B = B' → Knobs.snd (X q150).wire B ≍ Knobs.snd A' B') q158
                                                                                                           ((X q151).wire) (eq_of_heq q152) ((Y q150).wire) ((Y q151).wire) (eq_of_heq q153) :)
                                                                        have q161 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q160) q43) q49
                                                                        have q172 := fun (q162 : Probe) => have q170 := (fun (q163 : Probe) (q164 : NSA.Obj.El (Arr q163.obj q162.obj)) (q165 : NSA.Obj.El q163.obj → NSA.Obj.El I)
                                                                          (q166 : Plot q165) => have q167 := (@Knobs.Coherent.legal_snd _ (@Sig.coherent G κ) q163 :); have q168 := (Plot.app (@legal_wire G κ C q163) (Plot.app
                                                                          (Petit.legal hx q163) q166) :); have q169 := (Plot.app (@legal_wire G κ C q163) (Plot.app (Petit.legal hy q163) q166) :); (Plot.app (Plot.app q167 q168) q169 :) :);
                                                                          (@plot_fun q162 (fun i => NSA.Obj.El I) (fun i x => q4.Arr (Knobs.prod (X x).wire (Y x).wire) (Y x).wire) (internalSpace Dyn) (internalSpace Dyn) (fun i =>
                                                                             instLawElInternalSpaceDyn I) (fun i x => q4.arrLaw (Knobs.prod (X x).wire (Y x).wire) (Y x).wire) (fun i i_1 => Knobs.snd (X i_1).wire (Y i_1).wire) q170 :)
                                                                        have q174 := fun (q173 : NSA.Obj.El I) => @Descends.snd G κ C (X q173) (Y q173)
                                                                        exact @Descends.rich_push _ _ _ qi1 _ _ _ _ q149 hy hr _ (Petit.of_knotted q161 q172) q174)

theorem rich_inv : Richly (fun i => (R i).inv) := by unfold inv; (set_option backward.isDefEq.respectTransparency false in
                                                                  rename_i qi1
                                                                  let q4 := κ.toKnobs
                                                                  have q24 := @Obj.prod._proof_1 G κ C
                                                                  have q25 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) => let q5 := (Knobs.prod (Y q1).wire (X q1).wire :); fun (q3 : q5 ≍ Knobs.prod (Y q2).wire (X q2).wire)
                                                                    (q6 : Zone.prod (Y q1).num (X q1).num ≍ Zone.prod (Y q2).num (X q2).num) (q7 : Zone.prod (Y q1).den (X q1).den ≍ Zone.prod (Y q2).den (X q2).den) => have q22 := (fun
                                                                    (q8 : C.Zone q5) (q9 : C.Zone q5) (q10 : q8 ≍ q9) => have q20 := (fun (q11 : C.Zone q5) (q12 : C.Zone q5) (q13 : q11 ≍ q12) => have q18 := (fun (q14 : q11 ≤ q8)
                                                                    (q15 : q11 ≤ q8) (q16 : q14 ≍ q15) => @Eq.ndrec _ q14 (fun (le' : q11 ≤ q8) =>
                                                                    { wire := q5, num := q8, den := q11, le := q14 : HX.Obj C } ≍ { wire := q5, num := q8, den := q11, le := le' : HX.Obj C }) (@HEq.refl _ _) q15
                                                                    (@eq_of_heq _ q14 q15 q16) :); (@Eq.ndrec _ _ (fun (den' : C.Zone q5) => ∀ (le : q11 ≤ q8)
                                                                    (le' : den' ≤ q8), le ≍ le' → { wire := q5, num := q8, den := q11, le := le : HX.Obj C } ≍ { wire := q5, num := q8, den := den', le := le' : HX.Obj C }) q18 _
                                                                    (eq_of_heq q13) :) :); (@Eq.ndrec _ _ (fun (num' : C.Zone q5) => ∀ (den den' : C.Zone q5), den ≍ den' → ∀ (le : den ≤ q8)
                                                                    (le' : den' ≤ num'), le ≍ le' → { wire := q5, num := q8, den := den, le := le : HX.Obj C } ≍ { wire := q5, num := num', den := den', le := le' : HX.Obj C }) q20 _
                                                                    (eq_of_heq q10) :) :); (@Eq.ndrec q4.Wire q5 (fun (wire' : q4.Wire) => ∀ (num : C.Zone q5) (num' : C.Zone wire'), num ≍ num' → ∀ (den : C.Zone q5)
                                                                                              (den' : C.Zone wire'), den ≍ den' → ∀ (le : den ≤ num)
                                                                                              (le' : den' ≤ num'), le ≍ le' → { wire := q5, num := num, den := den, le := le : HX.Obj C } ≍ { wire := wire', num := num', den := den', le := le' : HX.Obj C }) q22
                                                                                              (Knobs.prod (Y q2).wire (X q2).wire) (eq_of_heq q3) (Zone.prod (Y q1).num (X q1).num) (Zone.prod (Y q2).num (X q2).num) q6 (Zone.prod (Y q1).den
                                                                                              (X q1).den) (Zone.prod (Y q2).den (X q2).den) q7 (@Obj.prod._proof_1 G κ C (Y q1) (X q1)) (@Obj.prod._proof_1 G κ C (Y q2) (X q2))
                                                                                              (@RichMeta.Knot.proof _ _ (@Obj.prod._proof_1 G κ C (Y q1) (X q1)) (@Obj.prod._proof_1 G κ C (Y q2) (X q2))) :)
                                                                  have q26 := @OnKernel.all.{3} I (fun (i j : NSA.Obj.El I) => Knobs.prod (Y i).wire (X i).wire ≍ Knobs.prod (Y j).wire (X j).wire → Zone.prod (Y i).num (X i).num ≍ Zone.prod
                                                                    (Y j).num (X j).num → Zone.prod (Y i).den (X i).den ≍ Zone.prod (Y j).den
                                                                    (X j).den → { wire := Knobs.prod (Y i).wire (X i).wire, num := Zone.prod (Y i).num (X i).num, den := Zone.prod (Y i).den (X i).den, le := q24 (Y i)
                                                                                    (X i) : HX.Obj C } ≍ { wire := Knobs.prod (Y j).wire (X j).wire, num := Zone.prod (Y j).num (X j).num, den := Zone.prod (Y j).den (X j).den, le := q24 (Y j)
                                                                                                             (X j) : HX.Obj C }) q25
                                                                  have q37 := fun (q27 : NSA.Obj.El I) (q28 : NSA.Obj.El I) (q29 : (Y q27).wire ≍ (Y q28).wire) (q30 : (X q27).wire ≍ (X q28).wire) => have q35 := (fun (q31 : q4.Wire)
                                                                    (q32 : q4.Wire) (q33 : q31 = q32) => @Eq.ndrec _ q31 (fun a' => Knobs.prod (Y q27).wire q31 ≍ Knobs.prod (Y q27).wire a') (@HEq.refl q4.Wire (Knobs.prod
                                                                    (Y q27).wire q31)) q32 q33 :); (@Eq.ndrec q4.Wire ((Y q27).wire) (fun a' => ∀ (a a'_1 : q4.Wire), a = a'_1 → Knobs.prod (Y q27).wire a ≍ Knobs.prod a' a'_1) q35
                                                                                                      ((Y q28).wire) (eq_of_heq q29) ((X q27).wire) ((X q28).wire) (eq_of_heq q30) :)
                                                                  have q42 := fun (q38 : NSA.Obj.El I) (q39 : NSA.Obj.El I) (q40 : Y q38 ≍ Y q39) => @Eq.ndrec (HX.Obj C) (Y q38) (fun self' => (Y q38).wire ≍ self'.wire) (@HEq.refl q4.Wire
                                                                    ((Y q38).wire)) (Y q39) (eq_of_heq q40)
                                                                  have q43 := RichMeta.Knot.plug (OnKernel.all q42) (@Petit.knotted I _ _ _ Y hy)
                                                                  have q48 := fun (q44 : NSA.Obj.El I) (q45 : NSA.Obj.El I) (q46 : X q44 ≍ X q45) => @Eq.ndrec (HX.Obj C) (X q44) (fun self' => (X q44).wire ≍ self'.wire) (@HEq.refl q4.Wire
                                                                    ((X q44).wire)) (X q45) (eq_of_heq q46)
                                                                  have q49 := RichMeta.Knot.plug (OnKernel.all q48) (@Petit.knotted I _ _ _ X hx)
                                                                  have q50 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q37) q43) q49
                                                                  have q74 := fun (q51 : NSA.Obj.El I) (q52 : NSA.Obj.El I) (q53 : (Y q51).wire ≍ (Y q52).wire) (q54 : (X q51).wire ≍ (X q52).wire) (q55 : (Y q51).num ≍ (Y q52).num)
                                                                    (q56 : (X q51).num ≍ (X q52).num) => have q72 := (fun (q57 : q4.Wire) (q58 : q4.Wire) (q59 : q57 = q58) => have q70 := (fun (q60 : C.Zone (Y q51).wire) (q61 : C.Zone
                                                                    (Y q51).wire) (q62 : q60 ≍ q61) => have q68 := (fun (q63 : C.Zone q57) (q64 : C.Zone q57) (q65 : q63 ≍ q64) => have q66 := (@HEq.refl (C.Zone (Knobs.prod (Y q51).wire q57))
                                                                    (Zone.prod q60 q63) :); (@Eq.ndrec (C.Zone q57) q63 (fun V' => Zone.prod q60 q63 ≍ Zone.prod q60 V') q66 q64 (eq_of_heq q65) :) :); (@Eq.ndrec _ _ (fun U' =>
                                                                    ∀ (V V' : C.Zone q57), V ≍ V' → Zone.prod q60 V ≍ Zone.prod U' V') q68 _ (eq_of_heq q62) :) :); (@Eq.ndrec _ _ (fun B' => ∀ (U U' : C.Zone
                                                                    (Y q51).wire), U ≍ U' → ∀ (V : C.Zone q57) (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q70 _ q59 :) :);
                                                                    (@Eq.ndrec q4.Wire ((Y q51).wire) (fun A' => ∀ (B B' : q4.Wire), B = B' → ∀ (U : C.Zone (Y q51).wire) (U' : C.Zone A'), U ≍ U' → ∀ (V : C.Zone B)
                                                                       (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q72 ((Y q52).wire) (eq_of_heq q53) ((X q51).wire) ((X q52).wire) (eq_of_heq q54) ((Y q51).num)
                                                                       ((Y q52).num) q55 ((X q51).num) ((X q52).num) q56 :)
                                                                  have q75 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q74) q43) q49
                                                                  have q80 := fun (q76 : NSA.Obj.El I) (q77 : NSA.Obj.El I) (q78 : Y q76 ≍ Y q77) => @Eq.ndrec (HX.Obj C) (Y q76) (fun self' => (Y q76).num ≍ self'.num) (@HEq.refl (C.Zone
                                                                    (Y q76).wire) ((Y q76).num)) (Y q77) (eq_of_heq q78)
                                                                  have q81 := RichMeta.Knot.plug (OnKernel.all q80) (@Petit.knotted I _ _ _ Y hy)
                                                                  have q86 := fun (q82 : NSA.Obj.El I) (q83 : NSA.Obj.El I) (q84 : X q82 ≍ X q83) => @Eq.ndrec (HX.Obj C) (X q82) (fun self' => (X q82).num ≍ self'.num) (@HEq.refl (C.Zone
                                                                    (X q82).wire) ((X q82).num)) (X q83) (eq_of_heq q84)
                                                                  have q87 := RichMeta.Knot.plug (OnKernel.all q86) (@Petit.knotted I _ _ _ X hx)
                                                                  have q88 := RichMeta.Knot.plug (RichMeta.Knot.plug q75 q81) q87
                                                                  have q89 := RichMeta.Knot.plug (RichMeta.Knot.plug q26 q50) q88
                                                                  have q113 := fun (q90 : NSA.Obj.El I) (q91 : NSA.Obj.El I) (q92 : (Y q90).wire ≍ (Y q91).wire) (q93 : (X q90).wire ≍ (X q91).wire) (q94 : (Y q90).den ≍ (Y q91).den)
                                                                    (q95 : (X q90).den ≍ (X q91).den) => have q111 := (fun (q96 : q4.Wire) (q97 : q4.Wire) (q98 : q96 = q97) => have q109 := (fun (q99 : C.Zone (Y q90).wire) (q100 : C.Zone
                                                                    (Y q90).wire) (q101 : q99 ≍ q100) => have q107 := (fun (q102 : C.Zone q96) (q103 : C.Zone q96) (q104 : q102 ≍ q103) => have q105 := (@HEq.refl (C.Zone (Knobs.prod
                                                                    (Y q90).wire q96)) (Zone.prod q99 q102) :); (@Eq.ndrec (C.Zone q96) q102 (fun V' => Zone.prod q99 q102 ≍ Zone.prod q99 V') q105 q103 (eq_of_heq q104) :) :); (@Eq.ndrec _ _
                                                                    (fun U' => ∀ (V V' : C.Zone q96), V ≍ V' → Zone.prod q99 V ≍ Zone.prod U' V') q107 _ (eq_of_heq q101) :) :); (@Eq.ndrec _ _ (fun B' => ∀ (U U' : C.Zone
                                                                    (Y q90).wire), U ≍ U' → ∀ (V : C.Zone q96) (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q109 _ q98 :) :);
                                                                    (@Eq.ndrec q4.Wire ((Y q90).wire) (fun A' => ∀ (B B' : q4.Wire), B = B' → ∀ (U : C.Zone (Y q90).wire) (U' : C.Zone A'), U ≍ U' → ∀ (V : C.Zone B)
                                                                       (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q111 ((Y q91).wire) (eq_of_heq q92) ((X q90).wire) ((X q91).wire) (eq_of_heq q93) ((Y q90).den)
                                                                       ((Y q91).den) q94 ((X q90).den) ((X q91).den) q95 :)
                                                                  have q114 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q113) q43) q49
                                                                  have q119 := fun (q115 : NSA.Obj.El I) (q116 : NSA.Obj.El I) (q117 : Y q115 ≍ Y q116) => @Eq.ndrec (HX.Obj C) (Y q115) (fun self' => (Y q115).den ≍ self'.den) (@HEq.refl
                                                                    (C.Zone (Y q115).wire) ((Y q115).den)) (Y q116) (eq_of_heq q117)
                                                                  have q120 := RichMeta.Knot.plug (OnKernel.all q119) (@Petit.knotted I _ _ _ Y hy)
                                                                  have q125 := fun (q121 : NSA.Obj.El I) (q122 : NSA.Obj.El I) (q123 : X q121 ≍ X q122) => @Eq.ndrec (HX.Obj C) (X q121) (fun self' => (X q121).den ≍ self'.den) (@HEq.refl
                                                                    (C.Zone (X q121).wire) ((X q121).den)) (X q122) (eq_of_heq q123)
                                                                  have q126 := RichMeta.Knot.plug (OnKernel.all q125) (@Petit.knotted I _ _ _ X hx)
                                                                  have q127 := RichMeta.Knot.plug (RichMeta.Knot.plug q114 q120) q126
                                                                  let q147 := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)
                                                                  have q149 := fun (q128 : Probe) => have q146 := (fun (q129 : Probe) (q130 : NSA.Obj.El (Arr q129.obj q128.obj)) (q131 : NSA.Obj.El q129.obj → NSA.Obj.El I)
                                                                    (q132 : Plot q131) => have q133 := (@Knobs.Coherent.legal_prod _ (@Sig.coherent G κ) q129 :); have q134 := (Plot.app (@legal_wire G κ C q129) (Plot.app
                                                                    (Petit.legal hy q129) q132) :); have q135 := (Plot.app (@legal_wire G κ C q129) (Plot.app (Petit.legal hx q129) q132) :); have q136 := (Plot.app (@Obj.legal_mk G κ C q129)
                                                                    (Plot.app (Plot.app q133 q134) q135) :); have q137 := (Plot.app (Plot.app (@Zone.legal_prod G κ C q129) q134) q135 :); have q138 := (Plot.app (@legal_num G κ C q129)
                                                                    (Plot.app (Petit.legal hy q129) q132) :); have q139 := (Plot.app (Plot.app q137 q138) (@Plot.app q129 _ _ _ _ _ _ _ (@legal_num G κ C q129) _ (Plot.app
                                                                    (Petit.legal hx q129) q132)) :); have q140 := (Plot.app (@legal_den G κ C q129) (Plot.app (Petit.legal hy q129) q132) :); have q141 := (Plot.app (Plot.app q137 q140)
                                                                    (@Plot.app q129 _ _ _ _ _ _ _ (@legal_den G κ C q129) _ (Plot.app (Petit.legal hx q129) q132)) :); have q144 := (fun (q142 : NSA.Obj.El q129.obj) =>
                                                                    @Obj.prod._proof_1 G κ C (Y (q131 q142)) (X (q131 q142)) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q136 q139) q141) q144 (@plot_proof q129 _ q144) :) :);
                                                                    (@plot_fun q128 (fun i => NSA.Obj.El I) (fun i x => HX.Obj C) (internalSpace Dyn) q147 (fun i => instLawElInternalSpaceDyn I) (fun i x =>
                                                                       instLawProdInternalSpaceDynZoneSpace) (fun i i_1 => { wire := Knobs.prod (Y i_1).wire (X i_1).wire, num := Zone.prod (Y i_1).num (X i_1).num, den := Zone.prod
                                                                                                                               (Y i_1).den (X i_1).den, le := q24 (Y i_1) (X i_1) }) q146 :)
                                                                  have q150 := Petit.of_knotted (RichMeta.Knot.plug q89 q127) q149
                                                                  have q173 := fun (q151 : NSA.Obj.El I) (q152 : NSA.Obj.El I) => let q154 := (Knobs.prod (X q151).wire (Y q151).wire :); fun (q153 : q154 ≍ Knobs.prod (X q152).wire
                                                                    (Y q152).wire) (q155 : Zone.prod (X q151).num (Y q151).num ≍ Zone.prod (X q152).num (Y q152).num) (q156 : Zone.prod (X q151).den (Y q151).den ≍ Zone.prod (X q152).den
                                                                    (Y q152).den) => have q171 := (fun (q157 : C.Zone q154) (q158 : C.Zone q154) (q159 : q157 ≍ q158) => have q169 := (fun (q160 : C.Zone q154) (q161 : C.Zone q154)
                                                                    (q162 : q160 ≍ q161) => have q167 := (fun (q163 : q160 ≤ q157) (q164 : q160 ≤ q157) (q165 : q163 ≍ q164) => @Eq.ndrec _ q163 (fun (le' : q160 ≤ q157) =>
                                                                    { wire := q154, num := q157, den := q160, le := q163 : HX.Obj C } ≍ { wire := q154, num := q157, den := q160, le := le' : HX.Obj C }) (@HEq.refl _ _) q164
                                                                    (@eq_of_heq _ q163 q164 q165) :); (@Eq.ndrec _ _ (fun (den' : C.Zone q154) => ∀ (le : q160 ≤ q157)
                                                                    (le' : den' ≤ q157), le ≍ le' → { wire := q154, num := q157, den := q160, le := le : HX.Obj C } ≍ { wire := q154, num := q157, den := den', le := le' : HX.Obj C }) q167 _
                                                                    (eq_of_heq q162) :) :); (@Eq.ndrec _ _ (fun (num' : C.Zone q154) => ∀ (den den' : C.Zone q154), den ≍ den' → ∀ (le : den ≤ q157)
                                                                    (le' : den' ≤ num'), le ≍ le' → { wire := q154, num := q157, den := den, le := le : HX.Obj C } ≍ { wire := q154, num := num', den := den', le := le' : HX.Obj C }) q169 _
                                                                    (eq_of_heq q159) :) :); (@Eq.ndrec q4.Wire q154 (fun (wire' : q4.Wire) => ∀ (num : C.Zone q154) (num' : C.Zone wire'), num ≍ num' → ∀ (den : C.Zone q154)
                                                                                               (den' : C.Zone wire'), den ≍ den' → ∀ (le : den ≤ num)
                                                                                               (le' : den' ≤ num'), le ≍ le' → { wire := q154, num := num, den := den, le := le : HX.Obj C } ≍ { wire := wire', num := num', den := den', le := le' : HX.Obj C }) q171
                                                                                               (Knobs.prod (X q152).wire (Y q152).wire) (eq_of_heq q153) (Zone.prod (X q151).num (Y q151).num) (Zone.prod (X q152).num (Y q152).num) q155
                                                                                               (Zone.prod (X q151).den (Y q151).den) (Zone.prod (X q152).den (Y q152).den) q156 (@Obj.prod._proof_1 G κ C (X q151) (Y q151))
                                                                                               (@Obj.prod._proof_1 G κ C (X q152) (Y q152)) (@RichMeta.Knot.proof _ _ (@Obj.prod._proof_1 G κ C (X q151) (Y q151)) (@Obj.prod._proof_1 G κ C
                                                                    (X q152) (Y q152))) :)
                                                                  have q174 := @OnKernel.all.{3} I (fun (i j : NSA.Obj.El I) => Knobs.prod (X i).wire (Y i).wire ≍ Knobs.prod (X j).wire (Y j).wire → Zone.prod (X i).num (Y i).num ≍ Zone.prod
                                                                    (X j).num (Y j).num → Zone.prod (X i).den (Y i).den ≍ Zone.prod (X j).den
                                                                    (Y j).den → { wire := Knobs.prod (X i).wire (Y i).wire, num := Zone.prod (X i).num (Y i).num, den := Zone.prod (X i).den (Y i).den, le := q24 (X i)
                                                                                    (Y i) : HX.Obj C } ≍ { wire := Knobs.prod (X j).wire (Y j).wire, num := Zone.prod (X j).num (Y j).num, den := Zone.prod (X j).den (Y j).den, le := q24 (X j)
                                                                                                             (Y j) : HX.Obj C }) q173
                                                                  have q186 := fun (q175 : NSA.Obj.El I) (q176 : NSA.Obj.El I) (q177 : (X q175).wire ≍ (X q176).wire) (q178 : (Y q175).wire ≍ (Y q176).wire) => have q184 := (fun
                                                                    (q179 : q4.Wire) (q180 : q4.Wire) (q181 : q179 = q180) => have q182 := (@HEq.refl q4.Wire (Knobs.prod (X q175).wire q179) :); (@Eq.ndrec _ q179 (fun a' => Knobs.prod
                                                                    (X q175).wire q179 ≍ Knobs.prod (X q175).wire a') q182 q180 q181 :) :);
                                                                    (@Eq.ndrec q4.Wire ((X q175).wire) (fun a' => ∀ (a a'_1 : q4.Wire), a = a'_1 → Knobs.prod (X q175).wire a ≍ Knobs.prod a' a'_1) q184 ((X q176).wire) (eq_of_heq q177)
                                                                       ((Y q175).wire) ((Y q176).wire) (eq_of_heq q178) :)
                                                                  have q187 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q186) q49) q43
                                                                  have q211 := fun (q188 : NSA.Obj.El I) (q189 : NSA.Obj.El I) (q190 : (X q188).wire ≍ (X q189).wire) (q191 : (Y q188).wire ≍ (Y q189).wire)
                                                                    (q192 : (X q188).num ≍ (X q189).num) (q193 : (Y q188).num ≍ (Y q189).num) => have q209 := (fun (q194 : q4.Wire) (q195 : q4.Wire) (q196 : q194 = q195) => have q207 := (fun
                                                                    (q197 : C.Zone (X q188).wire) (q198 : C.Zone (X q188).wire) (q199 : q197 ≍ q198) => have q205 := (fun (q200 : C.Zone q194) (q201 : C.Zone q194) (q202 : q200 ≍ q201) =>
                                                                    have q203 := (@HEq.refl (C.Zone (Knobs.prod (X q188).wire q194)) (Zone.prod q197 q200) :); (@Eq.ndrec (C.Zone q194) q200 (fun V' =>
                                                                    Zone.prod q197 q200 ≍ Zone.prod q197 V') q203 q201 (eq_of_heq q202) :) :); (@Eq.ndrec _ _ (fun U' =>
                                                                    ∀ (V V' : C.Zone q194), V ≍ V' → Zone.prod q197 V ≍ Zone.prod U' V') q205 _ (eq_of_heq q199) :) :); (@Eq.ndrec _ _ (fun B' => ∀ (U U' : C.Zone
                                                                    (X q188).wire), U ≍ U' → ∀ (V : C.Zone q194) (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q207 _ q196 :) :);
                                                                    (@Eq.ndrec q4.Wire ((X q188).wire) (fun A' => ∀ (B B' : q4.Wire), B = B' → ∀ (U : C.Zone (X q188).wire) (U' : C.Zone A'), U ≍ U' → ∀ (V : C.Zone B)
                                                                       (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q209 ((X q189).wire) (eq_of_heq q190) ((Y q188).wire) ((Y q189).wire) (eq_of_heq q191) ((X q188).num)
                                                                       ((X q189).num) q192 ((Y q188).num) ((Y q189).num) q193 :)
                                                                  have q212 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q211) q49) q43
                                                                  have q213 := RichMeta.Knot.plug (RichMeta.Knot.plug q212 q87) q81
                                                                  have q214 := RichMeta.Knot.plug (RichMeta.Knot.plug q174 q187) q213
                                                                  have q238 := fun (q215 : NSA.Obj.El I) (q216 : NSA.Obj.El I) (q217 : (X q215).wire ≍ (X q216).wire) (q218 : (Y q215).wire ≍ (Y q216).wire)
                                                                    (q219 : (X q215).den ≍ (X q216).den) (q220 : (Y q215).den ≍ (Y q216).den) => have q236 := (fun (q221 : q4.Wire) (q222 : q4.Wire) (q223 : q221 = q222) => have q234 := (fun
                                                                    (q224 : C.Zone (X q215).wire) (q225 : C.Zone (X q215).wire) (q226 : q224 ≍ q225) => have q232 := (fun (q227 : C.Zone q221) (q228 : C.Zone q221) (q229 : q227 ≍ q228) =>
                                                                    have q230 := (@HEq.refl (C.Zone (Knobs.prod (X q215).wire q221)) (Zone.prod q224 q227) :); (@Eq.ndrec (C.Zone q221) q227 (fun V' =>
                                                                    Zone.prod q224 q227 ≍ Zone.prod q224 V') q230 q228 (eq_of_heq q229) :) :); (@Eq.ndrec _ _ (fun U' =>
                                                                    ∀ (V V' : C.Zone q221), V ≍ V' → Zone.prod q224 V ≍ Zone.prod U' V') q232 _ (eq_of_heq q226) :) :); (@Eq.ndrec _ _ (fun B' => ∀ (U U' : C.Zone
                                                                    (X q215).wire), U ≍ U' → ∀ (V : C.Zone q221) (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q234 _ q223 :) :);
                                                                    (@Eq.ndrec q4.Wire ((X q215).wire) (fun A' => ∀ (B B' : q4.Wire), B = B' → ∀ (U : C.Zone (X q215).wire) (U' : C.Zone A'), U ≍ U' → ∀ (V : C.Zone B)
                                                                       (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q236 ((X q216).wire) (eq_of_heq q217) ((Y q215).wire) ((Y q216).wire) (eq_of_heq q218) ((X q215).den)
                                                                       ((X q216).den) q219 ((Y q215).den) ((Y q216).den) q220 :)
                                                                  have q239 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q238) q49) q43
                                                                  have q240 := RichMeta.Knot.plug (RichMeta.Knot.plug q239 q126) q120
                                                                  have q263 := fun (q241 : Probe) => have q261 := (fun (q242 : Probe) (q243 : NSA.Obj.El (Arr q242.obj q241.obj)) (q244 : NSA.Obj.El q242.obj → NSA.Obj.El I)
                                                                    (q245 : Plot q244) => have q246 := (@Knobs.Coherent.legal_prod _ (@Sig.coherent G κ) q242 :); have q247 := (Plot.app (@legal_wire G κ C q242) (Plot.app
                                                                    (Petit.legal hx q242) q245) :); have q248 := (Plot.app (@legal_wire G κ C q242) (Plot.app (Petit.legal hy q242) q245) :); have q249 := (Plot.app (@Obj.legal_mk G κ C q242)
                                                                    (Plot.app (Plot.app q246 q247) q248) :); have q250 := (Plot.app (Plot.app (@Zone.legal_prod G κ C q242) q247) q248 :); have q251 := (Plot.app (@legal_num G κ C q242)
                                                                    (Plot.app (Petit.legal hx q242) q245) :); have q252 := (Plot.app (@legal_num G κ C q242) (Plot.app (Petit.legal hy q242) q245) :); have q253 := (Plot.app q249 (Plot.app
                                                                    (Plot.app q250 q251) q252) :); have q254 := (Plot.app (@legal_den G κ C q242) (Plot.app (Petit.legal hx q242) q245) :); have q255 := (Plot.app (@legal_den G κ C q242)
                                                                    (Plot.app (Petit.legal hy q242) q245) :); have q256 := (Plot.app q253 (Plot.app (Plot.app q250 q254) q255) :); have q259 := (fun (q257 : NSA.Obj.El q242.obj) =>
                                                                    @Obj.prod._proof_1 G κ C (X (q244 q257)) (Y (q244 q257)) :); (@Plot.app _ _ _ _ _ _ _ _ q256 q259 (@plot_proof q242 _ q259) :) :);
                                                                    (@plot_fun q241 (fun i => NSA.Obj.El I) (fun i x => HX.Obj C) (internalSpace Dyn) q147 (fun i => instLawElInternalSpaceDyn I) (fun i x =>
                                                                       instLawProdInternalSpaceDynZoneSpace) (fun i i_1 => { wire := Knobs.prod (X i_1).wire (Y i_1).wire, num := Zone.prod (X i_1).num (Y i_1).num, den := Zone.prod
                                                                                                                               (X i_1).den (Y i_1).den, le := q24 (X i_1) (Y i_1) }) q261 :)
                                                                  have q264 := Petit.of_knotted (RichMeta.Knot.plug q214 q240) q263
                                                                  have q294 := fun (q265 : NSA.Obj.El I) (q266 : NSA.Obj.El I) => let q268 := ((X q265).wire :); fun (q267 : q268 ≍ (X q266).wire) (q269 : (Y q265).wire ≍ (Y q266).wire)
                                                                    (q270 : (Obj.prod (Y q265) (X q265)).wire ≍ (Obj.prod (Y q266) (X q266)).wire) (q271 : Knobs.snd (Y q265).wire q268 ≍ Knobs.snd (Y q266).wire (X q266).wire)
                                                                    (q272 : Knobs.fst (Y q265).wire q268 ≍ Knobs.fst (Y q266).wire (X q266).wire) => have q292 := (fun (q273 : q4.Wire) (q274 : q4.Wire) (q275 : q273 = q274) =>
                                                                    have q290 := (fun (q276 : q4.Wire) (q277 : q4.Wire) (q278 : q276 = q277) => have q288 := (fun (q279 : q4.Arr q276 q268) (q280 : q4.Arr q276 q268) (q281 : q279 ≍ q280) =>
                                                                    have q286 := (fun (q282 : q4.Arr q276 q273) (q283 : q4.Arr q276 q273) (q284 : q282 ≍ q283) => @Eq.ndrec (q4.Arr q276 q273) q282 (fun a' =>
                                                                    Knobs.Arr.pair q279 q282 ≍ Knobs.Arr.pair q279 a') (@HEq.refl _ _) q283 (eq_of_heq q284) :); (@Eq.ndrec _ _ (fun a' =>
                                                                    ∀ (a a'_1 : q4.Arr q276 q273), a ≍ a'_1 → Knobs.Arr.pair q279 a ≍ Knobs.Arr.pair a' a'_1) q286 _ (eq_of_heq q281) :) :); (@Eq.ndrec _ _ (fun D' => ∀ (a : q4.Arr q276 q268)
                                                                    (a' : q4.Arr D' q268), a ≍ a' → ∀ (a_1 : q4.Arr q276 q273) (a'_1 : q4.Arr D' q273), a_1 ≍ a'_1 → Knobs.Arr.pair a a_1 ≍ Knobs.Arr.pair a' a'_1) q288 _ q278 :) :);
                                                                    (@Eq.ndrec _ _ (fun B' => ∀ (D D' : q4.Wire), D = D' → ∀ (a : q4.Arr D q268) (a' : q4.Arr D' q268), a ≍ a' → ∀ (a_1 : q4.Arr D q273)
                                                                    (a'_1 : q4.Arr D' B'), a_1 ≍ a'_1 → Knobs.Arr.pair a a_1 ≍ Knobs.Arr.pair a' a'_1) q290 _ q275 :) :);
                                                                    (@Eq.ndrec q4.Wire q268 (fun A' => ∀ (B B' : q4.Wire), B = B' → ∀ (D D' : q4.Wire), D = D' → ∀ (a : q4.Arr D q268) (a' : q4.Arr D' A'), a ≍ a' → ∀ (a_1 : q4.Arr D B)
                                                                       (a'_1 : q4.Arr D' B'), a_1 ≍ a'_1 → Knobs.Arr.pair a a_1 ≍ Knobs.Arr.pair a' a'_1) q292 ((X q266).wire) (eq_of_heq q267) ((Y q265).wire) ((Y q266).wire) (eq_of_heq q269)
                                                                       ((Obj.prod (Y q265) (X q265)).wire) ((Obj.prod (Y q266) (X q266)).wire) (eq_of_heq q270) (Knobs.snd (Y q265).wire q268) (Knobs.snd (Y q266).wire (X q266).wire) q271
                                                                       (Knobs.fst (Y q265).wire q268) (Knobs.fst (Y q266).wire (X q266).wire) q272 :)
                                                                  have q295 := @OnKernel.all.{3} I (fun i j => (X i).wire ≍ (X j).wire → (Y i).wire ≍ (Y j).wire → (Obj.prod (Y i) (X i)).wire ≍ (Obj.prod (Y j) (X j)).wire → Knobs.snd
                                                                    (Y i).wire (X i).wire ≍ Knobs.snd (Y j).wire (X j).wire → Knobs.fst (Y i).wire (X i).wire ≍ Knobs.fst (Y j).wire (X j).wire → Knobs.Arr.pair (Knobs.snd (Y i).wire
                                                                    (X i).wire) (Knobs.fst (Y i).wire (X i).wire) ≍ Knobs.Arr.pair (Knobs.snd (Y j).wire (X j).wire) (Knobs.fst (Y j).wire (X j).wire)) q294
                                                                  have q296 := RichMeta.Knot.plug (RichMeta.Knot.plug q295 q49) q43
                                                                  have q307 := fun (q297 : Probe) => have q305 := (fun (q298 : Probe) (q299 : NSA.Obj.El (Arr q298.obj q297.obj)) (q300 : NSA.Obj.El q298.obj → NSA.Obj.El I)
                                                                    (q301 : Plot q300) => have q302 := (@Knobs.Coherent.legal_prod _ (@Sig.coherent G κ) q298 :); have q303 := (Plot.app (@legal_wire G κ C q298) (Plot.app
                                                                    (Petit.legal hy q298) q301) :); have q304 := (Plot.app (@legal_wire G κ C q298) (Plot.app (Petit.legal hx q298) q301) :); (Plot.app (Plot.app q302 q303) q304 :) :);
                                                                    (@plot_fun q297 (fun i => NSA.Obj.El I) (fun i x => q4.Wire) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x => q4.wireLaw)
                                                                       (fun i i_1 => Knobs.prod (Y i_1).wire (X i_1).wire) q305 :)
                                                                  have q308 := RichMeta.Knot.plug q296 (Petit.knotted (Petit.of_knotted q50 q307))
                                                                  have q319 := fun (q309 : NSA.Obj.El I) (q310 : NSA.Obj.El I) (q311 : (Y q309).wire ≍ (Y q310).wire) (q312 : (X q309).wire ≍ (X q310).wire) => have q317 := (fun
                                                                    (q313 : q4.Wire) (q314 : q4.Wire) (q315 : q313 = q314) => @Eq.ndrec q4.Wire q313 (fun B' => Knobs.snd (Y q309).wire q313 ≍ Knobs.snd (Y q309).wire B')
                                                                    (@HEq.refl _ _) q314 q315 :); (@Eq.ndrec q4.Wire ((Y q309).wire) (fun A' => ∀ (B B' : q4.Wire), B = B' → Knobs.snd (Y q309).wire B ≍ Knobs.snd A' B') q317 ((Y q310).wire)
                                                                                                     (eq_of_heq q311) ((X q309).wire) ((X q310).wire) (eq_of_heq q312) :)
                                                                  have q320 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q319) q43) q49
                                                                  have q331 := fun (q321 : NSA.Obj.El I) (q322 : NSA.Obj.El I) (q323 : (Y q321).wire ≍ (Y q322).wire) (q324 : (X q321).wire ≍ (X q322).wire) => have q329 := (fun
                                                                    (q325 : q4.Wire) (q326 : q4.Wire) (q327 : q325 = q326) => @Eq.ndrec q4.Wire q325 (fun B' => Knobs.fst (Y q321).wire q325 ≍ Knobs.fst (Y q321).wire B')
                                                                    (@HEq.refl _ _) q326 q327 :); (@Eq.ndrec q4.Wire ((Y q321).wire) (fun A' => ∀ (B B' : q4.Wire), B = B' → Knobs.fst (Y q321).wire B ≍ Knobs.fst A' B') q329 ((Y q322).wire)
                                                                                                     (eq_of_heq q323) ((X q321).wire) ((X q322).wire) (eq_of_heq q324) :)
                                                                  have q332 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q331) q43) q49
                                                                  have q333 := RichMeta.Knot.plug (RichMeta.Knot.plug q308 q320) q332
                                                                  have q351 := fun (q334 : Probe) => have q349 := (fun (q335 : Probe) (q336 : NSA.Obj.El (Arr q335.obj q334.obj)) (q337 : NSA.Obj.El q335.obj → NSA.Obj.El I)
                                                                    (q338 : Plot q337) => have q339 := (@Knobs.Coherent.legal_pair _ (@Sig.coherent G κ) q335 :); have q340 := (Plot.app (@legal_wire G κ C q335) (Plot.app
                                                                    (Petit.legal hx q335) q338) :); have q341 := (Plot.app (@legal_wire G κ C q335) (Plot.app (Petit.legal hy q335) q338) :); have q342 := (Plot.app
                                                                    (@Obj.legal_prod G κ C q335) (Plot.app (Petit.legal hy q335) q338) :); have q343 := (Plot.app q342 (Plot.app (Petit.legal hx q335) q338) :); have q344 := (Plot.app
                                                                    (Plot.app (Plot.app q339 q340) q341) (Plot.app (@legal_wire G κ C q335) q343) :); have q345 := (@Knobs.Coherent.legal_snd _ (@Sig.coherent G κ) q335 :);
                                                                    have q346 := (Plot.app q344 (Plot.app (Plot.app q345 q341) q340) :); have q347 := (@Knobs.Coherent.legal_fst _ (@Sig.coherent G κ) q335 :); (Plot.app q346 (Plot.app
                                                                    (Plot.app q347 q341) q340) :) :); (@plot_fun q334 (fun i => NSA.Obj.El I) (fun i x => q4.Arr (Obj.prod (Y x) (X x)).wire (Knobs.prod (X x).wire (Y x).wire))
                                                                                                         (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x => q4.arrLaw (Obj.prod (Y x) (X x)).wire
                                                                                                         (Knobs.prod (X x).wire (Y x).wire)) (fun i i_1 => Knobs.Arr.pair (Knobs.snd (Y i_1).wire (X i_1).wire) (Knobs.fst (Y i_1).wire
                                                                                                         (X i_1).wire)) q349 :)
                                                                  have q353 := fun (q352 : NSA.Obj.El I) => @inv._proof_1 G κ C (X q352) (Y q352)
                                                                  exact @Descends.rich_pull _ _ _ qi1 _ _ _ _ q150 q264 hr _ (Petit.of_knotted q333 q351) q353)

theorem rich_vert : Richly (fun i => (R i).vert) := by unfold vert; (set_option backward.isDefEq.respectTransparency false in
                                                                     rename_i qi1
                                                                     let q4 := κ.toKnobs
                                                                     have q24 := @Obj.prod._proof_1 G κ C
                                                                     have q25 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) => let q5 := (Knobs.prod (X q1).wire (Y q1).wire :); fun (q3 : q5 ≍ Knobs.prod (X q2).wire (Y q2).wire)
                                                                       (q6 : Zone.prod (X q1).num (Y q1).num ≍ Zone.prod (X q2).num (Y q2).num) (q7 : Zone.prod (X q1).den (Y q1).den ≍ Zone.prod (X q2).den (Y q2).den) => have q22 := (fun
                                                                       (q8 : C.Zone q5) (q9 : C.Zone q5) (q10 : q8 ≍ q9) => have q20 := (fun (q11 : C.Zone q5) (q12 : C.Zone q5) (q13 : q11 ≍ q12) => have q18 := (fun (q14 : q11 ≤ q8)
                                                                       (q15 : q11 ≤ q8) (q16 : q14 ≍ q15) => @Eq.ndrec _ q14 (fun (le' : q11 ≤ q8) =>
                                                                       { wire := q5, num := q8, den := q11, le := q14 : HX.Obj C } ≍ { wire := q5, num := q8, den := q11, le := le' : HX.Obj C }) (@HEq.refl _ _) q15
                                                                       (@eq_of_heq _ q14 q15 q16) :); (@Eq.ndrec _ _ (fun (den' : C.Zone q5) => ∀ (le : q11 ≤ q8)
                                                                       (le' : den' ≤ q8), le ≍ le' → { wire := q5, num := q8, den := q11, le := le : HX.Obj C } ≍ { wire := q5, num := q8, den := den', le := le' : HX.Obj C }) q18 _
                                                                       (eq_of_heq q13) :) :); (@Eq.ndrec _ _ (fun (num' : C.Zone q5) => ∀ (den den' : C.Zone q5), den ≍ den' → ∀ (le : den ≤ q8)
                                                                       (le' : den' ≤ num'), le ≍ le' → { wire := q5, num := q8, den := den, le := le : HX.Obj C } ≍ { wire := q5, num := num', den := den', le := le' : HX.Obj C }) q20 _
                                                                       (eq_of_heq q10) :) :); (@Eq.ndrec q4.Wire q5 (fun (wire' : q4.Wire) => ∀ (num : C.Zone q5) (num' : C.Zone wire'), num ≍ num' → ∀ (den : C.Zone q5)
                                                                                                 (den' : C.Zone wire'), den ≍ den' → ∀ (le : den ≤ num)
                                                                                                 (le' : den' ≤ num'), le ≍ le' → { wire := q5, num := num, den := den, le := le : HX.Obj C } ≍ { wire := wire', num := num', den := den', le := le' : HX.Obj C }) q22
                                                                                                 (Knobs.prod (X q2).wire (Y q2).wire) (eq_of_heq q3) (Zone.prod (X q1).num (Y q1).num) (Zone.prod (X q2).num (Y q2).num) q6 (Zone.prod
                                                                                                 (X q1).den (Y q1).den) (Zone.prod (X q2).den (Y q2).den) q7 (@Obj.prod._proof_1 G κ C (X q1) (Y q1)) (@Obj.prod._proof_1 G κ C (X q2) (Y q2))
                                                                                                 (@RichMeta.Knot.proof _ _ (@Obj.prod._proof_1 G κ C (X q1) (Y q1)) (@Obj.prod._proof_1 G κ C (X q2) (Y q2))) :)
                                                                     have q26 := @OnKernel.all.{3} I (fun (i j : NSA.Obj.El I) => Knobs.prod (X i).wire (Y i).wire ≍ Knobs.prod (X j).wire (Y j).wire → Zone.prod (X i).num
                                                                       (Y i).num ≍ Zone.prod (X j).num (Y j).num → Zone.prod (X i).den (Y i).den ≍ Zone.prod (X j).den
                                                                       (Y j).den → { wire := Knobs.prod (X i).wire (Y i).wire, num := Zone.prod (X i).num (Y i).num, den := Zone.prod (X i).den (Y i).den, le := q24 (X i)
                                                                                       (Y i) : HX.Obj C } ≍ { wire := Knobs.prod (X j).wire (Y j).wire, num := Zone.prod (X j).num (Y j).num, den := Zone.prod (X j).den (Y j).den, le := q24
                                                                                                                (X j) (Y j) : HX.Obj C }) q25
                                                                     have q37 := fun (q27 : NSA.Obj.El I) (q28 : NSA.Obj.El I) (q29 : (X q27).wire ≍ (X q28).wire) (q30 : (Y q27).wire ≍ (Y q28).wire) => have q35 := (fun (q31 : q4.Wire)
                                                                       (q32 : q4.Wire) (q33 : q31 = q32) => @Eq.ndrec _ q31 (fun a' => Knobs.prod (X q27).wire q31 ≍ Knobs.prod (X q27).wire a') (@HEq.refl q4.Wire (Knobs.prod
                                                                       (X q27).wire q31)) q32 q33 :); (@Eq.ndrec q4.Wire ((X q27).wire) (fun a' => ∀ (a a'_1 : q4.Wire), a = a'_1 → Knobs.prod (X q27).wire a ≍ Knobs.prod a' a'_1) q35
                                                                                                         ((X q28).wire) (eq_of_heq q29) ((Y q27).wire) ((Y q28).wire) (eq_of_heq q30) :)
                                                                     have q42 := fun (q38 : NSA.Obj.El I) (q39 : NSA.Obj.El I) (q40 : X q38 ≍ X q39) => @Eq.ndrec (HX.Obj C) (X q38) (fun self' => (X q38).wire ≍ self'.wire) (@HEq.refl q4.Wire
                                                                       ((X q38).wire)) (X q39) (eq_of_heq q40)
                                                                     have q43 := RichMeta.Knot.plug (OnKernel.all q42) (@Petit.knotted I _ _ _ X hx)
                                                                     have q48 := fun (q44 : NSA.Obj.El I) (q45 : NSA.Obj.El I) (q46 : Y q44 ≍ Y q45) => @Eq.ndrec (HX.Obj C) (Y q44) (fun self' => (Y q44).wire ≍ self'.wire) (@HEq.refl q4.Wire
                                                                       ((Y q44).wire)) (Y q45) (eq_of_heq q46)
                                                                     have q49 := RichMeta.Knot.plug (OnKernel.all q48) (@Petit.knotted I _ _ _ Y hy)
                                                                     have q50 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q37) q43) q49
                                                                     have q74 := fun (q51 : NSA.Obj.El I) (q52 : NSA.Obj.El I) (q53 : (X q51).wire ≍ (X q52).wire) (q54 : (Y q51).wire ≍ (Y q52).wire) (q55 : (X q51).num ≍ (X q52).num)
                                                                       (q56 : (Y q51).num ≍ (Y q52).num) => have q72 := (fun (q57 : q4.Wire) (q58 : q4.Wire) (q59 : q57 = q58) => have q70 := (fun (q60 : C.Zone (X q51).wire) (q61 : C.Zone
                                                                       (X q51).wire) (q62 : q60 ≍ q61) => have q68 := (fun (q63 : C.Zone q57) (q64 : C.Zone q57) (q65 : q63 ≍ q64) => have q66 := (@HEq.refl (C.Zone (Knobs.prod
                                                                       (X q51).wire q57)) (Zone.prod q60 q63) :); (@Eq.ndrec (C.Zone q57) q63 (fun V' => Zone.prod q60 q63 ≍ Zone.prod q60 V') q66 q64 (eq_of_heq q65) :) :); (@Eq.ndrec _ _
                                                                       (fun U' => ∀ (V V' : C.Zone q57), V ≍ V' → Zone.prod q60 V ≍ Zone.prod U' V') q68 _ (eq_of_heq q62) :) :); (@Eq.ndrec _ _ (fun B' => ∀ (U U' : C.Zone
                                                                       (X q51).wire), U ≍ U' → ∀ (V : C.Zone q57) (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q70 _ q59 :) :);
                                                                       (@Eq.ndrec q4.Wire ((X q51).wire) (fun A' => ∀ (B B' : q4.Wire), B = B' → ∀ (U : C.Zone (X q51).wire) (U' : C.Zone A'), U ≍ U' → ∀ (V : C.Zone B)
                                                                          (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q72 ((X q52).wire) (eq_of_heq q53) ((Y q51).wire) ((Y q52).wire) (eq_of_heq q54) ((X q51).num)
                                                                          ((X q52).num) q55 ((Y q51).num) ((Y q52).num) q56 :)
                                                                     have q75 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q74) q43) q49
                                                                     have q80 := fun (q76 : NSA.Obj.El I) (q77 : NSA.Obj.El I) (q78 : X q76 ≍ X q77) => @Eq.ndrec (HX.Obj C) (X q76) (fun self' => (X q76).num ≍ self'.num) (@HEq.refl (C.Zone
                                                                       (X q76).wire) ((X q76).num)) (X q77) (eq_of_heq q78)
                                                                     have q81 := RichMeta.Knot.plug (OnKernel.all q80) (@Petit.knotted I _ _ _ X hx)
                                                                     have q86 := fun (q82 : NSA.Obj.El I) (q83 : NSA.Obj.El I) (q84 : Y q82 ≍ Y q83) => @Eq.ndrec (HX.Obj C) (Y q82) (fun self' => (Y q82).num ≍ self'.num) (@HEq.refl (C.Zone
                                                                       (Y q82).wire) ((Y q82).num)) (Y q83) (eq_of_heq q84)
                                                                     have q87 := RichMeta.Knot.plug (OnKernel.all q86) (@Petit.knotted I _ _ _ Y hy)
                                                                     have q88 := RichMeta.Knot.plug (RichMeta.Knot.plug q75 q81) q87
                                                                     have q89 := RichMeta.Knot.plug (RichMeta.Knot.plug q26 q50) q88
                                                                     have q113 := fun (q90 : NSA.Obj.El I) (q91 : NSA.Obj.El I) (q92 : (X q90).wire ≍ (X q91).wire) (q93 : (Y q90).wire ≍ (Y q91).wire) (q94 : (X q90).den ≍ (X q91).den)
                                                                       (q95 : (Y q90).den ≍ (Y q91).den) => have q111 := (fun (q96 : q4.Wire) (q97 : q4.Wire) (q98 : q96 = q97) => have q109 := (fun (q99 : C.Zone (X q90).wire) (q100 : C.Zone
                                                                       (X q90).wire) (q101 : q99 ≍ q100) => have q107 := (fun (q102 : C.Zone q96) (q103 : C.Zone q96) (q104 : q102 ≍ q103) => have q105 := (@HEq.refl (C.Zone (Knobs.prod
                                                                       (X q90).wire q96)) (Zone.prod q99 q102) :); (@Eq.ndrec (C.Zone q96) q102 (fun V' => Zone.prod q99 q102 ≍ Zone.prod q99 V') q105 q103 (eq_of_heq q104) :) :);
                                                                       (@Eq.ndrec _ _ (fun U' => ∀ (V V' : C.Zone q96), V ≍ V' → Zone.prod q99 V ≍ Zone.prod U' V') q107 _ (eq_of_heq q101) :) :); (@Eq.ndrec _ _ (fun B' => ∀ (U U' : C.Zone
                                                                       (X q90).wire), U ≍ U' → ∀ (V : C.Zone q96) (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q109 _ q98 :) :);
                                                                       (@Eq.ndrec q4.Wire ((X q90).wire) (fun A' => ∀ (B B' : q4.Wire), B = B' → ∀ (U : C.Zone (X q90).wire) (U' : C.Zone A'), U ≍ U' → ∀ (V : C.Zone B)
                                                                          (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q111 ((X q91).wire) (eq_of_heq q92) ((Y q90).wire) ((Y q91).wire) (eq_of_heq q93) ((X q90).den)
                                                                          ((X q91).den) q94 ((Y q90).den) ((Y q91).den) q95 :)
                                                                     have q114 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q113) q43) q49
                                                                     have q119 := fun (q115 : NSA.Obj.El I) (q116 : NSA.Obj.El I) (q117 : X q115 ≍ X q116) => @Eq.ndrec (HX.Obj C) (X q115) (fun self' => (X q115).den ≍ self'.den) (@HEq.refl
                                                                       (C.Zone (X q115).wire) ((X q115).den)) (X q116) (eq_of_heq q117)
                                                                     have q120 := RichMeta.Knot.plug (OnKernel.all q119) (@Petit.knotted I _ _ _ X hx)
                                                                     have q125 := fun (q121 : NSA.Obj.El I) (q122 : NSA.Obj.El I) (q123 : Y q121 ≍ Y q122) => @Eq.ndrec (HX.Obj C) (Y q121) (fun self' => (Y q121).den ≍ self'.den) (@HEq.refl
                                                                       (C.Zone (Y q121).wire) ((Y q121).den)) (Y q122) (eq_of_heq q123)
                                                                     have q126 := RichMeta.Knot.plug (OnKernel.all q125) (@Petit.knotted I _ _ _ Y hy)
                                                                     have q127 := RichMeta.Knot.plug (RichMeta.Knot.plug q114 q120) q126
                                                                     have q148 := fun (q128 : Probe) => have q146 := (fun (q129 : Probe) (q130 : NSA.Obj.El (Arr q129.obj q128.obj)) (q131 : NSA.Obj.El q129.obj → NSA.Obj.El I)
                                                                       (q132 : Plot q131) => have q133 := (@Knobs.Coherent.legal_prod _ (@Sig.coherent G κ) q129 :); have q134 := (Plot.app (@legal_wire G κ C q129) (Plot.app
                                                                       (Petit.legal hx q129) q132) :); have q135 := (Plot.app (@legal_wire G κ C q129) (Plot.app (Petit.legal hy q129) q132) :); have q136 := (Plot.app
                                                                       (@Obj.legal_mk G κ C q129) (Plot.app (Plot.app q133 q134) q135) :); have q137 := (Plot.app (Plot.app (@Zone.legal_prod G κ C q129) q134) q135 :); have q138 := (Plot.app
                                                                       (@legal_num G κ C q129) (Plot.app (Petit.legal hx q129) q132) :); have q139 := (Plot.app (Plot.app q137 q138) (@Plot.app q129 _ _ _ _ _ _ _ (@legal_num G κ C q129) _
                                                                       (Plot.app (Petit.legal hy q129) q132)) :); have q140 := (Plot.app (@legal_den G κ C q129) (Plot.app (Petit.legal hx q129) q132) :); have q141 := (Plot.app
                                                                       (Plot.app q137 q140) (@Plot.app q129 _ _ _ _ _ _ _ (@legal_den G κ C q129) _ (Plot.app (Petit.legal hy q129) q132)) :); have q144 := (fun (q142 : NSA.Obj.El q129.obj) =>
                                                                       @Obj.prod._proof_1 G κ C (X (q131 q142)) (Y (q131 q142)) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q136 q139) q141) q144 (@plot_proof q129 _ q144) :) :);
                                                                       (@plot_fun q128 (fun i => NSA.Obj.El I) (fun i x => HX.Obj C) (internalSpace Dyn) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G κ C)
                                                                          (@zoneSpace G κ C))) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i i_1 =>
                                                                          { wire := Knobs.prod (X i_1).wire (Y i_1).wire, num := Zone.prod (X i_1).num (Y i_1).num, den := Zone.prod (X i_1).den (Y i_1).den, le := q24 (X i_1)
                                                                              (Y i_1) }) q146 :)
                                                                     have q149 := Petit.of_knotted (RichMeta.Knot.plug q89 q127) q148
                                                                     have q160 := fun (q150 : NSA.Obj.El I) (q151 : NSA.Obj.El I) (q152 : (X q150).wire ≍ (X q151).wire) (q153 : (Y q150).wire ≍ (Y q151).wire) => have q158 := (fun
                                                                       (q154 : q4.Wire) (q155 : q4.Wire) (q156 : q154 = q155) => @Eq.ndrec q4.Wire q154 (fun B' => Knobs.inr (X q150).wire q154 ≍ Knobs.inr (X q150).wire B')
                                                                       (@HEq.refl _ _) q155 q156 :); (@Eq.ndrec q4.Wire ((X q150).wire) (fun A' => ∀ (B B' : q4.Wire), B = B' → Knobs.inr (X q150).wire B ≍ Knobs.inr A' B') q158
                                                                                                        ((X q151).wire) (eq_of_heq q152) ((Y q150).wire) ((Y q151).wire) (eq_of_heq q153) :)
                                                                     have q161 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q160) q43) q49
                                                                     have q172 := fun (q162 : Probe) => have q170 := (fun (q163 : Probe) (q164 : NSA.Obj.El (Arr q163.obj q162.obj)) (q165 : NSA.Obj.El q163.obj → NSA.Obj.El I)
                                                                       (q166 : Plot q165) => have q167 := (@Knobs.Coherent.legal_inr _ (@Sig.coherent G κ) q163 :); have q168 := (Plot.app (@legal_wire G κ C q163) (Plot.app
                                                                       (Petit.legal hx q163) q166) :); have q169 := (Plot.app (@legal_wire G κ C q163) (Plot.app (Petit.legal hy q163) q166) :); (Plot.app (Plot.app q167 q168) q169 :) :);
                                                                       (@plot_fun q162 (fun i => NSA.Obj.El I) (fun i x => q4.Arr (Y x).wire (Knobs.prod (X x).wire (Y x).wire)) (internalSpace Dyn) (internalSpace Dyn) (fun i =>
                                                                          instLawElInternalSpaceDyn I) (fun i x => q4.arrLaw (Y x).wire (Knobs.prod (X x).wire (Y x).wire)) (fun i i_1 => Knobs.inr (X i_1).wire (Y i_1).wire) q170 :)
                                                                     have q174 := fun (q173 : NSA.Obj.El I) => @Descends.inr G κ C (X q173) (Y q173)
                                                                     exact @Descends.rich_pull _ _ _ qi1 _ _ _ _ hy q149 hr _ (Petit.of_knotted q161 q172) q174)

theorem rich_ker : Richly (fun i => (R i).ker) := by unfold ker; (set_option backward.isDefEq.respectTransparency false in
                                                                  rename_i qi1
                                                                  let q4 := κ.toKnobs
                                                                  have q24 := @Obj.prod._proof_1 G κ C
                                                                  have q25 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) => let q5 := (Knobs.prod (X q1).wire (Y q1).wire :); fun (q3 : q5 ≍ Knobs.prod (X q2).wire (Y q2).wire)
                                                                    (q6 : Zone.prod (X q1).num (Y q1).num ≍ Zone.prod (X q2).num (Y q2).num) (q7 : Zone.prod (X q1).den (Y q1).den ≍ Zone.prod (X q2).den (Y q2).den) => have q22 := (fun
                                                                    (q8 : C.Zone q5) (q9 : C.Zone q5) (q10 : q8 ≍ q9) => have q20 := (fun (q11 : C.Zone q5) (q12 : C.Zone q5) (q13 : q11 ≍ q12) => have q18 := (fun (q14 : q11 ≤ q8)
                                                                    (q15 : q11 ≤ q8) (q16 : q14 ≍ q15) => @Eq.ndrec _ q14 (fun (le' : q11 ≤ q8) =>
                                                                    { wire := q5, num := q8, den := q11, le := q14 : HX.Obj C } ≍ { wire := q5, num := q8, den := q11, le := le' : HX.Obj C }) (@HEq.refl _ _) q15
                                                                    (@eq_of_heq _ q14 q15 q16) :); (@Eq.ndrec _ _ (fun (den' : C.Zone q5) => ∀ (le : q11 ≤ q8)
                                                                    (le' : den' ≤ q8), le ≍ le' → { wire := q5, num := q8, den := q11, le := le : HX.Obj C } ≍ { wire := q5, num := q8, den := den', le := le' : HX.Obj C }) q18 _
                                                                    (eq_of_heq q13) :) :); (@Eq.ndrec _ _ (fun (num' : C.Zone q5) => ∀ (den den' : C.Zone q5), den ≍ den' → ∀ (le : den ≤ q8)
                                                                    (le' : den' ≤ num'), le ≍ le' → { wire := q5, num := q8, den := den, le := le : HX.Obj C } ≍ { wire := q5, num := num', den := den', le := le' : HX.Obj C }) q20 _
                                                                    (eq_of_heq q10) :) :); (@Eq.ndrec q4.Wire q5 (fun (wire' : q4.Wire) => ∀ (num : C.Zone q5) (num' : C.Zone wire'), num ≍ num' → ∀ (den : C.Zone q5)
                                                                                              (den' : C.Zone wire'), den ≍ den' → ∀ (le : den ≤ num)
                                                                                              (le' : den' ≤ num'), le ≍ le' → { wire := q5, num := num, den := den, le := le : HX.Obj C } ≍ { wire := wire', num := num', den := den', le := le' : HX.Obj C }) q22
                                                                                              (Knobs.prod (X q2).wire (Y q2).wire) (eq_of_heq q3) (Zone.prod (X q1).num (Y q1).num) (Zone.prod (X q2).num (Y q2).num) q6 (Zone.prod (X q1).den
                                                                                              (Y q1).den) (Zone.prod (X q2).den (Y q2).den) q7 (@Obj.prod._proof_1 G κ C (X q1) (Y q1)) (@Obj.prod._proof_1 G κ C (X q2) (Y q2))
                                                                                              (@RichMeta.Knot.proof _ _ (@Obj.prod._proof_1 G κ C (X q1) (Y q1)) (@Obj.prod._proof_1 G κ C (X q2) (Y q2))) :)
                                                                  have q26 := @OnKernel.all.{3} I (fun (i j : NSA.Obj.El I) => Knobs.prod (X i).wire (Y i).wire ≍ Knobs.prod (X j).wire (Y j).wire → Zone.prod (X i).num (Y i).num ≍ Zone.prod
                                                                    (X j).num (Y j).num → Zone.prod (X i).den (Y i).den ≍ Zone.prod (X j).den
                                                                    (Y j).den → { wire := Knobs.prod (X i).wire (Y i).wire, num := Zone.prod (X i).num (Y i).num, den := Zone.prod (X i).den (Y i).den, le := q24 (X i)
                                                                                    (Y i) : HX.Obj C } ≍ { wire := Knobs.prod (X j).wire (Y j).wire, num := Zone.prod (X j).num (Y j).num, den := Zone.prod (X j).den (Y j).den, le := q24 (X j)
                                                                                                             (Y j) : HX.Obj C }) q25
                                                                  have q37 := fun (q27 : NSA.Obj.El I) (q28 : NSA.Obj.El I) (q29 : (X q27).wire ≍ (X q28).wire) (q30 : (Y q27).wire ≍ (Y q28).wire) => have q35 := (fun (q31 : q4.Wire)
                                                                    (q32 : q4.Wire) (q33 : q31 = q32) => @Eq.ndrec _ q31 (fun a' => Knobs.prod (X q27).wire q31 ≍ Knobs.prod (X q27).wire a') (@HEq.refl q4.Wire (Knobs.prod
                                                                    (X q27).wire q31)) q32 q33 :); (@Eq.ndrec q4.Wire ((X q27).wire) (fun a' => ∀ (a a'_1 : q4.Wire), a = a'_1 → Knobs.prod (X q27).wire a ≍ Knobs.prod a' a'_1) q35
                                                                                                      ((X q28).wire) (eq_of_heq q29) ((Y q27).wire) ((Y q28).wire) (eq_of_heq q30) :)
                                                                  have q42 := fun (q38 : NSA.Obj.El I) (q39 : NSA.Obj.El I) (q40 : X q38 ≍ X q39) => @Eq.ndrec (HX.Obj C) (X q38) (fun self' => (X q38).wire ≍ self'.wire) (@HEq.refl q4.Wire
                                                                    ((X q38).wire)) (X q39) (eq_of_heq q40)
                                                                  have q43 := RichMeta.Knot.plug (OnKernel.all q42) (@Petit.knotted I _ _ _ X hx)
                                                                  have q48 := fun (q44 : NSA.Obj.El I) (q45 : NSA.Obj.El I) (q46 : Y q44 ≍ Y q45) => @Eq.ndrec (HX.Obj C) (Y q44) (fun self' => (Y q44).wire ≍ self'.wire) (@HEq.refl q4.Wire
                                                                    ((Y q44).wire)) (Y q45) (eq_of_heq q46)
                                                                  have q49 := RichMeta.Knot.plug (OnKernel.all q48) (@Petit.knotted I _ _ _ Y hy)
                                                                  have q50 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q37) q43) q49
                                                                  have q74 := fun (q51 : NSA.Obj.El I) (q52 : NSA.Obj.El I) (q53 : (X q51).wire ≍ (X q52).wire) (q54 : (Y q51).wire ≍ (Y q52).wire) (q55 : (X q51).num ≍ (X q52).num)
                                                                    (q56 : (Y q51).num ≍ (Y q52).num) => have q72 := (fun (q57 : q4.Wire) (q58 : q4.Wire) (q59 : q57 = q58) => have q70 := (fun (q60 : C.Zone (X q51).wire) (q61 : C.Zone
                                                                    (X q51).wire) (q62 : q60 ≍ q61) => have q68 := (fun (q63 : C.Zone q57) (q64 : C.Zone q57) (q65 : q63 ≍ q64) => have q66 := (@HEq.refl (C.Zone (Knobs.prod (X q51).wire q57))
                                                                    (Zone.prod q60 q63) :); (@Eq.ndrec (C.Zone q57) q63 (fun V' => Zone.prod q60 q63 ≍ Zone.prod q60 V') q66 q64 (eq_of_heq q65) :) :); (@Eq.ndrec _ _ (fun U' =>
                                                                    ∀ (V V' : C.Zone q57), V ≍ V' → Zone.prod q60 V ≍ Zone.prod U' V') q68 _ (eq_of_heq q62) :) :); (@Eq.ndrec _ _ (fun B' => ∀ (U U' : C.Zone
                                                                    (X q51).wire), U ≍ U' → ∀ (V : C.Zone q57) (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q70 _ q59 :) :);
                                                                    (@Eq.ndrec q4.Wire ((X q51).wire) (fun A' => ∀ (B B' : q4.Wire), B = B' → ∀ (U : C.Zone (X q51).wire) (U' : C.Zone A'), U ≍ U' → ∀ (V : C.Zone B)
                                                                       (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q72 ((X q52).wire) (eq_of_heq q53) ((Y q51).wire) ((Y q52).wire) (eq_of_heq q54) ((X q51).num)
                                                                       ((X q52).num) q55 ((Y q51).num) ((Y q52).num) q56 :)
                                                                  have q75 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q74) q43) q49
                                                                  have q80 := fun (q76 : NSA.Obj.El I) (q77 : NSA.Obj.El I) (q78 : X q76 ≍ X q77) => @Eq.ndrec (HX.Obj C) (X q76) (fun self' => (X q76).num ≍ self'.num) (@HEq.refl (C.Zone
                                                                    (X q76).wire) ((X q76).num)) (X q77) (eq_of_heq q78)
                                                                  have q81 := RichMeta.Knot.plug (OnKernel.all q80) (@Petit.knotted I _ _ _ X hx)
                                                                  have q86 := fun (q82 : NSA.Obj.El I) (q83 : NSA.Obj.El I) (q84 : Y q82 ≍ Y q83) => @Eq.ndrec (HX.Obj C) (Y q82) (fun self' => (Y q82).num ≍ self'.num) (@HEq.refl (C.Zone
                                                                    (Y q82).wire) ((Y q82).num)) (Y q83) (eq_of_heq q84)
                                                                  have q87 := RichMeta.Knot.plug (OnKernel.all q86) (@Petit.knotted I _ _ _ Y hy)
                                                                  have q88 := RichMeta.Knot.plug (RichMeta.Knot.plug q75 q81) q87
                                                                  have q89 := RichMeta.Knot.plug (RichMeta.Knot.plug q26 q50) q88
                                                                  have q113 := fun (q90 : NSA.Obj.El I) (q91 : NSA.Obj.El I) (q92 : (X q90).wire ≍ (X q91).wire) (q93 : (Y q90).wire ≍ (Y q91).wire) (q94 : (X q90).den ≍ (X q91).den)
                                                                    (q95 : (Y q90).den ≍ (Y q91).den) => have q111 := (fun (q96 : q4.Wire) (q97 : q4.Wire) (q98 : q96 = q97) => have q109 := (fun (q99 : C.Zone (X q90).wire) (q100 : C.Zone
                                                                    (X q90).wire) (q101 : q99 ≍ q100) => have q107 := (fun (q102 : C.Zone q96) (q103 : C.Zone q96) (q104 : q102 ≍ q103) => have q105 := (@HEq.refl (C.Zone (Knobs.prod
                                                                    (X q90).wire q96)) (Zone.prod q99 q102) :); (@Eq.ndrec (C.Zone q96) q102 (fun V' => Zone.prod q99 q102 ≍ Zone.prod q99 V') q105 q103 (eq_of_heq q104) :) :); (@Eq.ndrec _ _
                                                                    (fun U' => ∀ (V V' : C.Zone q96), V ≍ V' → Zone.prod q99 V ≍ Zone.prod U' V') q107 _ (eq_of_heq q101) :) :); (@Eq.ndrec _ _ (fun B' => ∀ (U U' : C.Zone
                                                                    (X q90).wire), U ≍ U' → ∀ (V : C.Zone q96) (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q109 _ q98 :) :);
                                                                    (@Eq.ndrec q4.Wire ((X q90).wire) (fun A' => ∀ (B B' : q4.Wire), B = B' → ∀ (U : C.Zone (X q90).wire) (U' : C.Zone A'), U ≍ U' → ∀ (V : C.Zone B)
                                                                       (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q111 ((X q91).wire) (eq_of_heq q92) ((Y q90).wire) ((Y q91).wire) (eq_of_heq q93) ((X q90).den)
                                                                       ((X q91).den) q94 ((Y q90).den) ((Y q91).den) q95 :)
                                                                  have q114 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q113) q43) q49
                                                                  have q119 := fun (q115 : NSA.Obj.El I) (q116 : NSA.Obj.El I) (q117 : X q115 ≍ X q116) => @Eq.ndrec (HX.Obj C) (X q115) (fun self' => (X q115).den ≍ self'.den) (@HEq.refl
                                                                    (C.Zone (X q115).wire) ((X q115).den)) (X q116) (eq_of_heq q117)
                                                                  have q120 := RichMeta.Knot.plug (OnKernel.all q119) (@Petit.knotted I _ _ _ X hx)
                                                                  have q125 := fun (q121 : NSA.Obj.El I) (q122 : NSA.Obj.El I) (q123 : Y q121 ≍ Y q122) => @Eq.ndrec (HX.Obj C) (Y q121) (fun self' => (Y q121).den ≍ self'.den) (@HEq.refl
                                                                    (C.Zone (Y q121).wire) ((Y q121).den)) (Y q122) (eq_of_heq q123)
                                                                  have q126 := RichMeta.Knot.plug (OnKernel.all q125) (@Petit.knotted I _ _ _ Y hy)
                                                                  have q127 := RichMeta.Knot.plug (RichMeta.Knot.plug q114 q120) q126
                                                                  have q148 := fun (q128 : Probe) => have q146 := (fun (q129 : Probe) (q130 : NSA.Obj.El (Arr q129.obj q128.obj)) (q131 : NSA.Obj.El q129.obj → NSA.Obj.El I)
                                                                    (q132 : Plot q131) => have q133 := (@Knobs.Coherent.legal_prod _ (@Sig.coherent G κ) q129 :); have q134 := (Plot.app (@legal_wire G κ C q129) (Plot.app
                                                                    (Petit.legal hx q129) q132) :); have q135 := (Plot.app (@legal_wire G κ C q129) (Plot.app (Petit.legal hy q129) q132) :); have q136 := (Plot.app (@Obj.legal_mk G κ C q129)
                                                                    (Plot.app (Plot.app q133 q134) q135) :); have q137 := (Plot.app (Plot.app (@Zone.legal_prod G κ C q129) q134) q135 :); have q138 := (Plot.app (@legal_num G κ C q129)
                                                                    (Plot.app (Petit.legal hx q129) q132) :); have q139 := (Plot.app (Plot.app q137 q138) (@Plot.app q129 _ _ _ _ _ _ _ (@legal_num G κ C q129) _ (Plot.app
                                                                    (Petit.legal hy q129) q132)) :); have q140 := (Plot.app (@legal_den G κ C q129) (Plot.app (Petit.legal hx q129) q132) :); have q141 := (Plot.app (Plot.app q137 q140)
                                                                    (@Plot.app q129 _ _ _ _ _ _ _ (@legal_den G κ C q129) _ (Plot.app (Petit.legal hy q129) q132)) :); have q144 := (fun (q142 : NSA.Obj.El q129.obj) =>
                                                                    @Obj.prod._proof_1 G κ C (X (q131 q142)) (Y (q131 q142)) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q136 q139) q141) q144 (@plot_proof q129 _ q144) :) :);
                                                                    (@plot_fun q128 (fun i => NSA.Obj.El I) (fun i x => HX.Obj C) (internalSpace Dyn) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G κ C)
                                                                       (@zoneSpace G κ C))) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i i_1 =>
                                                                       { wire := Knobs.prod (X i_1).wire (Y i_1).wire, num := Zone.prod (X i_1).num (Y i_1).num, den := Zone.prod (X i_1).den (Y i_1).den, le := q24 (X i_1) (Y i_1) }) q146 :)
                                                                  have q149 := Petit.of_knotted (RichMeta.Knot.plug q89 q127) q148
                                                                  have q160 := fun (q150 : NSA.Obj.El I) (q151 : NSA.Obj.El I) (q152 : (X q150).wire ≍ (X q151).wire) (q153 : (Y q150).wire ≍ (Y q151).wire) => have q158 := (fun
                                                                    (q154 : q4.Wire) (q155 : q4.Wire) (q156 : q154 = q155) => @Eq.ndrec q4.Wire q154 (fun B' => Knobs.inl (X q150).wire q154 ≍ Knobs.inl (X q150).wire B')
                                                                    (@HEq.refl _ _) q155 q156 :); (@Eq.ndrec q4.Wire ((X q150).wire) (fun A' => ∀ (B B' : q4.Wire), B = B' → Knobs.inl (X q150).wire B ≍ Knobs.inl A' B') q158 ((X q151).wire)
                                                                                                     (eq_of_heq q152) ((Y q150).wire) ((Y q151).wire) (eq_of_heq q153) :)
                                                                  have q161 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q160) q43) q49
                                                                  have q172 := fun (q162 : Probe) => have q170 := (fun (q163 : Probe) (q164 : NSA.Obj.El (Arr q163.obj q162.obj)) (q165 : NSA.Obj.El q163.obj → NSA.Obj.El I)
                                                                    (q166 : Plot q165) => have q167 := (@Knobs.Coherent.legal_inl _ (@Sig.coherent G κ) q163 :); have q168 := (Plot.app (@legal_wire G κ C q163) (Plot.app
                                                                    (Petit.legal hx q163) q166) :); have q169 := (Plot.app (@legal_wire G κ C q163) (Plot.app (Petit.legal hy q163) q166) :); (Plot.app (Plot.app q167 q168) q169 :) :);
                                                                    (@plot_fun q162 (fun i => NSA.Obj.El I) (fun i x => q4.Arr (X x).wire (Knobs.prod (X x).wire (Y x).wire)) (internalSpace Dyn) (internalSpace Dyn) (fun i =>
                                                                       instLawElInternalSpaceDyn I) (fun i x => q4.arrLaw (X x).wire (Knobs.prod (X x).wire (Y x).wire)) (fun i i_1 => Knobs.inl (X i_1).wire (Y i_1).wire) q170 :)
                                                                  have q174 := fun (q173 : NSA.Obj.El I) => @Descends.inl G κ C (X q173) (Y q173)
                                                                  exact @Descends.rich_pull _ _ _ qi1 _ _ _ _ hx q149 hr _ (Petit.of_knotted q161 q172) q174)

include hu in
theorem rich_relImage : Richly (fun i => (R i).relImage (U i)) := by unfold relImage; (set_option backward.isDefEq.respectTransparency false in
                                                                                       rename_i qi1
                                                                                       have q12 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) (q3 : Obj.Sub (Y q1) ≍ Obj.Sub (Y q2)) (q4 : HEq (α := Top (Obj.Sub (Y q1))) instTop (β := Top
                                                                                         (Obj.Sub (Y q2))) instTop) => have q10 := (fun (q5 : Top (Obj.Sub (Y q1))) (q6 : Top (Obj.Sub (Y q1))) (q7 : q5 ≍ q6) => have q8 := (@HEq.refl (Obj.Sub
                                                                                         (Y q1)) (@Top.top (Obj.Sub (Y q1)) q5) :); (@Eq.ndrec (Top (Obj.Sub (Y q1))) q5 (fun (self' : Top (Obj.Sub (Y q1))) => @HEq (Obj.Sub (Y q1)) (@Top.top
                                                                                         (Obj.Sub (Y q1)) q5) (Obj.Sub (Y q1)) ⊤) q8 q6 (eq_of_heq q7) :) :);
                                                                                         (@Eq.ndrec (Type 1) (Obj.Sub (Y q1)) (fun (α' : Type 1) => ∀ (self : Top (Obj.Sub (Y q1))) (self' : Top α'), self ≍ self' → HEq (α := Obj.Sub
                                                                                            (Y q1)) ⊤ (β := α') ⊤) q10 (Obj.Sub (Y q2)) (eq_of_heq q3) instTop instTop q4 :)
                                                                                       have q17 := fun (q13 : NSA.Obj.El I) (q14 : NSA.Obj.El I) (q15 : Y q13 ≍ Y q14) => @Eq.ndrec (HX.Obj C) (Y q13) (fun X' => Obj.Sub (Y q13) ≍ Obj.Sub X')
                                                                                         (@HEq.refl (Type 1) (Obj.Sub (Y q13))) (Y q14) (eq_of_heq q15)
                                                                                       have q18 := RichMeta.Knot.plug (OnKernel.all q17) (@Petit.knotted I _ _ _ Y hy)
                                                                                       have q23 := fun (q19 : NSA.Obj.El I) (q20 : NSA.Obj.El I) (q21 : Y q19 ≍ Y q20) => @Eq.ndrec (HX.Obj C) (Y q19) (fun (X' : HX.Obj C) => HEq (α := Top
                                                                                         (Obj.Sub (Y q19))) instTop (β := Top (Obj.Sub X')) instTop) (@HEq.refl (Top (Obj.Sub (Y q19))) instTop) (Y q20) (eq_of_heq q21)
                                                                                       have q24 := RichMeta.Knot.plug (OnKernel.all q23) (@Petit.knotted I _ _ _ Y hy)
                                                                                       have q25 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q12) q18) q24
                                                                                       have q34 := fun (q26 : Probe) => have q32 := (fun (q27 : Probe) (q28 : NSA.Obj.El (Arr q27.obj q26.obj)) (q29 : NSA.Obj.El q27.obj → NSA.Obj.El I)
                                                                                         (q30 : Plot q29) => Plot.app (@legal_top G κ C q27) (Plot.app (Petit.legal hy q27) q30) :);
                                                                                         (@plot_fun q26 (fun i => NSA.Obj.El I) (fun i x => Obj.Sub (Y x)) (internalSpace Dyn) C.zoneSpace (fun i => instLawElInternalSpaceDyn I) (fun i x =>
                                                                                            instLawZoneSpace) (fun i i_1 => ⊤) q32 :)
                                                                                       have q35 := @rich_petit _ _ _ qi1 _ _ _ hy (Petit.of_knotted q25 q34)
                                                                                       have q36 := @rich_inf _ _ _ qi1 _ _ _ _ hr (@rich_prod _ _ _ qi1 _ _ _ _ _ hu q35)
                                                                                       exact @rich_range _ _ _ qi1 _ _ _ hx hy _ q36)

include hv in
theorem rich_relPreimage : Richly (fun i => (R i).relPreimage (V i)) := by
  unfold relPreimage; (set_option backward.isDefEq.respectTransparency false in
                       rename_i qi1
                       have q12 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) (q3 : Obj.Sub (X q1) ≍ Obj.Sub (X q2)) (q4 : HEq (α := Top (Obj.Sub (X q1))) instTop (β := Top (Obj.Sub (X q2))) instTop) => have q10 := (fun (q5 : Top (Obj.Sub
                         (X q1))) (q6 : Top (Obj.Sub (X q1))) (q7 : q5 ≍ q6) => have q8 := (@HEq.refl (Obj.Sub (X q1)) (@Top.top (Obj.Sub (X q1)) q5) :); (@Eq.ndrec (Top (Obj.Sub (X q1))) q5 (fun (self' : Top (Obj.Sub (X q1))) => @HEq
                         (Obj.Sub (X q1)) (@Top.top (Obj.Sub (X q1)) q5) (Obj.Sub (X q1)) ⊤) q8 q6 (eq_of_heq q7) :) :);
                         (@Eq.ndrec (Type 1) (Obj.Sub (X q1)) (fun (α' : Type 1) => ∀ (self : Top (Obj.Sub (X q1))) (self' : Top α'), self ≍ self' → HEq (α := Obj.Sub (X q1)) ⊤ (β := α') ⊤) q10 (Obj.Sub (X q2))
                            (eq_of_heq q3) instTop instTop q4 :)
                       have q17 := fun (q13 : NSA.Obj.El I) (q14 : NSA.Obj.El I) (q15 : X q13 ≍ X q14) => @Eq.ndrec (HX.Obj C) (X q13) (fun X' => Obj.Sub (X q13) ≍ Obj.Sub X') (@HEq.refl (Type 1) (Obj.Sub (X q13))) (X q14) (eq_of_heq q15)
                       have q18 := RichMeta.Knot.plug (OnKernel.all q17) (@Petit.knotted I _ _ _ X hx)
                       have q23 := fun (q19 : NSA.Obj.El I) (q20 : NSA.Obj.El I) (q21 : X q19 ≍ X q20) => @Eq.ndrec (HX.Obj C) (X q19) (fun (X' : HX.Obj C) => HEq (α := Top (Obj.Sub (X q19))) instTop (β := Top (Obj.Sub X')) instTop)
                         (@HEq.refl (Top (Obj.Sub (X q19))) instTop) (X q20) (eq_of_heq q21)
                       have q24 := RichMeta.Knot.plug (OnKernel.all q23) (@Petit.knotted I _ _ _ X hx)
                       have q25 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q12) q18) q24
                       have q34 := fun (q26 : Probe) => have q32 := (fun (q27 : Probe) (q28 : NSA.Obj.El (Arr q27.obj q26.obj)) (q29 : NSA.Obj.El q27.obj → NSA.Obj.El I) (q30 : Plot q29) => Plot.app (@legal_top G κ C q27) (Plot.app
                         (Petit.legal hx q27) q30) :); (@plot_fun q26 (fun i => NSA.Obj.El I) (fun i x => Obj.Sub (X x)) (internalSpace Dyn) C.zoneSpace (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawZoneSpace) (fun i i_1 =>
                                                          ⊤) q32 :)
                       have q35 := @rich_petit _ _ _ qi1 _ _ _ hx (Petit.of_knotted q25 q34)
                       have q36 := @rich_inf _ _ _ qi1 _ _ _ _ hr (@rich_prod _ _ _ qi1 _ _ _ _ _ q35 hv)
                       exact @rich_dom _ _ _ qi1 _ _ _ hx hy _ q36)

include hz

theorem rich_after {S : ∀ i, (Y i ×ₕ Z i).Sub} (hs : Richly S) :
    Richly (fun i => (S i).after (R i)) := by unfold after; (set_option backward.isDefEq.respectTransparency false in
                                                             rename_i qi1
                                                             have q24 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) (q3 : Knobs.prod (X q1).wire (Obj.prod (Y q1) (Z q1)).wire ≍ Knobs.prod (X q2).wire (Obj.prod (Y q2) (Z q2)).wire)
                                                               (q4 : Zone.prod (X q1).num (Obj.prod (Y q1) (Z q1)).num ≍ Zone.prod (X q2).num (Obj.prod (Y q2) (Z q2)).num) (q5 : Zone.prod (X q1).den (Obj.prod (Y q1) (Z q1)).den ≍ Zone.prod
                                                               (X q2).den (Obj.prod (Y q2) (Z q2)).den) => have q20 := (fun (q6 : C.Zone (Knobs.prod (X q1).wire (Obj.prod (Y q1) (Z q1)).wire)) (q7 : C.Zone (Knobs.prod (X q1).wire (Obj.prod
                                                               (Y q1) (Z q1)).wire)) (q8 : q6 ≍ q7) => have q18 := (fun (q9 : C.Zone (Knobs.prod (X q1).wire (Obj.prod (Y q1) (Z q1)).wire)) (q10 : C.Zone (Knobs.prod (X q1).wire (Obj.prod
                                                               (Y q1) (Z q1)).wire)) (q11 : q9 ≍ q10) => have q16 := (fun (q12 : q9 ≤ q6) (q13 : q9 ≤ q6) (q14 : q12 ≍ q13) => @Eq.ndrec _ q12 (fun (le' : q9 ≤ q6) =>
                                                               { wire := Knobs.prod (X q1).wire (Obj.prod (Y q1)
                                                                   (Z q1)).wire, num := q6, den := q9, le := q12 : HX.Obj C } ≍ { wire := Knobs.prod (X q1).wire (Obj.prod (Y q1) (Z q1)).wire, num := q6, den := q9, le := le' : HX.Obj C })
                                                               (@HEq.refl _ _) q13 (@eq_of_heq _ q12 q13 q14) :); (@Eq.ndrec _ _ (fun (den' : C.Zone (Knobs.prod (X q1).wire (Obj.prod (Y q1) (Z q1)).wire)) => ∀ (le : q9 ≤ q6)
                                                               (le' : den' ≤ q6), le ≍ le' → { wire := Knobs.prod (X q1).wire (Obj.prod (Y q1)
                                                                                                 (Z q1)).wire, num := q6, den := q9, le := le : HX.Obj C } ≍ { wire := Knobs.prod (X q1).wire (Obj.prod (Y q1) (Z q1)).wire, num := q6, den := den', le := le' : HX.Obj C }) q16 _
                                                               (@eq_of_heq _ q9 q10 q11) :) :); (@Eq.ndrec _ _ (fun (num' : C.Zone (Knobs.prod (X q1).wire (Obj.prod (Y q1) (Z q1)).wire)) => ∀ (den den' : C.Zone (Knobs.prod (X q1).wire
                                                               (Obj.prod (Y q1) (Z q1)).wire)), den ≍ den' → ∀ (le : den ≤ q6)
                                                               (le' : den' ≤ num'), le ≍ le' → { wire := Knobs.prod (X q1).wire (Obj.prod (Y q1)
                                                                                                   (Z q1)).wire, num := q6, den := den, le := le : HX.Obj C } ≍ { wire := Knobs.prod (X q1).wire (Obj.prod (Y q1) (Z q1)).wire, num := num', den := den', le := le' : HX.Obj C }) q18 _
                                                               (@eq_of_heq _ q6 q7 q8) :) :); have q21 := (@Obj.prod._proof_1 G κ C (X q1) (Obj.prod (Y q1) (Z q1)) :); have q22 := (@Obj.prod._proof_1 G κ C (X q2) (Obj.prod (Y q2)
                                                               (Z q2)) :); (@Eq.ndrec κ.Wire (Knobs.prod (X q1).wire (Obj.prod (Y q1) (Z q1)).wire) (fun (wire' : κ.Wire) => ∀ (num : C.Zone (Knobs.prod (X q1).wire (Obj.prod (Y q1)
                                                                              (Z q1)).wire)) (num' : C.Zone wire'), num ≍ num' → ∀ (den : C.Zone (Knobs.prod (X q1).wire (Obj.prod (Y q1) (Z q1)).wire))
                                                                              (den' : C.Zone wire'), den ≍ den' → ∀ (le : den ≤ num)
                                                                              (le' : den' ≤ num'), le ≍ le' → { wire := Knobs.prod (X q1).wire (Obj.prod (Y q1)
                                                                                                                  (Z q1)).wire, num := num, den := den, le := le : HX.Obj C } ≍ { wire := wire', num := num', den := den', le := le' : HX.Obj C }) q20
                                                                              (Knobs.prod (X q2).wire (Obj.prod (Y q2) (Z q2)).wire) (@eq_of_heq _ _ _ q3) (Zone.prod (X q1).num (Obj.prod (Y q1) (Z q1)).num) (Zone.prod (X q2).num (Obj.prod
                                                                              (Y q2) (Z q2)).num) q4 (Zone.prod (X q1).den (Obj.prod (Y q1) (Z q1)).den) (Zone.prod (X q2).den (Obj.prod (Y q2) (Z q2)).den) q5 q21 q22
                                                                              (@RichMeta.Knot.proof _ _ q21 q22) :)
                                                             have q35 := fun (q25 : NSA.Obj.El I) (q26 : NSA.Obj.El I) (q27 : (X q25).wire ≍ (X q26).wire) (q28 : (Obj.prod (Y q25) (Z q25)).wire ≍ (Obj.prod (Y q26) (Z q26)).wire) =>
                                                               have q33 := (fun (q29 : κ.Wire) (q30 : κ.Wire) (q31 : q29 = q30) => @Eq.ndrec _ q29 (fun a' => Knobs.prod (X q25).wire q29 ≍ Knobs.prod (X q25).wire a') (@HEq.refl κ.Wire
                                                               (Knobs.prod (X q25).wire q29)) q30 q31 :); (@Eq.ndrec κ.Wire ((X q25).wire) (fun a' => ∀ (a a'_1 : κ.Wire), a = a'_1 → Knobs.prod (X q25).wire a ≍ Knobs.prod a' a'_1) q33
                                                                                                             ((X q26).wire) (eq_of_heq q27) ((Obj.prod (Y q25) (Z q25)).wire) ((Obj.prod (Y q26) (Z q26)).wire) (eq_of_heq q28) :)
                                                             have q40 := fun (q36 : NSA.Obj.El I) (q37 : NSA.Obj.El I) (q38 : X q36 ≍ X q37) => @Eq.ndrec (HX.Obj C) (X q36) (fun self' => (X q36).wire ≍ self'.wire) (@HEq.refl κ.Wire
                                                               ((X q36).wire)) (X q37) (eq_of_heq q38)
                                                             have q41 := RichMeta.Knot.plug (OnKernel.all q40) (@Petit.knotted I _ _ _ X hx)
                                                             have q52 := fun (q42 : NSA.Obj.El I) (q43 : NSA.Obj.El I) (q44 : (Y q42).wire ≍ (Y q43).wire) (q45 : (Z q42).wire ≍ (Z q43).wire) => have q50 := (fun (q46 : κ.Wire) (q47 : κ.Wire)
                                                               (q48 : q46 = q47) => @Eq.ndrec _ q46 (fun a' => Knobs.prod (Y q42).wire q46 ≍ Knobs.prod (Y q42).wire a') (@HEq.refl κ.Wire (Knobs.prod (Y q42).wire q46)) q47 q48 :);
                                                               (@Eq.ndrec κ.Wire ((Y q42).wire) (fun a' => ∀ (a a'_1 : κ.Wire), a = a'_1 → Knobs.prod (Y q42).wire a ≍ Knobs.prod a' a'_1) q50 ((Y q43).wire) (eq_of_heq q44) ((Z q42).wire)
                                                                  ((Z q43).wire) (eq_of_heq q45) :)
                                                             have q57 := fun (q53 : NSA.Obj.El I) (q54 : NSA.Obj.El I) (q55 : Y q53 ≍ Y q54) => @Eq.ndrec (HX.Obj C) (Y q53) (fun self' => (Y q53).wire ≍ self'.wire) (@HEq.refl κ.Wire
                                                               ((Y q53).wire)) (Y q54) (eq_of_heq q55)
                                                             have q58 := RichMeta.Knot.plug (OnKernel.all q57) (@Petit.knotted I _ _ _ Y hy)
                                                             have q63 := fun (q59 : NSA.Obj.El I) (q60 : NSA.Obj.El I) (q61 : Z q59 ≍ Z q60) => @Eq.ndrec (HX.Obj C) (Z q59) (fun self' => (Z q59).wire ≍ self'.wire) (@HEq.refl κ.Wire
                                                               ((Z q59).wire)) (Z q60) (eq_of_heq q61)
                                                             have q64 := RichMeta.Knot.plug (OnKernel.all q63) (@Petit.knotted I _ _ _ Z hz)
                                                             have q65 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q52) q58) q64
                                                             have q76 := fun (q66 : Probe) => have q74 := (fun (q67 : Probe) (q68 : NSA.Obj.El (Arr q67.obj q66.obj)) (q69 : NSA.Obj.El q67.obj → NSA.Obj.El I) (q70 : Plot q69) =>
                                                               have q71 := (@Knobs.Coherent.legal_prod _ (@Sig.coherent G κ) q67 :); have q72 := (Plot.app (@legal_wire G κ C q67) (Plot.app (Petit.legal hy q67) q70) :); have q73 := (Plot.app
                                                               (@legal_wire G κ C q67) (Plot.app (Petit.legal hz q67) q70) :); (Plot.app (Plot.app q71 q72) q73 :) :);
                                                               (@plot_fun q66 (fun i => NSA.Obj.El I) (fun i x => κ.Wire) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x => κ.wireLaw) (fun i i_1 =>
                                                                  Knobs.prod (Y i_1).wire (Z i_1).wire) q74 :)
                                                             have q77 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q35) q41) (Petit.knotted (Petit.of_knotted q65 q76))
                                                             have q101 := fun (q78 : NSA.Obj.El I) (q79 : NSA.Obj.El I) (q80 : (X q78).wire ≍ (X q79).wire) (q81 : (Obj.prod (Y q78) (Z q78)).wire ≍ (Obj.prod (Y q79) (Z q79)).wire)
                                                               (q82 : (X q78).num ≍ (X q79).num) (q83 : (Obj.prod (Y q78) (Z q78)).num ≍ (Obj.prod (Y q79) (Z q79)).num) => have q99 := (fun (q84 : κ.Wire) (q85 : κ.Wire) (q86 : q84 = q85) =>
                                                               have q97 := (fun (q87 : C.Zone (X q78).wire) (q88 : C.Zone (X q78).wire) (q89 : q87 ≍ q88) => have q95 := (fun (q90 : C.Zone q84) (q91 : C.Zone q84) (q92 : q90 ≍ q91) =>
                                                               have q93 := (@HEq.refl (C.Zone (Knobs.prod (X q78).wire q84)) (Zone.prod q87 q90) :); (@Eq.ndrec (C.Zone q84) q90 (fun V' => Zone.prod q87 q90 ≍ Zone.prod q87 V') q93 q91
                                                               (eq_of_heq q92) :) :); (@Eq.ndrec _ _ (fun U' => ∀ (V V' : C.Zone q84), V ≍ V' → Zone.prod q87 V ≍ Zone.prod U' V') q95 _ (eq_of_heq q89) :) :); (@Eq.ndrec _ _ (fun B' =>
                                                               ∀ (U U' : C.Zone (X q78).wire), U ≍ U' → ∀ (V : C.Zone q84) (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q97 _ q86 :) :);
                                                               (@Eq.ndrec κ.Wire ((X q78).wire) (fun A' => ∀ (B B' : κ.Wire), B = B' → ∀ (U : C.Zone (X q78).wire) (U' : C.Zone A'), U ≍ U' → ∀ (V : C.Zone B)
                                                                  (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q99 ((X q79).wire) (eq_of_heq q80) ((Obj.prod (Y q78) (Z q78)).wire) ((Obj.prod (Y q79) (Z q79)).wire)
                                                                  (eq_of_heq q81) ((X q78).num) ((X q79).num) q82 ((Obj.prod (Y q78) (Z q78)).num) ((Obj.prod (Y q79) (Z q79)).num) q83 :)
                                                             have q102 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q101) q41) (Petit.knotted (Petit.of_knotted q65 q76))
                                                             have q107 := fun (q103 : NSA.Obj.El I) (q104 : NSA.Obj.El I) (q105 : X q103 ≍ X q104) => @Eq.ndrec (HX.Obj C) (X q103) (fun self' => (X q103).num ≍ self'.num) (@HEq.refl (C.Zone
                                                               (X q103).wire) ((X q103).num)) (X q104) (eq_of_heq q105)
                                                             have q108 := RichMeta.Knot.plug (OnKernel.all q107) (@Petit.knotted I _ _ _ X hx)
                                                             have q132 := fun (q109 : NSA.Obj.El I) (q110 : NSA.Obj.El I) (q111 : (Y q109).wire ≍ (Y q110).wire) (q112 : (Z q109).wire ≍ (Z q110).wire) (q113 : (Y q109).num ≍ (Y q110).num)
                                                               (q114 : (Z q109).num ≍ (Z q110).num) => have q130 := (fun (q115 : κ.Wire) (q116 : κ.Wire) (q117 : q115 = q116) => have q128 := (fun (q118 : C.Zone (Y q109).wire) (q119 : C.Zone
                                                               (Y q109).wire) (q120 : q118 ≍ q119) => have q126 := (fun (q121 : C.Zone q115) (q122 : C.Zone q115) (q123 : q121 ≍ q122) => have q124 := (@HEq.refl (C.Zone (Knobs.prod
                                                               (Y q109).wire q115)) (Zone.prod q118 q121) :); (@Eq.ndrec (C.Zone q115) q121 (fun V' => Zone.prod q118 q121 ≍ Zone.prod q118 V') q124 q122 (eq_of_heq q123) :) :); (@Eq.ndrec _ _
                                                               (fun U' => ∀ (V V' : C.Zone q115), V ≍ V' → Zone.prod q118 V ≍ Zone.prod U' V') q126 _ (eq_of_heq q120) :) :); (@Eq.ndrec _ _ (fun B' => ∀ (U U' : C.Zone
                                                               (Y q109).wire), U ≍ U' → ∀ (V : C.Zone q115) (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q128 _ q117 :) :);
                                                               (@Eq.ndrec κ.Wire ((Y q109).wire) (fun A' => ∀ (B B' : κ.Wire), B = B' → ∀ (U : C.Zone (Y q109).wire) (U' : C.Zone A'), U ≍ U' → ∀ (V : C.Zone B)
                                                                  (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q130 ((Y q110).wire) (eq_of_heq q111) ((Z q109).wire) ((Z q110).wire) (eq_of_heq q112) ((Y q109).num)
                                                                  ((Y q110).num) q113 ((Z q109).num) ((Z q110).num) q114 :)
                                                             have q133 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q132) q58) q64
                                                             have q138 := fun (q134 : NSA.Obj.El I) (q135 : NSA.Obj.El I) (q136 : Y q134 ≍ Y q135) => @Eq.ndrec (HX.Obj C) (Y q134) (fun self' => (Y q134).num ≍ self'.num) (@HEq.refl (C.Zone
                                                               (Y q134).wire) ((Y q134).num)) (Y q135) (eq_of_heq q136)
                                                             have q139 := RichMeta.Knot.plug (OnKernel.all q138) (@Petit.knotted I _ _ _ Y hy)
                                                             have q144 := fun (q140 : NSA.Obj.El I) (q141 : NSA.Obj.El I) (q142 : Z q140 ≍ Z q141) => @Eq.ndrec (HX.Obj C) (Z q140) (fun self' => (Z q140).num ≍ self'.num) (@HEq.refl (C.Zone
                                                               (Z q140).wire) ((Z q140).num)) (Z q141) (eq_of_heq q142)
                                                             have q145 := RichMeta.Knot.plug (OnKernel.all q144) (@Petit.knotted I _ _ _ Z hz)
                                                             have q146 := RichMeta.Knot.plug (RichMeta.Knot.plug q133 q139) q145
                                                             have q159 := fun (q147 : Probe) => have q157 := (fun (q148 : Probe) (q149 : NSA.Obj.El (Arr q148.obj q147.obj)) (q150 : NSA.Obj.El q148.obj → NSA.Obj.El I) (q151 : Plot q150) =>
                                                               have q152 := (Plot.app (@legal_wire G κ C q148) (Plot.app (Petit.legal hy q148) q151) :); have q153 := (Plot.app (@legal_wire G κ C q148) (Plot.app
                                                               (Petit.legal hz q148) q151) :); have q154 := (Plot.app (Plot.app (@Zone.legal_prod G κ C q148) q152) q153 :); have q155 := (Plot.app (@legal_num G κ C q148) (Plot.app
                                                               (Petit.legal hy q148) q151) :); (Plot.app (Plot.app q154 q155) (@Plot.app q148 _ _ _ _ _ _ _ (@legal_num G κ C q148) _ (Plot.app (Petit.legal hz q148) q151)) :) :);
                                                               (@plot_fun q147 (fun i => NSA.Obj.El I) (fun i x => C.Zone (Knobs.prod (Y x).wire (Z x).wire)) (internalSpace Dyn) C.zoneSpace (fun i => instLawElInternalSpaceDyn I) (fun i x =>
                                                                  C.zoneLaw (Knobs.prod (Y x).wire (Z x).wire)) (fun i i_1 => Zone.prod (Y i_1).num (Z i_1).num) q157 :)
                                                             have q160 := RichMeta.Knot.plug (RichMeta.Knot.plug q102 q108) (Petit.knotted (Petit.of_knotted q146 q159))
                                                             have q161 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q24) q77) q160
                                                             have q185 := fun (q162 : NSA.Obj.El I) (q163 : NSA.Obj.El I) (q164 : (X q162).wire ≍ (X q163).wire) (q165 : (Obj.prod (Y q162) (Z q162)).wire ≍ (Obj.prod (Y q163) (Z q163)).wire)
                                                               (q166 : (X q162).den ≍ (X q163).den) (q167 : (Obj.prod (Y q162) (Z q162)).den ≍ (Obj.prod (Y q163) (Z q163)).den) => have q183 := (fun (q168 : κ.Wire) (q169 : κ.Wire)
                                                               (q170 : q168 = q169) => have q181 := (fun (q171 : C.Zone (X q162).wire) (q172 : C.Zone (X q162).wire) (q173 : q171 ≍ q172) => have q179 := (fun (q174 : C.Zone q168)
                                                               (q175 : C.Zone q168) (q176 : q174 ≍ q175) => have q177 := (@HEq.refl (C.Zone (Knobs.prod (X q162).wire q168)) (Zone.prod q171 q174) :); (@Eq.ndrec (C.Zone q168) q174 (fun V' =>
                                                               Zone.prod q171 q174 ≍ Zone.prod q171 V') q177 q175 (eq_of_heq q176) :) :); (@Eq.ndrec _ _ (fun U' => ∀ (V V' : C.Zone q168), V ≍ V' → Zone.prod q171 V ≍ Zone.prod U' V') q179 _
                                                               (eq_of_heq q173) :) :); (@Eq.ndrec _ _ (fun B' => ∀ (U U' : C.Zone (X q162).wire), U ≍ U' → ∀ (V : C.Zone q168)
                                                               (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q181 _ q170 :) :);
                                                               (@Eq.ndrec κ.Wire ((X q162).wire) (fun A' => ∀ (B B' : κ.Wire), B = B' → ∀ (U : C.Zone (X q162).wire) (U' : C.Zone A'), U ≍ U' → ∀ (V : C.Zone B)
                                                                  (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q183 ((X q163).wire) (eq_of_heq q164) ((Obj.prod (Y q162) (Z q162)).wire) ((Obj.prod (Y q163) (Z q163)).wire)
                                                                  (eq_of_heq q165) ((X q162).den) ((X q163).den) q166 ((Obj.prod (Y q162) (Z q162)).den) ((Obj.prod (Y q163) (Z q163)).den) q167 :)
                                                             have q186 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q185) q41) (Petit.knotted (Petit.of_knotted q65 q76))
                                                             have q191 := fun (q187 : NSA.Obj.El I) (q188 : NSA.Obj.El I) (q189 : X q187 ≍ X q188) => @Eq.ndrec (HX.Obj C) (X q187) (fun self' => (X q187).den ≍ self'.den) (@HEq.refl (C.Zone
                                                               (X q187).wire) ((X q187).den)) (X q188) (eq_of_heq q189)
                                                             have q192 := RichMeta.Knot.plug (OnKernel.all q191) (@Petit.knotted I _ _ _ X hx)
                                                             have q216 := fun (q193 : NSA.Obj.El I) (q194 : NSA.Obj.El I) (q195 : (Y q193).wire ≍ (Y q194).wire) (q196 : (Z q193).wire ≍ (Z q194).wire) (q197 : (Y q193).den ≍ (Y q194).den)
                                                               (q198 : (Z q193).den ≍ (Z q194).den) => have q214 := (fun (q199 : κ.Wire) (q200 : κ.Wire) (q201 : q199 = q200) => have q212 := (fun (q202 : C.Zone (Y q193).wire) (q203 : C.Zone
                                                               (Y q193).wire) (q204 : q202 ≍ q203) => have q210 := (fun (q205 : C.Zone q199) (q206 : C.Zone q199) (q207 : q205 ≍ q206) => have q208 := (@HEq.refl (C.Zone (Knobs.prod
                                                               (Y q193).wire q199)) (Zone.prod q202 q205) :); (@Eq.ndrec (C.Zone q199) q205 (fun V' => Zone.prod q202 q205 ≍ Zone.prod q202 V') q208 q206 (eq_of_heq q207) :) :); (@Eq.ndrec _ _
                                                               (fun U' => ∀ (V V' : C.Zone q199), V ≍ V' → Zone.prod q202 V ≍ Zone.prod U' V') q210 _ (eq_of_heq q204) :) :); (@Eq.ndrec _ _ (fun B' => ∀ (U U' : C.Zone
                                                               (Y q193).wire), U ≍ U' → ∀ (V : C.Zone q199) (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q212 _ q201 :) :);
                                                               (@Eq.ndrec κ.Wire ((Y q193).wire) (fun A' => ∀ (B B' : κ.Wire), B = B' → ∀ (U : C.Zone (Y q193).wire) (U' : C.Zone A'), U ≍ U' → ∀ (V : C.Zone B)
                                                                  (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q214 ((Y q194).wire) (eq_of_heq q195) ((Z q193).wire) ((Z q194).wire) (eq_of_heq q196) ((Y q193).den)
                                                                  ((Y q194).den) q197 ((Z q193).den) ((Z q194).den) q198 :)
                                                             have q217 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q216) q58) q64
                                                             have q222 := fun (q218 : NSA.Obj.El I) (q219 : NSA.Obj.El I) (q220 : Y q218 ≍ Y q219) => @Eq.ndrec (HX.Obj C) (Y q218) (fun self' => (Y q218).den ≍ self'.den) (@HEq.refl (C.Zone
                                                               (Y q218).wire) ((Y q218).den)) (Y q219) (eq_of_heq q220)
                                                             have q223 := RichMeta.Knot.plug (OnKernel.all q222) (@Petit.knotted I _ _ _ Y hy)
                                                             have q228 := fun (q224 : NSA.Obj.El I) (q225 : NSA.Obj.El I) (q226 : Z q224 ≍ Z q225) => @Eq.ndrec (HX.Obj C) (Z q224) (fun self' => (Z q224).den ≍ self'.den) (@HEq.refl (C.Zone
                                                               (Z q224).wire) ((Z q224).den)) (Z q225) (eq_of_heq q226)
                                                             have q229 := RichMeta.Knot.plug (OnKernel.all q228) (@Petit.knotted I _ _ _ Z hz)
                                                             have q230 := RichMeta.Knot.plug (RichMeta.Knot.plug q217 q223) q229
                                                             have q243 := fun (q231 : Probe) => have q241 := (fun (q232 : Probe) (q233 : NSA.Obj.El (Arr q232.obj q231.obj)) (q234 : NSA.Obj.El q232.obj → NSA.Obj.El I) (q235 : Plot q234) =>
                                                               have q236 := (Plot.app (@legal_wire G κ C q232) (Plot.app (Petit.legal hy q232) q235) :); have q237 := (Plot.app (@legal_wire G κ C q232) (Plot.app
                                                               (Petit.legal hz q232) q235) :); have q238 := (Plot.app (Plot.app (@Zone.legal_prod G κ C q232) q236) q237 :); have q239 := (Plot.app (@legal_den G κ C q232) (Plot.app
                                                               (Petit.legal hy q232) q235) :); (Plot.app (Plot.app q238 q239) (@Plot.app q232 _ _ _ _ _ _ _ (@legal_den G κ C q232) _ (Plot.app (Petit.legal hz q232) q235)) :) :);
                                                               (@plot_fun q231 (fun i => NSA.Obj.El I) (fun i x => C.Zone (Knobs.prod (Y x).wire (Z x).wire)) (internalSpace Dyn) C.zoneSpace (fun i => instLawElInternalSpaceDyn I) (fun i x =>
                                                                  C.zoneLaw (Knobs.prod (Y x).wire (Z x).wire)) (fun i i_1 => Zone.prod (Y i_1).den (Z i_1).den) q241 :)
                                                             have q244 := RichMeta.Knot.plug (RichMeta.Knot.plug q186 q192) (Petit.knotted (Petit.of_knotted q230 q243))
                                                             have q266 := @Obj.prod._proof_1 G κ C
                                                             have q268 := fun (q245 : Probe) => have q265 := (fun (q246 : Probe) (q247 : NSA.Obj.El (Arr q246.obj q245.obj)) (q248 : NSA.Obj.El q246.obj → NSA.Obj.El I) (q249 : Plot q248) =>
                                                               have q250 := (@Knobs.Coherent.legal_prod _ (@Sig.coherent G κ) q246 :); have q251 := (Plot.app (@legal_wire G κ C q246) (Plot.app (Petit.legal hx q246) q249) :);
                                                               have q252 := (Plot.app (@Obj.legal_prod G κ C q246) (Plot.app (Petit.legal hy q246) q249) :); have q253 := (Plot.app q252 (Plot.app (Petit.legal hz q246) q249) :);
                                                               have q254 := (Plot.app (Plot.app q250 q251) (Plot.app (@legal_wire G κ C q246) q253) :); have q255 := (Plot.app (Plot.app (@Zone.legal_prod G κ C q246) q251) (Plot.app
                                                               (@legal_wire G κ C q246) q253) :); have q256 := (Plot.app (@legal_num G κ C q246) (Plot.app (Petit.legal hx q246) q249) :); have q257 := (Plot.app (Plot.app q255 q256)
                                                               (@Plot.app q246 _ _ _ _ _ _ _ (@legal_num G κ C q246) _ q253) :); have q258 := (Plot.app (Plot.app (@Obj.legal_mk G κ C q246) q254) q257 :); have q259 := (Plot.app
                                                               (@legal_den G κ C q246) (Plot.app (Petit.legal hx q246) q249) :); have q260 := (Plot.app (Plot.app q255 q259) (@Plot.app q246 _ _ _ _ _ _ _ (@legal_den G κ C q246) _ q253) :);
                                                               have q263 := (fun (q261 : NSA.Obj.El q246.obj) => @Obj.prod._proof_1 G κ C (X (q248 q261)) (Obj.prod (Y (q248 q261)) (Z (q248 q261))) :); (@Plot.app _ _ _ _ _ _ _ _
                                                               (Plot.app q258 q260) q263 (@plot_proof q246 _ q263) :) :);
                                                               (@plot_fun q245 (fun i => NSA.Obj.El I) (fun i x => HX.Obj C) (internalSpace Dyn) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G κ C)
                                                                  (@zoneSpace G κ C))) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i i_1 =>
                                                                  { wire := Knobs.prod (X i_1).wire (Obj.prod (Y i_1) (Z i_1)).wire, num := Zone.prod (X i_1).num (Obj.prod (Y i_1) (Z i_1)).num, den := Zone.prod (X i_1).den (Obj.prod (Y i_1)
                                                                      (Z i_1)).den, le := q266 (X i_1) (Obj.prod (Y i_1) (Z i_1)) }) q265 :)
                                                             have q269 := Petit.of_knotted (RichMeta.Knot.plug q161 q244) q268
                                                             have q291 := fun (q270 : NSA.Obj.El I) (q271 : NSA.Obj.El I) (q272 : Knobs.prod (X q270).wire (Z q270).wire ≍ Knobs.prod (X q271).wire (Z q271).wire) (q273 : Zone.prod
                                                               (X q270).num (Z q270).num ≍ Zone.prod (X q271).num (Z q271).num) (q274 : Zone.prod (X q270).den (Z q270).den ≍ Zone.prod (X q271).den (Z q271).den) => have q289 := (fun
                                                               (q275 : C.Zone (Knobs.prod (X q270).wire (Z q270).wire)) (q276 : C.Zone (Knobs.prod (X q270).wire (Z q270).wire)) (q277 : q275 ≍ q276) => have q287 := (fun (q278 : C.Zone
                                                               (Knobs.prod (X q270).wire (Z q270).wire)) (q279 : C.Zone (Knobs.prod (X q270).wire (Z q270).wire)) (q280 : q278 ≍ q279) => have q285 := (fun (q281 : q278 ≤ q275)
                                                               (q282 : q278 ≤ q275) (q283 : q281 ≍ q282) => @Eq.ndrec _ q281 (fun (le' : q278 ≤ q275) =>
                                                               { wire := Knobs.prod (X q270).wire
                                                                   (Z q270).wire, num := q275, den := q278, le := q281 : HX.Obj C } ≍ { wire := Knobs.prod (X q270).wire (Z q270).wire, num := q275, den := q278, le := le' : HX.Obj C })
                                                               (@HEq.refl _ _) q282 (@eq_of_heq _ q281 q282 q283) :); (@Eq.ndrec _ _ (fun (den' : C.Zone (Knobs.prod (X q270).wire (Z q270).wire)) => ∀ (le : q278 ≤ q275)
                                                               (le' : den' ≤ q275), le ≍ le' → { wire := Knobs.prod (X q270).wire
                                                                                                   (Z q270).wire, num := q275, den := q278, le := le : HX.Obj C } ≍ { wire := Knobs.prod (X q270).wire (Z q270).wire, num := q275, den := den', le := le' : HX.Obj C }) q285 _
                                                               (eq_of_heq q280) :) :); (@Eq.ndrec _ _ (fun (num' : C.Zone (Knobs.prod (X q270).wire (Z q270).wire)) => ∀ (den den' : C.Zone (Knobs.prod (X q270).wire
                                                               (Z q270).wire)), den ≍ den' → ∀ (le : den ≤ q275)
                                                               (le' : den' ≤ num'), le ≍ le' → { wire := Knobs.prod (X q270).wire
                                                                                                   (Z q270).wire, num := q275, den := den, le := le : HX.Obj C } ≍ { wire := Knobs.prod (X q270).wire (Z q270).wire, num := num', den := den', le := le' : HX.Obj C }) q287 _
                                                               (eq_of_heq q277) :) :); (@Eq.ndrec κ.Wire (Knobs.prod (X q270).wire (Z q270).wire) (fun (wire' : κ.Wire) => ∀ (num : C.Zone (Knobs.prod (X q270).wire (Z q270).wire))
                                                                                          (num' : C.Zone wire'), num ≍ num' → ∀ (den : C.Zone (Knobs.prod (X q270).wire (Z q270).wire)) (den' : C.Zone wire'), den ≍ den' → ∀ (le : den ≤ num)
                                                                                          (le' : den' ≤ num'), le ≍ le' → { wire := Knobs.prod (X q270).wire
                                                                                                                              (Z q270).wire, num := num, den := den, le := le : HX.Obj C } ≍ { wire := wire', num := num', den := den', le := le' : HX.Obj C }) q289
                                                                                          (Knobs.prod (X q271).wire (Z q271).wire) (eq_of_heq q272) (Zone.prod (X q270).num (Z q270).num) (Zone.prod (X q271).num (Z q271).num) q273 (Zone.prod
                                                                                          (X q270).den (Z q270).den) (Zone.prod (X q271).den (Z q271).den) q274 (@Obj.prod._proof_1 G κ C (X q270) (Z q270)) (@Obj.prod._proof_1 G κ C (X q271)
                                                                                          (Z q271)) (@RichMeta.Knot.proof _ _ (@Obj.prod._proof_1 G κ C (X q270) (Z q270)) (@Obj.prod._proof_1 G κ C (X q271) (Z q271))) :)
                                                             have q302 := fun (q292 : NSA.Obj.El I) (q293 : NSA.Obj.El I) (q294 : (X q292).wire ≍ (X q293).wire) (q295 : (Z q292).wire ≍ (Z q293).wire) => have q300 := (fun (q296 : κ.Wire)
                                                               (q297 : κ.Wire) (q298 : q296 = q297) => @Eq.ndrec _ q296 (fun a' => Knobs.prod (X q292).wire q296 ≍ Knobs.prod (X q292).wire a') (@HEq.refl κ.Wire (Knobs.prod
                                                               (X q292).wire q296)) q297 q298 :); (@Eq.ndrec κ.Wire ((X q292).wire) (fun a' => ∀ (a a'_1 : κ.Wire), a = a'_1 → Knobs.prod (X q292).wire a ≍ Knobs.prod a' a'_1) q300
                                                                                                     ((X q293).wire) (eq_of_heq q294) ((Z q292).wire) ((Z q293).wire) (eq_of_heq q295) :)
                                                             have q303 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q302) q41) q64
                                                             have q327 := fun (q304 : NSA.Obj.El I) (q305 : NSA.Obj.El I) (q306 : (X q304).wire ≍ (X q305).wire) (q307 : (Z q304).wire ≍ (Z q305).wire) (q308 : (X q304).num ≍ (X q305).num)
                                                               (q309 : (Z q304).num ≍ (Z q305).num) => have q325 := (fun (q310 : κ.Wire) (q311 : κ.Wire) (q312 : q310 = q311) => have q323 := (fun (q313 : C.Zone (X q304).wire) (q314 : C.Zone
                                                               (X q304).wire) (q315 : q313 ≍ q314) => have q321 := (fun (q316 : C.Zone q310) (q317 : C.Zone q310) (q318 : q316 ≍ q317) => have q319 := (@HEq.refl (C.Zone (Knobs.prod
                                                               (X q304).wire q310)) (Zone.prod q313 q316) :); (@Eq.ndrec (C.Zone q310) q316 (fun V' => Zone.prod q313 q316 ≍ Zone.prod q313 V') q319 q317 (eq_of_heq q318) :) :); (@Eq.ndrec _ _
                                                               (fun U' => ∀ (V V' : C.Zone q310), V ≍ V' → Zone.prod q313 V ≍ Zone.prod U' V') q321 _ (eq_of_heq q315) :) :); (@Eq.ndrec _ _ (fun B' => ∀ (U U' : C.Zone
                                                               (X q304).wire), U ≍ U' → ∀ (V : C.Zone q310) (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q323 _ q312 :) :);
                                                               (@Eq.ndrec κ.Wire ((X q304).wire) (fun A' => ∀ (B B' : κ.Wire), B = B' → ∀ (U : C.Zone (X q304).wire) (U' : C.Zone A'), U ≍ U' → ∀ (V : C.Zone B)
                                                                  (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q325 ((X q305).wire) (eq_of_heq q306) ((Z q304).wire) ((Z q305).wire) (eq_of_heq q307) ((X q304).num)
                                                                  ((X q305).num) q308 ((Z q304).num) ((Z q305).num) q309 :)
                                                             have q328 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q327) q41) q64
                                                             have q329 := RichMeta.Knot.plug (RichMeta.Knot.plug q328 q108) q145
                                                             have q330 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q291) q303) q329
                                                             have q354 := fun (q331 : NSA.Obj.El I) (q332 : NSA.Obj.El I) (q333 : (X q331).wire ≍ (X q332).wire) (q334 : (Z q331).wire ≍ (Z q332).wire) (q335 : (X q331).den ≍ (X q332).den)
                                                               (q336 : (Z q331).den ≍ (Z q332).den) => have q352 := (fun (q337 : κ.Wire) (q338 : κ.Wire) (q339 : q337 = q338) => have q350 := (fun (q340 : C.Zone (X q331).wire) (q341 : C.Zone
                                                               (X q331).wire) (q342 : q340 ≍ q341) => have q348 := (fun (q343 : C.Zone q337) (q344 : C.Zone q337) (q345 : q343 ≍ q344) => have q346 := (@HEq.refl (C.Zone (Knobs.prod
                                                               (X q331).wire q337)) (Zone.prod q340 q343) :); (@Eq.ndrec (C.Zone q337) q343 (fun V' => Zone.prod q340 q343 ≍ Zone.prod q340 V') q346 q344 (eq_of_heq q345) :) :); (@Eq.ndrec _ _
                                                               (fun U' => ∀ (V V' : C.Zone q337), V ≍ V' → Zone.prod q340 V ≍ Zone.prod U' V') q348 _ (eq_of_heq q342) :) :); (@Eq.ndrec _ _ (fun B' => ∀ (U U' : C.Zone
                                                               (X q331).wire), U ≍ U' → ∀ (V : C.Zone q337) (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q350 _ q339 :) :);
                                                               (@Eq.ndrec κ.Wire ((X q331).wire) (fun A' => ∀ (B B' : κ.Wire), B = B' → ∀ (U : C.Zone (X q331).wire) (U' : C.Zone A'), U ≍ U' → ∀ (V : C.Zone B)
                                                                  (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q352 ((X q332).wire) (eq_of_heq q333) ((Z q331).wire) ((Z q332).wire) (eq_of_heq q334) ((X q331).den)
                                                                  ((X q332).den) q335 ((Z q331).den) ((Z q332).den) q336 :)
                                                             have q355 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q354) q41) q64
                                                             have q356 := RichMeta.Knot.plug (RichMeta.Knot.plug q355 q192) q229
                                                             have q377 := fun (q357 : Probe) => have q375 := (fun (q358 : Probe) (q359 : NSA.Obj.El (Arr q358.obj q357.obj)) (q360 : NSA.Obj.El q358.obj → NSA.Obj.El I) (q361 : Plot q360) =>
                                                               have q362 := (@Knobs.Coherent.legal_prod _ (@Sig.coherent G κ) q358 :); have q363 := (Plot.app (@legal_wire G κ C q358) (Plot.app (Petit.legal hx q358) q361) :);
                                                               have q364 := (Plot.app (@legal_wire G κ C q358) (Plot.app (Petit.legal hz q358) q361) :); have q365 := (Plot.app (@Obj.legal_mk G κ C q358) (Plot.app
                                                               (Plot.app q362 q363) q364) :); have q366 := (Plot.app (Plot.app (@Zone.legal_prod G κ C q358) q363) q364 :); have q367 := (Plot.app (@legal_num G κ C q358) (Plot.app
                                                               (Petit.legal hx q358) q361) :); have q368 := (Plot.app (Plot.app q366 q367) (@Plot.app q358 _ _ _ _ _ _ _ (@legal_num G κ C q358) _ (Plot.app (Petit.legal hz q358) q361)) :);
                                                               have q369 := (Plot.app (@legal_den G κ C q358) (Plot.app (Petit.legal hx q358) q361) :); have q370 := (Plot.app (Plot.app q366 q369) (@Plot.app q358 _ _ _ _ _ _ _
                                                               (@legal_den G κ C q358) _ (Plot.app (Petit.legal hz q358) q361)) :); have q373 := (fun (q371 : NSA.Obj.El q358.obj) => @Obj.prod._proof_1 G κ C (X (q360 q371)) (Z
                                                               (q360 q371)) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q365 q368) q370) q373 (@plot_proof q358 _ q373) :) :);
                                                               (@plot_fun q357 (fun i => NSA.Obj.El I) (fun i x => HX.Obj C) (internalSpace Dyn) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G κ C)
                                                                  (@zoneSpace G κ C))) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i i_1 =>
                                                                  { wire := Knobs.prod (X i_1).wire (Z i_1).wire, num := Zone.prod (X i_1).num (Z i_1).num, den := Zone.prod (X i_1).den (Z i_1).den, le := q266 (X i_1) (Z i_1) }) q375 :)
                                                             have q378 := Petit.of_knotted (RichMeta.Knot.plug q330 q356) q377
                                                             have q400 := fun (q379 : NSA.Obj.El I) (q380 : NSA.Obj.El I) (q381 : Knobs.prod (X q379).wire (Y q379).wire ≍ Knobs.prod (X q380).wire (Y q380).wire) (q382 : Zone.prod
                                                               (X q379).num (Y q379).num ≍ Zone.prod (X q380).num (Y q380).num) (q383 : Zone.prod (X q379).den (Y q379).den ≍ Zone.prod (X q380).den (Y q380).den) => have q398 := (fun
                                                               (q384 : C.Zone (Knobs.prod (X q379).wire (Y q379).wire)) (q385 : C.Zone (Knobs.prod (X q379).wire (Y q379).wire)) (q386 : q384 ≍ q385) => have q396 := (fun (q387 : C.Zone
                                                               (Knobs.prod (X q379).wire (Y q379).wire)) (q388 : C.Zone (Knobs.prod (X q379).wire (Y q379).wire)) (q389 : q387 ≍ q388) => have q394 := (fun (q390 : q387 ≤ q384)
                                                               (q391 : q387 ≤ q384) (q392 : q390 ≍ q391) => @Eq.ndrec _ q390 (fun (le' : q387 ≤ q384) =>
                                                               { wire := Knobs.prod (X q379).wire
                                                                   (Y q379).wire, num := q384, den := q387, le := q390 : HX.Obj C } ≍ { wire := Knobs.prod (X q379).wire (Y q379).wire, num := q384, den := q387, le := le' : HX.Obj C })
                                                               (@HEq.refl _ _) q391 (@eq_of_heq _ q390 q391 q392) :); (@Eq.ndrec _ _ (fun (den' : C.Zone (Knobs.prod (X q379).wire (Y q379).wire)) => ∀ (le : q387 ≤ q384)
                                                               (le' : den' ≤ q384), le ≍ le' → { wire := Knobs.prod (X q379).wire
                                                                                                   (Y q379).wire, num := q384, den := q387, le := le : HX.Obj C } ≍ { wire := Knobs.prod (X q379).wire (Y q379).wire, num := q384, den := den', le := le' : HX.Obj C }) q394 _
                                                               (eq_of_heq q389) :) :); (@Eq.ndrec _ _ (fun (num' : C.Zone (Knobs.prod (X q379).wire (Y q379).wire)) => ∀ (den den' : C.Zone (Knobs.prod (X q379).wire
                                                               (Y q379).wire)), den ≍ den' → ∀ (le : den ≤ q384)
                                                               (le' : den' ≤ num'), le ≍ le' → { wire := Knobs.prod (X q379).wire
                                                                                                   (Y q379).wire, num := q384, den := den, le := le : HX.Obj C } ≍ { wire := Knobs.prod (X q379).wire (Y q379).wire, num := num', den := den', le := le' : HX.Obj C }) q396 _
                                                               (eq_of_heq q386) :) :); (@Eq.ndrec κ.Wire (Knobs.prod (X q379).wire (Y q379).wire) (fun (wire' : κ.Wire) => ∀ (num : C.Zone (Knobs.prod (X q379).wire (Y q379).wire))
                                                                                          (num' : C.Zone wire'), num ≍ num' → ∀ (den : C.Zone (Knobs.prod (X q379).wire (Y q379).wire)) (den' : C.Zone wire'), den ≍ den' → ∀ (le : den ≤ num)
                                                                                          (le' : den' ≤ num'), le ≍ le' → { wire := Knobs.prod (X q379).wire
                                                                                                                              (Y q379).wire, num := num, den := den, le := le : HX.Obj C } ≍ { wire := wire', num := num', den := den', le := le' : HX.Obj C }) q398
                                                                                          (Knobs.prod (X q380).wire (Y q380).wire) (eq_of_heq q381) (Zone.prod (X q379).num (Y q379).num) (Zone.prod (X q380).num (Y q380).num) q382 (Zone.prod
                                                                                          (X q379).den (Y q379).den) (Zone.prod (X q380).den (Y q380).den) q383 (@Obj.prod._proof_1 G κ C (X q379) (Y q379)) (@Obj.prod._proof_1 G κ C (X q380)
                                                                                          (Y q380)) (@RichMeta.Knot.proof _ _ (@Obj.prod._proof_1 G κ C (X q379) (Y q379)) (@Obj.prod._proof_1 G κ C (X q380) (Y q380))) :)
                                                             have q411 := fun (q401 : NSA.Obj.El I) (q402 : NSA.Obj.El I) (q403 : (X q401).wire ≍ (X q402).wire) (q404 : (Y q401).wire ≍ (Y q402).wire) => have q409 := (fun (q405 : κ.Wire)
                                                               (q406 : κ.Wire) (q407 : q405 = q406) => @Eq.ndrec _ q405 (fun a' => Knobs.prod (X q401).wire q405 ≍ Knobs.prod (X q401).wire a') (@HEq.refl κ.Wire (Knobs.prod
                                                               (X q401).wire q405)) q406 q407 :); (@Eq.ndrec κ.Wire ((X q401).wire) (fun a' => ∀ (a a'_1 : κ.Wire), a = a'_1 → Knobs.prod (X q401).wire a ≍ Knobs.prod a' a'_1) q409
                                                                                                     ((X q402).wire) (eq_of_heq q403) ((Y q401).wire) ((Y q402).wire) (eq_of_heq q404) :)
                                                             have q412 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q411) q41) q58
                                                             have q436 := fun (q413 : NSA.Obj.El I) (q414 : NSA.Obj.El I) (q415 : (X q413).wire ≍ (X q414).wire) (q416 : (Y q413).wire ≍ (Y q414).wire) (q417 : (X q413).num ≍ (X q414).num)
                                                               (q418 : (Y q413).num ≍ (Y q414).num) => have q434 := (fun (q419 : κ.Wire) (q420 : κ.Wire) (q421 : q419 = q420) => have q432 := (fun (q422 : C.Zone (X q413).wire) (q423 : C.Zone
                                                               (X q413).wire) (q424 : q422 ≍ q423) => have q430 := (fun (q425 : C.Zone q419) (q426 : C.Zone q419) (q427 : q425 ≍ q426) => have q428 := (@HEq.refl (C.Zone (Knobs.prod
                                                               (X q413).wire q419)) (Zone.prod q422 q425) :); (@Eq.ndrec (C.Zone q419) q425 (fun V' => Zone.prod q422 q425 ≍ Zone.prod q422 V') q428 q426 (eq_of_heq q427) :) :); (@Eq.ndrec _ _
                                                               (fun U' => ∀ (V V' : C.Zone q419), V ≍ V' → Zone.prod q422 V ≍ Zone.prod U' V') q430 _ (eq_of_heq q424) :) :); (@Eq.ndrec _ _ (fun B' => ∀ (U U' : C.Zone
                                                               (X q413).wire), U ≍ U' → ∀ (V : C.Zone q419) (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q432 _ q421 :) :);
                                                               (@Eq.ndrec κ.Wire ((X q413).wire) (fun A' => ∀ (B B' : κ.Wire), B = B' → ∀ (U : C.Zone (X q413).wire) (U' : C.Zone A'), U ≍ U' → ∀ (V : C.Zone B)
                                                                  (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q434 ((X q414).wire) (eq_of_heq q415) ((Y q413).wire) ((Y q414).wire) (eq_of_heq q416) ((X q413).num)
                                                                  ((X q414).num) q417 ((Y q413).num) ((Y q414).num) q418 :)
                                                             have q437 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q436) q41) q58
                                                             have q438 := RichMeta.Knot.plug (RichMeta.Knot.plug q437 q108) q139
                                                             have q439 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q400) q412) q438
                                                             have q463 := fun (q440 : NSA.Obj.El I) (q441 : NSA.Obj.El I) (q442 : (X q440).wire ≍ (X q441).wire) (q443 : (Y q440).wire ≍ (Y q441).wire) (q444 : (X q440).den ≍ (X q441).den)
                                                               (q445 : (Y q440).den ≍ (Y q441).den) => have q461 := (fun (q446 : κ.Wire) (q447 : κ.Wire) (q448 : q446 = q447) => have q459 := (fun (q449 : C.Zone (X q440).wire) (q450 : C.Zone
                                                               (X q440).wire) (q451 : q449 ≍ q450) => have q457 := (fun (q452 : C.Zone q446) (q453 : C.Zone q446) (q454 : q452 ≍ q453) => have q455 := (@HEq.refl (C.Zone (Knobs.prod
                                                               (X q440).wire q446)) (Zone.prod q449 q452) :); (@Eq.ndrec (C.Zone q446) q452 (fun V' => Zone.prod q449 q452 ≍ Zone.prod q449 V') q455 q453 (eq_of_heq q454) :) :); (@Eq.ndrec _ _
                                                               (fun U' => ∀ (V V' : C.Zone q446), V ≍ V' → Zone.prod q449 V ≍ Zone.prod U' V') q457 _ (eq_of_heq q451) :) :); (@Eq.ndrec _ _ (fun B' => ∀ (U U' : C.Zone
                                                               (X q440).wire), U ≍ U' → ∀ (V : C.Zone q446) (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q459 _ q448 :) :);
                                                               (@Eq.ndrec κ.Wire ((X q440).wire) (fun A' => ∀ (B B' : κ.Wire), B = B' → ∀ (U : C.Zone (X q440).wire) (U' : C.Zone A'), U ≍ U' → ∀ (V : C.Zone B)
                                                                  (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q461 ((X q441).wire) (eq_of_heq q442) ((Y q440).wire) ((Y q441).wire) (eq_of_heq q443) ((X q440).den)
                                                                  ((X q441).den) q444 ((Y q440).den) ((Y q441).den) q445 :)
                                                             have q464 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q463) q41) q58
                                                             have q465 := RichMeta.Knot.plug (RichMeta.Knot.plug q464 q192) q223
                                                             have q486 := fun (q466 : Probe) => have q484 := (fun (q467 : Probe) (q468 : NSA.Obj.El (Arr q467.obj q466.obj)) (q469 : NSA.Obj.El q467.obj → NSA.Obj.El I) (q470 : Plot q469) =>
                                                               have q471 := (@Knobs.Coherent.legal_prod _ (@Sig.coherent G κ) q467 :); have q472 := (Plot.app (@legal_wire G κ C q467) (Plot.app (Petit.legal hx q467) q470) :);
                                                               have q473 := (Plot.app (@legal_wire G κ C q467) (Plot.app (Petit.legal hy q467) q470) :); have q474 := (Plot.app (@Obj.legal_mk G κ C q467) (Plot.app
                                                               (Plot.app q471 q472) q473) :); have q475 := (Plot.app (Plot.app (@Zone.legal_prod G κ C q467) q472) q473 :); have q476 := (Plot.app (@legal_num G κ C q467) (Plot.app
                                                               (Petit.legal hx q467) q470) :); have q477 := (Plot.app (Plot.app q475 q476) (@Plot.app q467 _ _ _ _ _ _ _ (@legal_num G κ C q467) _ (Plot.app (Petit.legal hy q467) q470)) :);
                                                               have q478 := (Plot.app (@legal_den G κ C q467) (Plot.app (Petit.legal hx q467) q470) :); have q479 := (Plot.app (Plot.app q475 q478) (@Plot.app q467 _ _ _ _ _ _ _
                                                               (@legal_den G κ C q467) _ (Plot.app (Petit.legal hy q467) q470)) :); have q482 := (fun (q480 : NSA.Obj.El q467.obj) => @Obj.prod._proof_1 G κ C (X (q469 q480)) (Y
                                                               (q469 q480)) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q474 q477) q479) q482 (@plot_proof q467 _ q482) :) :);
                                                               (@plot_fun q466 (fun i => NSA.Obj.El I) (fun i x => HX.Obj C) (internalSpace Dyn) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G κ C)
                                                                  (@zoneSpace G κ C))) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i i_1 =>
                                                                  { wire := Knobs.prod (X i_1).wire (Y i_1).wire, num := Zone.prod (X i_1).num (Y i_1).num, den := Zone.prod (X i_1).den (Y i_1).den, le := q266 (X i_1) (Y i_1) }) q484 :)
                                                             have q487 := Petit.of_knotted (RichMeta.Knot.plug q439 q465) q486
                                                             have q516 := fun (q488 : NSA.Obj.El I) (q489 : NSA.Obj.El I) (q490 : (X q488).wire ≍ (X q489).wire) (q491 : (Y q488).wire ≍ (Y q489).wire) (q492 : (Obj.prod (X q488) (Obj.prod
                                                               (Y q488) (Z q488))).wire ≍ (Obj.prod (X q489) (Obj.prod (Y q489) (Z q489))).wire) (q493 : Knobs.fst (X q488).wire (Obj.prod (Y q488) (Z q488)).wire ≍ Knobs.fst (X q489).wire
                                                               (Obj.prod (Y q489) (Z q489)).wire) (q494 : Knobs.Arr.comp (Knobs.fst (Y q488).wire (Z q488).wire) (Knobs.snd (X q488).wire (Obj.prod (Y q488) (Z q488)).wire) ≍ Knobs.Arr.comp
                                                               (Knobs.fst (Y q489).wire (Z q489).wire) (Knobs.snd (X q489).wire (Obj.prod (Y q489) (Z q489)).wire)) => have q514 := (fun (q495 : κ.Wire) (q496 : κ.Wire) (q497 : q495 = q496) =>
                                                               have q512 := (fun (q498 : κ.Wire) (q499 : κ.Wire) (q500 : q498 = q499) => have q510 := (fun (q501 : κ.Arr q498 (X q488).wire) (q502 : κ.Arr q498 (X q488).wire)
                                                               (q503 : q501 ≍ q502) => have q508 := (fun (q504 : κ.Arr q498 q495) (q505 : κ.Arr q498 q495) (q506 : q504 ≍ q505) => @Eq.ndrec (κ.Arr q498 q495) q504 (fun a' =>
                                                               Knobs.Arr.pair q501 q504 ≍ Knobs.Arr.pair q501 a') (@HEq.refl _ _) q505 (eq_of_heq q506) :); (@Eq.ndrec _ _ (fun a' =>
                                                               ∀ (a a'_1 : κ.Arr q498 q495), a ≍ a'_1 → Knobs.Arr.pair q501 a ≍ Knobs.Arr.pair a' a'_1) q508 _ (eq_of_heq q503) :) :); (@Eq.ndrec _ _ (fun D' => ∀ (a : κ.Arr q498
                                                               (X q488).wire) (a' : κ.Arr D' (X q488).wire), a ≍ a' → ∀ (a_1 : κ.Arr q498 q495)
                                                               (a'_1 : κ.Arr D' q495), a_1 ≍ a'_1 → Knobs.Arr.pair a a_1 ≍ Knobs.Arr.pair a' a'_1) q510 _ q500 :) :); (@Eq.ndrec _ _ (fun B' => ∀ (D D' : κ.Wire), D = D' → ∀ (a : κ.Arr D
                                                               (X q488).wire) (a' : κ.Arr D' (X q488).wire), a ≍ a' → ∀ (a_1 : κ.Arr D q495)
                                                               (a'_1 : κ.Arr D' B'), a_1 ≍ a'_1 → Knobs.Arr.pair a a_1 ≍ Knobs.Arr.pair a' a'_1) q512 _ q497 :) :);
                                                               (@Eq.ndrec κ.Wire ((X q488).wire) (fun A' => ∀ (B B' : κ.Wire), B = B' → ∀ (D D' : κ.Wire), D = D' → ∀ (a : κ.Arr D (X q488).wire)
                                                                  (a' : κ.Arr D' A'), a ≍ a' → ∀ (a_1 : κ.Arr D B) (a'_1 : κ.Arr D' B'), a_1 ≍ a'_1 → Knobs.Arr.pair a a_1 ≍ Knobs.Arr.pair a' a'_1) q514 ((X q489).wire) (eq_of_heq q490)
                                                                  ((Y q488).wire) ((Y q489).wire) (eq_of_heq q491) ((Obj.prod (X q488) (Obj.prod (Y q488) (Z q488))).wire) ((Obj.prod (X q489) (Obj.prod (Y q489) (Z q489))).wire)
                                                                  (eq_of_heq q492) (Knobs.fst (X q488).wire (Obj.prod (Y q488) (Z q488)).wire) (Knobs.fst (X q489).wire (Obj.prod (Y q489) (Z q489)).wire) q493 (Knobs.Arr.comp (Knobs.fst
                                                                  (Y q488).wire (Z q488).wire) (Knobs.snd (X q488).wire (Obj.prod (Y q488) (Z q488)).wire)) (Knobs.Arr.comp (Knobs.fst (Y q489).wire (Z q489).wire) (Knobs.snd (X q489).wire
                                                                  (Obj.prod (Y q489) (Z q489)).wire)) q494 :)
                                                             have q517 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q516) q41) q58
                                                             have q530 := fun (q518 : Probe) => have q528 := (fun (q519 : Probe) (q520 : NSA.Obj.El (Arr q519.obj q518.obj)) (q521 : NSA.Obj.El q519.obj → NSA.Obj.El I) (q522 : Plot q521) =>
                                                               have q523 := (@Knobs.Coherent.legal_prod _ (@Sig.coherent G κ) q519 :); have q524 := (Plot.app (@legal_wire G κ C q519) (Plot.app (Petit.legal hx q519) q522) :);
                                                               have q525 := (Plot.app (@Obj.legal_prod G κ C q519) (Plot.app (Petit.legal hy q519) q522) :); have q526 := (Plot.app q525 (Plot.app (Petit.legal hz q519) q522) :); (Plot.app
                                                               (Plot.app q523 q524) (Plot.app (@legal_wire G κ C q519) q526) :) :);
                                                               (@plot_fun q518 (fun i => NSA.Obj.El I) (fun i x => κ.Wire) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x => κ.wireLaw) (fun i i_1 =>
                                                                  Knobs.prod (X i_1).wire (Obj.prod (Y i_1) (Z i_1)).wire) q528 :)
                                                             have q531 := RichMeta.Knot.plug q517 (Petit.knotted (Petit.of_knotted q77 q530))
                                                             have q542 := fun (q532 : NSA.Obj.El I) (q533 : NSA.Obj.El I) (q534 : (X q532).wire ≍ (X q533).wire) (q535 : (Obj.prod (Y q532) (Z q532)).wire ≍ (Obj.prod (Y q533)
                                                               (Z q533)).wire) => have q540 := (fun (q536 : κ.Wire) (q537 : κ.Wire) (q538 : q536 = q537) => @Eq.ndrec κ.Wire q536 (fun B' => Knobs.fst (X q532).wire q536 ≍ Knobs.fst
                                                               (X q532).wire B') (@HEq.refl _ _) q537 q538 :); (@Eq.ndrec κ.Wire ((X q532).wire) (fun A' => ∀ (B B' : κ.Wire), B = B' → Knobs.fst (X q532).wire B ≍ Knobs.fst A' B') q540
                                                                                                                  ((X q533).wire) (eq_of_heq q534) ((Obj.prod (Y q532) (Z q532)).wire) ((Obj.prod (Y q533) (Z q533)).wire) (eq_of_heq q535) :)
                                                             have q543 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q542) q41) (Petit.knotted (Petit.of_knotted q65 q76))
                                                             have q572 := fun (q544 : NSA.Obj.El I) (q545 : NSA.Obj.El I) (q546 : (Obj.prod (X q544) (Obj.prod (Y q544) (Z q544))).wire ≍ (Obj.prod (X q545) (Obj.prod (Y q545) (Z q545))).wire)
                                                               (q547 : (Obj.prod (Y q544) (Z q544)).wire ≍ (Obj.prod (Y q545) (Z q545)).wire) (q548 : (Y q544).wire ≍ (Y q545).wire) (q549 : Knobs.fst (Y q544).wire (Z q544).wire ≍ Knobs.fst
                                                               (Y q545).wire (Z q545).wire) (q550 : Knobs.snd (X q544).wire (Obj.prod (Y q544) (Z q544)).wire ≍ Knobs.snd (X q545).wire (Obj.prod (Y q545) (Z q545)).wire) => have q570 := (fun
                                                               (q551 : κ.Wire) (q552 : κ.Wire) (q553 : q551 = q552) => have q568 := (fun (q554 : κ.Wire) (q555 : κ.Wire) (q556 : q554 = q555) => have q566 := (fun (q557 : κ.Arr q551 q554)
                                                               (q558 : κ.Arr q551 q554) (q559 : q557 ≍ q558) => have q564 := (fun (q560 : κ.Arr (Obj.prod (X q544) (Obj.prod (Y q544) (Z q544))).wire q551) (q561 : κ.Arr (Obj.prod (X q544)
                                                               (Obj.prod (Y q544) (Z q544))).wire q551) (q562 : q560 ≍ q561) => @Eq.ndrec (κ.Arr (Obj.prod (X q544) (Obj.prod (Y q544) (Z q544))).wire q551) q560 (fun a' =>
                                                               Knobs.Arr.comp q557 q560 ≍ Knobs.Arr.comp q557 a') (@HEq.refl _ _) q561 (@eq_of_heq _ q560 q561 q562) :); (@Eq.ndrec _ _ (fun a' => ∀ (a a'_1 : κ.Arr (Obj.prod (X q544)
                                                               (Obj.prod (Y q544) (Z q544))).wire q551), a ≍ a'_1 → Knobs.Arr.comp q557 a ≍ Knobs.Arr.comp a' a'_1) q564 _ (eq_of_heq q559) :) :); (@Eq.ndrec _ _ (fun D' =>
                                                               ∀ (a : κ.Arr q551 q554) (a' : κ.Arr q551 D'), a ≍ a' → ∀ (a_1 a'_1 : κ.Arr (Obj.prod (X q544) (Obj.prod (Y q544)
                                                               (Z q544))).wire q551), a_1 ≍ a'_1 → Knobs.Arr.comp a a_1 ≍ Knobs.Arr.comp a' a'_1) q566 _ q556 :) :); (@Eq.ndrec _ _ (fun B' => ∀ (D D' : κ.Wire), D = D' → ∀ (a : κ.Arr q551 D)
                                                               (a' : κ.Arr B' D'), a ≍ a' → ∀ (a_1 : κ.Arr (Obj.prod (X q544) (Obj.prod (Y q544) (Z q544))).wire q551) (a'_1 : κ.Arr (Obj.prod (X q544) (Obj.prod (Y q544)
                                                               (Z q544))).wire B'), a_1 ≍ a'_1 → Knobs.Arr.comp a a_1 ≍ Knobs.Arr.comp a' a'_1) q568 _ q553 :) :);
                                                               (@Eq.ndrec κ.Wire ((Obj.prod (X q544) (Obj.prod (Y q544) (Z q544))).wire) (fun A' => ∀ (B B' : κ.Wire), B = B' → ∀ (D D' : κ.Wire), D = D' → ∀ (a : κ.Arr B D)
                                                                  (a' : κ.Arr B' D'), a ≍ a' → ∀ (a_1 : κ.Arr (Obj.prod (X q544) (Obj.prod (Y q544) (Z q544))).wire B)
                                                                  (a'_1 : κ.Arr A' B'), a_1 ≍ a'_1 → Knobs.Arr.comp a a_1 ≍ Knobs.Arr.comp a' a'_1) q570 ((Obj.prod (X q545) (Obj.prod (Y q545) (Z q545))).wire) (eq_of_heq q546) ((Obj.prod
                                                                  (Y q544) (Z q544)).wire) ((Obj.prod (Y q545) (Z q545)).wire) (eq_of_heq q547) ((Y q544).wire) ((Y q545).wire) (eq_of_heq q548) (Knobs.fst (Y q544).wire (Z q544).wire)
                                                                  (Knobs.fst (Y q545).wire (Z q545).wire) q549 (Knobs.snd (X q544).wire (Obj.prod (Y q544) (Z q544)).wire) (Knobs.snd (X q545).wire (Obj.prod (Y q545) (Z q545)).wire) q550 :)
                                                             have q573 := RichMeta.Knot.plug (OnKernel.all q572) (Petit.knotted (Petit.of_knotted q77 q530))
                                                             have q574 := RichMeta.Knot.plug q573 (Petit.knotted (Petit.of_knotted q65 q76))
                                                             have q585 := fun (q575 : NSA.Obj.El I) (q576 : NSA.Obj.El I) (q577 : (Y q575).wire ≍ (Y q576).wire) (q578 : (Z q575).wire ≍ (Z q576).wire) => have q583 := (fun (q579 : κ.Wire)
                                                               (q580 : κ.Wire) (q581 : q579 = q580) => @Eq.ndrec κ.Wire q579 (fun B' => Knobs.fst (Y q575).wire q579 ≍ Knobs.fst (Y q575).wire B') (@HEq.refl _ _) q580 q581 :);
                                                               (@Eq.ndrec κ.Wire ((Y q575).wire) (fun A' => ∀ (B B' : κ.Wire), B = B' → Knobs.fst (Y q575).wire B ≍ Knobs.fst A' B') q583 ((Y q576).wire) (eq_of_heq q577) ((Z q575).wire)
                                                                  ((Z q576).wire) (eq_of_heq q578) :)
                                                             have q586 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q585) q58) q64
                                                             have q587 := RichMeta.Knot.plug (RichMeta.Knot.plug q574 q58) q586
                                                             have q598 := fun (q588 : NSA.Obj.El I) (q589 : NSA.Obj.El I) (q590 : (X q588).wire ≍ (X q589).wire) (q591 : (Obj.prod (Y q588) (Z q588)).wire ≍ (Obj.prod (Y q589)
                                                               (Z q589)).wire) => have q596 := (fun (q592 : κ.Wire) (q593 : κ.Wire) (q594 : q592 = q593) => @Eq.ndrec κ.Wire q592 (fun B' => Knobs.snd (X q588).wire q592 ≍ Knobs.snd
                                                               (X q588).wire B') (@HEq.refl _ _) q593 q594 :); (@Eq.ndrec κ.Wire ((X q588).wire) (fun A' => ∀ (B B' : κ.Wire), B = B' → Knobs.snd (X q588).wire B ≍ Knobs.snd A' B') q596
                                                                                                                  ((X q589).wire) (eq_of_heq q590) ((Obj.prod (Y q588) (Z q588)).wire) ((Obj.prod (Y q589) (Z q589)).wire) (eq_of_heq q591) :)
                                                             have q599 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q598) q41) (Petit.knotted (Petit.of_knotted q65 q76))
                                                             have q600 := RichMeta.Knot.plug (RichMeta.Knot.plug q531 q543) (RichMeta.Knot.plug q587 q599)
                                                             have q623 := fun (q601 : Probe) => have q621 := (fun (q602 : Probe) (q603 : NSA.Obj.El (Arr q602.obj q601.obj)) (q604 : NSA.Obj.El q602.obj → NSA.Obj.El I) (q605 : Plot q604) =>
                                                               have q606 := (@Knobs.Coherent.legal_pair _ (@Sig.coherent G κ) q602 :); have q607 := (Plot.app (@legal_wire G κ C q602) (Plot.app (Petit.legal hx q602) q605) :);
                                                               have q608 := (Plot.app (@legal_wire G κ C q602) (Plot.app (Petit.legal hy q602) q605) :); have q609 := (Plot.app (@Obj.legal_prod G κ C q602) (Plot.app
                                                               (Petit.legal hx q602) q605) :); have q610 := (Plot.app (@Plot.app q602 _ _ _ _ _ _ _ (@Obj.legal_prod G κ C q602) _ (Plot.app (Petit.legal hy q602) q605)) (Plot.app
                                                               (Petit.legal hz q602) q605) :); have q611 := (Plot.app (@legal_wire G κ C q602) (Plot.app q609 q610) :); have q612 := (Plot.app (Plot.app (Plot.app q606 q607) q608) q611 :);
                                                               have q613 := (@Knobs.Coherent.legal_fst _ (@Sig.coherent G κ) q602 :); have q614 := (Plot.app (Plot.app q613 q607) (@Plot.app q602 _ _ _ _ _ _ _
                                                               (@legal_wire G κ C q602) _ q610) :); have q615 := (@Knobs.Coherent.legal_comp _ (@Sig.coherent G κ) q602 :); have q616 := (Plot.app (Plot.app q615 q611)
                                                               (@Plot.app q602 _ _ _ _ _ _ _ (@legal_wire G κ C q602) _ q610) :); have q617 := (Plot.app (Plot.app q616 q608) (@Plot.app q602 _ _ _ _ _ _ _
                                                               (@Plot.app q602 _ _ _ _ _ _ _ q613 _ q608) _ (@Plot.app q602 _ _ _ _ _ _ _ (@legal_wire G κ C q602) _ (Plot.app (Petit.legal hz q602) q605))) :);
                                                               have q618 := (@Knobs.Coherent.legal_snd _ (@Sig.coherent G κ) q602 :); have q619 := (Plot.app (Plot.app q618 q607) (@Plot.app q602 _ _ _ _ _ _ _
                                                               (@legal_wire G κ C q602) _ q610) :); (Plot.app (Plot.app q612 q614) (Plot.app q617 q619) :) :);
                                                               (@plot_fun q601 (fun i => NSA.Obj.El I) (fun i x => κ.Arr (Obj.prod (X x) (Obj.prod (Y x) (Z x))).wire (Knobs.prod (X x).wire (Y x).wire)) (internalSpace Dyn)
                                                                  (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x => κ.arrLaw (Obj.prod (X x) (Obj.prod (Y x) (Z x))).wire (Knobs.prod (X x).wire (Y x).wire)) (fun i i_1 =>
                                                                  Knobs.Arr.pair (Knobs.fst (X i_1).wire (Obj.prod (Y i_1) (Z i_1)).wire) (Knobs.Arr.comp (Knobs.fst (Y i_1).wire (Z i_1).wire) (Knobs.snd (X i_1).wire (Obj.prod (Y i_1)
                                                                  (Z i_1)).wire))) q621 :)
                                                             have q625 := fun (q624 : NSA.Obj.El I) => @after._proof_2 G κ C (X q624) (Y q624) (Z q624)
                                                             have q626 := @Descends.rich_pull _ _ _ qi1 _ _ _ _ q269 q487 hr _ (Petit.of_knotted q600 q623) q625
                                                             have q648 := fun (q627 : NSA.Obj.El I) (q628 : NSA.Obj.El I) (q629 : Knobs.prod (Y q627).wire (Z q627).wire ≍ Knobs.prod (Y q628).wire (Z q628).wire) (q630 : Zone.prod
                                                               (Y q627).num (Z q627).num ≍ Zone.prod (Y q628).num (Z q628).num) (q631 : Zone.prod (Y q627).den (Z q627).den ≍ Zone.prod (Y q628).den (Z q628).den) => have q646 := (fun
                                                               (q632 : C.Zone (Knobs.prod (Y q627).wire (Z q627).wire)) (q633 : C.Zone (Knobs.prod (Y q627).wire (Z q627).wire)) (q634 : q632 ≍ q633) => have q644 := (fun (q635 : C.Zone
                                                               (Knobs.prod (Y q627).wire (Z q627).wire)) (q636 : C.Zone (Knobs.prod (Y q627).wire (Z q627).wire)) (q637 : q635 ≍ q636) => have q642 := (fun (q638 : q635 ≤ q632)
                                                               (q639 : q635 ≤ q632) (q640 : q638 ≍ q639) => @Eq.ndrec _ q638 (fun (le' : q635 ≤ q632) =>
                                                               { wire := Knobs.prod (Y q627).wire
                                                                   (Z q627).wire, num := q632, den := q635, le := q638 : HX.Obj C } ≍ { wire := Knobs.prod (Y q627).wire (Z q627).wire, num := q632, den := q635, le := le' : HX.Obj C })
                                                               (@HEq.refl _ _) q639 (@eq_of_heq _ q638 q639 q640) :); (@Eq.ndrec _ _ (fun (den' : C.Zone (Knobs.prod (Y q627).wire (Z q627).wire)) => ∀ (le : q635 ≤ q632)
                                                               (le' : den' ≤ q632), le ≍ le' → { wire := Knobs.prod (Y q627).wire
                                                                                                   (Z q627).wire, num := q632, den := q635, le := le : HX.Obj C } ≍ { wire := Knobs.prod (Y q627).wire (Z q627).wire, num := q632, den := den', le := le' : HX.Obj C }) q642 _
                                                               (eq_of_heq q637) :) :); (@Eq.ndrec _ _ (fun (num' : C.Zone (Knobs.prod (Y q627).wire (Z q627).wire)) => ∀ (den den' : C.Zone (Knobs.prod (Y q627).wire
                                                               (Z q627).wire)), den ≍ den' → ∀ (le : den ≤ q632)
                                                               (le' : den' ≤ num'), le ≍ le' → { wire := Knobs.prod (Y q627).wire
                                                                                                   (Z q627).wire, num := q632, den := den, le := le : HX.Obj C } ≍ { wire := Knobs.prod (Y q627).wire (Z q627).wire, num := num', den := den', le := le' : HX.Obj C }) q644 _
                                                               (eq_of_heq q634) :) :); (@Eq.ndrec κ.Wire (Knobs.prod (Y q627).wire (Z q627).wire) (fun (wire' : κ.Wire) => ∀ (num : C.Zone (Knobs.prod (Y q627).wire (Z q627).wire))
                                                                                          (num' : C.Zone wire'), num ≍ num' → ∀ (den : C.Zone (Knobs.prod (Y q627).wire (Z q627).wire)) (den' : C.Zone wire'), den ≍ den' → ∀ (le : den ≤ num)
                                                                                          (le' : den' ≤ num'), le ≍ le' → { wire := Knobs.prod (Y q627).wire
                                                                                                                              (Z q627).wire, num := num, den := den, le := le : HX.Obj C } ≍ { wire := wire', num := num', den := den', le := le' : HX.Obj C }) q646
                                                                                          (Knobs.prod (Y q628).wire (Z q628).wire) (eq_of_heq q629) (Zone.prod (Y q627).num (Z q627).num) (Zone.prod (Y q628).num (Z q628).num) q630 (Zone.prod
                                                                                          (Y q627).den (Z q627).den) (Zone.prod (Y q628).den (Z q628).den) q631 (@Obj.prod._proof_1 G κ C (Y q627) (Z q627)) (@Obj.prod._proof_1 G κ C (Y q628)
                                                                                          (Z q628)) (@RichMeta.Knot.proof _ _ (@Obj.prod._proof_1 G κ C (Y q627) (Z q627)) (@Obj.prod._proof_1 G κ C (Y q628) (Z q628))) :)
                                                             have q649 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q648) q65) q146
                                                             have q670 := fun (q650 : Probe) => have q668 := (fun (q651 : Probe) (q652 : NSA.Obj.El (Arr q651.obj q650.obj)) (q653 : NSA.Obj.El q651.obj → NSA.Obj.El I) (q654 : Plot q653) =>
                                                               have q655 := (@Knobs.Coherent.legal_prod _ (@Sig.coherent G κ) q651 :); have q656 := (Plot.app (@legal_wire G κ C q651) (Plot.app (Petit.legal hy q651) q654) :);
                                                               have q657 := (Plot.app (@legal_wire G κ C q651) (Plot.app (Petit.legal hz q651) q654) :); have q658 := (Plot.app (@Obj.legal_mk G κ C q651) (Plot.app
                                                               (Plot.app q655 q656) q657) :); have q659 := (Plot.app (Plot.app (@Zone.legal_prod G κ C q651) q656) q657 :); have q660 := (Plot.app (@legal_num G κ C q651) (Plot.app
                                                               (Petit.legal hy q651) q654) :); have q661 := (Plot.app (Plot.app q659 q660) (@Plot.app q651 _ _ _ _ _ _ _ (@legal_num G κ C q651) _ (Plot.app (Petit.legal hz q651) q654)) :);
                                                               have q662 := (Plot.app (@legal_den G κ C q651) (Plot.app (Petit.legal hy q651) q654) :); have q663 := (Plot.app (Plot.app q659 q662) (@Plot.app q651 _ _ _ _ _ _ _
                                                               (@legal_den G κ C q651) _ (Plot.app (Petit.legal hz q651) q654)) :); have q666 := (fun (q664 : NSA.Obj.El q651.obj) => @Obj.prod._proof_1 G κ C (Y (q653 q664)) (Z
                                                               (q653 q664)) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q658 q661) q663) q666 (@plot_proof q651 _ q666) :) :);
                                                               (@plot_fun q650 (fun i => NSA.Obj.El I) (fun i x => HX.Obj C) (internalSpace Dyn) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G κ C)
                                                                  (@zoneSpace G κ C))) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i i_1 =>
                                                                  { wire := Knobs.prod (Y i_1).wire (Z i_1).wire, num := Zone.prod (Y i_1).num (Z i_1).num, den := Zone.prod (Y i_1).den (Z i_1).den, le := q266 (Y i_1) (Z i_1) }) q668 :)
                                                             have q671 := Petit.of_knotted (RichMeta.Knot.plug q649 q230) q670
                                                             have q684 := fun (q672 : Probe) => have q682 := (fun (q673 : Probe) (q674 : NSA.Obj.El (Arr q673.obj q672.obj)) (q675 : NSA.Obj.El q673.obj → NSA.Obj.El I) (q676 : Plot q675) =>
                                                               have q677 := (@Knobs.Coherent.legal_snd _ (@Sig.coherent G κ) q673 :); have q678 := (Plot.app (@legal_wire G κ C q673) (Plot.app (Petit.legal hx q673) q676) :);
                                                               have q679 := (Plot.app (@Obj.legal_prod G κ C q673) (Plot.app (Petit.legal hy q673) q676) :); have q680 := (Plot.app q679 (Plot.app (Petit.legal hz q673) q676) :); (Plot.app
                                                               (Plot.app q677 q678) (Plot.app (@legal_wire G κ C q673) q680) :) :);
                                                               (@plot_fun q672 (fun i => NSA.Obj.El I) (fun i x => κ.Arr (Knobs.prod (X x).wire (Obj.prod (Y x) (Z x)).wire) (Obj.prod (Y x) (Z x)).wire) (internalSpace Dyn)
                                                                  (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x => κ.arrLaw (Knobs.prod (X x).wire (Obj.prod (Y x) (Z x)).wire) (Obj.prod (Y x) (Z x)).wire) (fun i i_1 =>
                                                                  Knobs.snd (X i_1).wire (Obj.prod (Y i_1) (Z i_1)).wire) q682 :)
                                                             have q686 := fun (q685 : NSA.Obj.El I) => @after._proof_3 G κ C (X q685) (Y q685) (Z q685)
                                                             have q687 := @Descends.rich_pull _ _ _ qi1 _ _ _ _ q269 q671 hs _ (Petit.of_knotted q599 q684) q686
                                                             have q716 := fun (q688 : NSA.Obj.El I) (q689 : NSA.Obj.El I) (q690 : (X q688).wire ≍ (X q689).wire) (q691 : (Z q688).wire ≍ (Z q689).wire) (q692 : (Obj.prod (X q688) (Obj.prod
                                                               (Y q688) (Z q688))).wire ≍ (Obj.prod (X q689) (Obj.prod (Y q689) (Z q689))).wire) (q693 : Knobs.fst (X q688).wire (Obj.prod (Y q688) (Z q688)).wire ≍ Knobs.fst (X q689).wire
                                                               (Obj.prod (Y q689) (Z q689)).wire) (q694 : Knobs.Arr.comp (Knobs.snd (Y q688).wire (Z q688).wire) (Knobs.snd (X q688).wire (Obj.prod (Y q688) (Z q688)).wire) ≍ Knobs.Arr.comp
                                                               (Knobs.snd (Y q689).wire (Z q689).wire) (Knobs.snd (X q689).wire (Obj.prod (Y q689) (Z q689)).wire)) => have q714 := (fun (q695 : κ.Wire) (q696 : κ.Wire) (q697 : q695 = q696) =>
                                                               have q712 := (fun (q698 : κ.Wire) (q699 : κ.Wire) (q700 : q698 = q699) => have q710 := (fun (q701 : κ.Arr q698 (X q688).wire) (q702 : κ.Arr q698 (X q688).wire)
                                                               (q703 : q701 ≍ q702) => have q708 := (fun (q704 : κ.Arr q698 q695) (q705 : κ.Arr q698 q695) (q706 : q704 ≍ q705) => @Eq.ndrec (κ.Arr q698 q695) q704 (fun a' =>
                                                               Knobs.Arr.pair q701 q704 ≍ Knobs.Arr.pair q701 a') (@HEq.refl _ _) q705 (eq_of_heq q706) :); (@Eq.ndrec _ _ (fun a' =>
                                                               ∀ (a a'_1 : κ.Arr q698 q695), a ≍ a'_1 → Knobs.Arr.pair q701 a ≍ Knobs.Arr.pair a' a'_1) q708 _ (eq_of_heq q703) :) :); (@Eq.ndrec _ _ (fun D' => ∀ (a : κ.Arr q698
                                                               (X q688).wire) (a' : κ.Arr D' (X q688).wire), a ≍ a' → ∀ (a_1 : κ.Arr q698 q695)
                                                               (a'_1 : κ.Arr D' q695), a_1 ≍ a'_1 → Knobs.Arr.pair a a_1 ≍ Knobs.Arr.pair a' a'_1) q710 _ q700 :) :); (@Eq.ndrec _ _ (fun B' => ∀ (D D' : κ.Wire), D = D' → ∀ (a : κ.Arr D
                                                               (X q688).wire) (a' : κ.Arr D' (X q688).wire), a ≍ a' → ∀ (a_1 : κ.Arr D q695)
                                                               (a'_1 : κ.Arr D' B'), a_1 ≍ a'_1 → Knobs.Arr.pair a a_1 ≍ Knobs.Arr.pair a' a'_1) q712 _ q697 :) :);
                                                               (@Eq.ndrec κ.Wire ((X q688).wire) (fun A' => ∀ (B B' : κ.Wire), B = B' → ∀ (D D' : κ.Wire), D = D' → ∀ (a : κ.Arr D (X q688).wire)
                                                                  (a' : κ.Arr D' A'), a ≍ a' → ∀ (a_1 : κ.Arr D B) (a'_1 : κ.Arr D' B'), a_1 ≍ a'_1 → Knobs.Arr.pair a a_1 ≍ Knobs.Arr.pair a' a'_1) q714 ((X q689).wire) (eq_of_heq q690)
                                                                  ((Z q688).wire) ((Z q689).wire) (eq_of_heq q691) ((Obj.prod (X q688) (Obj.prod (Y q688) (Z q688))).wire) ((Obj.prod (X q689) (Obj.prod (Y q689) (Z q689))).wire)
                                                                  (eq_of_heq q692) (Knobs.fst (X q688).wire (Obj.prod (Y q688) (Z q688)).wire) (Knobs.fst (X q689).wire (Obj.prod (Y q689) (Z q689)).wire) q693 (Knobs.Arr.comp (Knobs.snd
                                                                  (Y q688).wire (Z q688).wire) (Knobs.snd (X q688).wire (Obj.prod (Y q688) (Z q688)).wire)) (Knobs.Arr.comp (Knobs.snd (Y q689).wire (Z q689).wire) (Knobs.snd (X q689).wire
                                                                  (Obj.prod (Y q689) (Z q689)).wire)) q694 :)
                                                             have q717 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q716) q41) q64
                                                             have q718 := RichMeta.Knot.plug q717 (Petit.knotted (Petit.of_knotted q77 q530))
                                                             have q747 := fun (q719 : NSA.Obj.El I) (q720 : NSA.Obj.El I) (q721 : (Obj.prod (X q719) (Obj.prod (Y q719) (Z q719))).wire ≍ (Obj.prod (X q720) (Obj.prod (Y q720) (Z q720))).wire)
                                                               (q722 : (Obj.prod (Y q719) (Z q719)).wire ≍ (Obj.prod (Y q720) (Z q720)).wire) (q723 : (Z q719).wire ≍ (Z q720).wire) (q724 : Knobs.snd (Y q719).wire (Z q719).wire ≍ Knobs.snd
                                                               (Y q720).wire (Z q720).wire) (q725 : Knobs.snd (X q719).wire (Obj.prod (Y q719) (Z q719)).wire ≍ Knobs.snd (X q720).wire (Obj.prod (Y q720) (Z q720)).wire) => have q745 := (fun
                                                               (q726 : κ.Wire) (q727 : κ.Wire) (q728 : q726 = q727) => have q743 := (fun (q729 : κ.Wire) (q730 : κ.Wire) (q731 : q729 = q730) => have q741 := (fun (q732 : κ.Arr q726 q729)
                                                               (q733 : κ.Arr q726 q729) (q734 : q732 ≍ q733) => have q739 := (fun (q735 : κ.Arr (Obj.prod (X q719) (Obj.prod (Y q719) (Z q719))).wire q726) (q736 : κ.Arr (Obj.prod (X q719)
                                                               (Obj.prod (Y q719) (Z q719))).wire q726) (q737 : q735 ≍ q736) => @Eq.ndrec (κ.Arr (Obj.prod (X q719) (Obj.prod (Y q719) (Z q719))).wire q726) q735 (fun a' =>
                                                               Knobs.Arr.comp q732 q735 ≍ Knobs.Arr.comp q732 a') (@HEq.refl _ _) q736 (@eq_of_heq _ q735 q736 q737) :); (@Eq.ndrec _ _ (fun a' => ∀ (a a'_1 : κ.Arr (Obj.prod (X q719)
                                                               (Obj.prod (Y q719) (Z q719))).wire q726), a ≍ a'_1 → Knobs.Arr.comp q732 a ≍ Knobs.Arr.comp a' a'_1) q739 _ (eq_of_heq q734) :) :); (@Eq.ndrec _ _ (fun D' =>
                                                               ∀ (a : κ.Arr q726 q729) (a' : κ.Arr q726 D'), a ≍ a' → ∀ (a_1 a'_1 : κ.Arr (Obj.prod (X q719) (Obj.prod (Y q719)
                                                               (Z q719))).wire q726), a_1 ≍ a'_1 → Knobs.Arr.comp a a_1 ≍ Knobs.Arr.comp a' a'_1) q741 _ q731 :) :); (@Eq.ndrec _ _ (fun B' => ∀ (D D' : κ.Wire), D = D' → ∀ (a : κ.Arr q726 D)
                                                               (a' : κ.Arr B' D'), a ≍ a' → ∀ (a_1 : κ.Arr (Obj.prod (X q719) (Obj.prod (Y q719) (Z q719))).wire q726) (a'_1 : κ.Arr (Obj.prod (X q719) (Obj.prod (Y q719)
                                                               (Z q719))).wire B'), a_1 ≍ a'_1 → Knobs.Arr.comp a a_1 ≍ Knobs.Arr.comp a' a'_1) q743 _ q728 :) :);
                                                               (@Eq.ndrec κ.Wire ((Obj.prod (X q719) (Obj.prod (Y q719) (Z q719))).wire) (fun A' => ∀ (B B' : κ.Wire), B = B' → ∀ (D D' : κ.Wire), D = D' → ∀ (a : κ.Arr B D)
                                                                  (a' : κ.Arr B' D'), a ≍ a' → ∀ (a_1 : κ.Arr (Obj.prod (X q719) (Obj.prod (Y q719) (Z q719))).wire B)
                                                                  (a'_1 : κ.Arr A' B'), a_1 ≍ a'_1 → Knobs.Arr.comp a a_1 ≍ Knobs.Arr.comp a' a'_1) q745 ((Obj.prod (X q720) (Obj.prod (Y q720) (Z q720))).wire) (eq_of_heq q721) ((Obj.prod
                                                                  (Y q719) (Z q719)).wire) ((Obj.prod (Y q720) (Z q720)).wire) (eq_of_heq q722) ((Z q719).wire) ((Z q720).wire) (eq_of_heq q723) (Knobs.snd (Y q719).wire (Z q719).wire)
                                                                  (Knobs.snd (Y q720).wire (Z q720).wire) q724 (Knobs.snd (X q719).wire (Obj.prod (Y q719) (Z q719)).wire) (Knobs.snd (X q720).wire (Obj.prod (Y q720) (Z q720)).wire) q725 :)
                                                             have q748 := RichMeta.Knot.plug (OnKernel.all q747) (Petit.knotted (Petit.of_knotted q77 q530))
                                                             have q749 := RichMeta.Knot.plug q748 (Petit.knotted (Petit.of_knotted q65 q76))
                                                             have q760 := fun (q750 : NSA.Obj.El I) (q751 : NSA.Obj.El I) (q752 : (Y q750).wire ≍ (Y q751).wire) (q753 : (Z q750).wire ≍ (Z q751).wire) => have q758 := (fun (q754 : κ.Wire)
                                                               (q755 : κ.Wire) (q756 : q754 = q755) => @Eq.ndrec κ.Wire q754 (fun B' => Knobs.snd (Y q750).wire q754 ≍ Knobs.snd (Y q750).wire B') (@HEq.refl _ _) q755 q756 :);
                                                               (@Eq.ndrec κ.Wire ((Y q750).wire) (fun A' => ∀ (B B' : κ.Wire), B = B' → Knobs.snd (Y q750).wire B ≍ Knobs.snd A' B') q758 ((Y q751).wire) (eq_of_heq q752) ((Z q750).wire)
                                                                  ((Z q751).wire) (eq_of_heq q753) :)
                                                             have q761 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q760) q58) q64
                                                             have q762 := RichMeta.Knot.plug (RichMeta.Knot.plug q749 q64) q761
                                                             have q763 := RichMeta.Knot.plug (RichMeta.Knot.plug q718 q543) (RichMeta.Knot.plug q762 q599)
                                                             have q787 := fun (q764 : Probe) => have q785 := (fun (q765 : Probe) (q766 : NSA.Obj.El (Arr q765.obj q764.obj)) (q767 : NSA.Obj.El q765.obj → NSA.Obj.El I) (q768 : Plot q767) =>
                                                               have q769 := (@Knobs.Coherent.legal_pair _ (@Sig.coherent G κ) q765 :); have q770 := (Plot.app (@legal_wire G κ C q765) (Plot.app (Petit.legal hx q765) q768) :);
                                                               have q771 := (Plot.app (@legal_wire G κ C q765) (Plot.app (Petit.legal hz q765) q768) :); have q772 := (Plot.app (@Obj.legal_prod G κ C q765) (Plot.app
                                                               (Petit.legal hx q765) q768) :); have q773 := (Plot.app (@Obj.legal_prod G κ C q765) (Plot.app (Petit.legal hy q765) q768) :); have q774 := (Plot.app q773 (Plot.app
                                                               (Petit.legal hz q765) q768) :); have q775 := (Plot.app (@legal_wire G κ C q765) (Plot.app q772 q774) :); have q776 := (Plot.app (Plot.app (Plot.app q769 q770) q771) q775 :);
                                                               have q777 := (@Knobs.Coherent.legal_fst _ (@Sig.coherent G κ) q765 :); have q778 := (Plot.app (Plot.app q777 q770) (@Plot.app q765 _ _ _ _ _ _ _
                                                               (@legal_wire G κ C q765) _ q774) :); have q779 := (@Knobs.Coherent.legal_comp _ (@Sig.coherent G κ) q765 :); have q780 := (Plot.app (Plot.app q779 q775)
                                                               (@Plot.app q765 _ _ _ _ _ _ _ (@legal_wire G κ C q765) _ q774) :); have q781 := (@Knobs.Coherent.legal_snd _ (@Sig.coherent G κ) q765 :); have q782 := (Plot.app q781
                                                               (@Plot.app q765 _ _ _ _ _ _ _ (@legal_wire G κ C q765) _ (Plot.app (Petit.legal hy q765) q768)) :); have q783 := (Plot.app (Plot.app q780 q771) (Plot.app q782 q771) :);
                                                               have q784 := (Plot.app q783 (@Plot.app q765 _ _ _ _ _ _ _ (@Plot.app q765 _ _ _ _ _ _ _ q781 _ q770) _ (@Plot.app q765 _ _ _ _ _ _ _ (@legal_wire G κ C q765) _ q774)) :);
                                                               (Plot.app (Plot.app q776 q778) q784 :) :); (@plot_fun q764 (fun i => NSA.Obj.El I) (fun i x => κ.Arr (Obj.prod (X x) (Obj.prod (Y x) (Z x))).wire (Knobs.prod (X x).wire
                                                                                                             (Z x).wire)) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x => κ.arrLaw (Obj.prod (X x)
                                                                                                             (Obj.prod (Y x) (Z x))).wire (Knobs.prod (X x).wire (Z x).wire)) (fun i i_1 => Knobs.Arr.pair (Knobs.fst (X i_1).wire (Obj.prod
                                                                                                             (Y i_1) (Z i_1)).wire) (Knobs.Arr.comp (Knobs.snd (Y i_1).wire (Z i_1).wire) (Knobs.snd (X i_1).wire (Obj.prod (Y i_1)
                                                                                                             (Z i_1)).wire))) q785 :)
                                                             have q789 := fun (q788 : NSA.Obj.El I) => @after._proof_1 G κ C (X q788) (Y q788) (Z q788)
                                                             exact @Descends.rich_push _ _ _ qi1 _ _ _ _ q269 q378 (@rich_inf _ _ _ qi1 _ _ _ _ q626 q687) _ (Petit.of_knotted q763 q787) q789)

theorem rich_pair {S : ∀ i, (X i ×ₕ Z i).Sub} (hs : Richly S) :
    Richly (fun i => (R i).pair (S i)) := by unfold pair; (set_option backward.isDefEq.respectTransparency false in
                                                           rename_i qi1
                                                           have q24 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) (q3 : Knobs.prod (X q1).wire (Obj.prod (Y q1) (Z q1)).wire ≍ Knobs.prod (X q2).wire (Obj.prod (Y q2) (Z q2)).wire)
                                                             (q4 : Zone.prod (X q1).num (Obj.prod (Y q1) (Z q1)).num ≍ Zone.prod (X q2).num (Obj.prod (Y q2) (Z q2)).num) (q5 : Zone.prod (X q1).den (Obj.prod (Y q1) (Z q1)).den ≍ Zone.prod
                                                             (X q2).den (Obj.prod (Y q2) (Z q2)).den) => have q20 := (fun (q6 : C.Zone (Knobs.prod (X q1).wire (Obj.prod (Y q1) (Z q1)).wire)) (q7 : C.Zone (Knobs.prod (X q1).wire (Obj.prod
                                                             (Y q1) (Z q1)).wire)) (q8 : q6 ≍ q7) => have q18 := (fun (q9 : C.Zone (Knobs.prod (X q1).wire (Obj.prod (Y q1) (Z q1)).wire)) (q10 : C.Zone (Knobs.prod (X q1).wire (Obj.prod
                                                             (Y q1) (Z q1)).wire)) (q11 : q9 ≍ q10) => have q16 := (fun (q12 : q9 ≤ q6) (q13 : q9 ≤ q6) (q14 : q12 ≍ q13) => @Eq.ndrec _ q12 (fun (le' : q9 ≤ q6) =>
                                                             { wire := Knobs.prod (X q1).wire (Obj.prod (Y q1)
                                                                 (Z q1)).wire, num := q6, den := q9, le := q12 : HX.Obj C } ≍ { wire := Knobs.prod (X q1).wire (Obj.prod (Y q1) (Z q1)).wire, num := q6, den := q9, le := le' : HX.Obj C })
                                                             (@HEq.refl _ _) q13 (@eq_of_heq _ q12 q13 q14) :); (@Eq.ndrec _ _ (fun (den' : C.Zone (Knobs.prod (X q1).wire (Obj.prod (Y q1) (Z q1)).wire)) => ∀ (le : q9 ≤ q6)
                                                             (le' : den' ≤ q6), le ≍ le' → { wire := Knobs.prod (X q1).wire (Obj.prod (Y q1)
                                                                                               (Z q1)).wire, num := q6, den := q9, le := le : HX.Obj C } ≍ { wire := Knobs.prod (X q1).wire (Obj.prod (Y q1) (Z q1)).wire, num := q6, den := den', le := le' : HX.Obj C }) q16 _
                                                             (@eq_of_heq _ q9 q10 q11) :) :); (@Eq.ndrec _ _ (fun (num' : C.Zone (Knobs.prod (X q1).wire (Obj.prod (Y q1) (Z q1)).wire)) => ∀ (den den' : C.Zone (Knobs.prod (X q1).wire
                                                             (Obj.prod (Y q1) (Z q1)).wire)), den ≍ den' → ∀ (le : den ≤ q6)
                                                             (le' : den' ≤ num'), le ≍ le' → { wire := Knobs.prod (X q1).wire (Obj.prod (Y q1)
                                                                                                 (Z q1)).wire, num := q6, den := den, le := le : HX.Obj C } ≍ { wire := Knobs.prod (X q1).wire (Obj.prod (Y q1) (Z q1)).wire, num := num', den := den', le := le' : HX.Obj C }) q18 _
                                                             (@eq_of_heq _ q6 q7 q8) :) :); have q21 := (@Obj.prod._proof_1 G κ C (X q1) (Obj.prod (Y q1) (Z q1)) :); have q22 := (@Obj.prod._proof_1 G κ C (X q2) (Obj.prod (Y q2) (Z q2)) :);
                                                             (@Eq.ndrec κ.Wire (Knobs.prod (X q1).wire (Obj.prod (Y q1) (Z q1)).wire) (fun (wire' : κ.Wire) => ∀ (num : C.Zone (Knobs.prod (X q1).wire (Obj.prod (Y q1) (Z q1)).wire))
                                                                (num' : C.Zone wire'), num ≍ num' → ∀ (den : C.Zone (Knobs.prod (X q1).wire (Obj.prod (Y q1) (Z q1)).wire)) (den' : C.Zone wire'), den ≍ den' → ∀ (le : den ≤ num)
                                                                (le' : den' ≤ num'), le ≍ le' → { wire := Knobs.prod (X q1).wire (Obj.prod (Y q1)
                                                                                                    (Z q1)).wire, num := num, den := den, le := le : HX.Obj C } ≍ { wire := wire', num := num', den := den', le := le' : HX.Obj C }) q20
                                                                (Knobs.prod (X q2).wire (Obj.prod (Y q2) (Z q2)).wire) (@eq_of_heq _ _ _ q3) (Zone.prod (X q1).num (Obj.prod (Y q1) (Z q1)).num) (Zone.prod (X q2).num (Obj.prod (Y q2)
                                                                (Z q2)).num) q4 (Zone.prod (X q1).den (Obj.prod (Y q1) (Z q1)).den) (Zone.prod (X q2).den (Obj.prod (Y q2) (Z q2)).den) q5 q21 q22 (@RichMeta.Knot.proof _ _ q21 q22) :)
                                                           have q35 := fun (q25 : NSA.Obj.El I) (q26 : NSA.Obj.El I) (q27 : (X q25).wire ≍ (X q26).wire) (q28 : (Obj.prod (Y q25) (Z q25)).wire ≍ (Obj.prod (Y q26) (Z q26)).wire) =>
                                                             have q33 := (fun (q29 : κ.Wire) (q30 : κ.Wire) (q31 : q29 = q30) => @Eq.ndrec _ q29 (fun a' => Knobs.prod (X q25).wire q29 ≍ Knobs.prod (X q25).wire a') (@HEq.refl κ.Wire
                                                             (Knobs.prod (X q25).wire q29)) q30 q31 :); (@Eq.ndrec κ.Wire ((X q25).wire) (fun a' => ∀ (a a'_1 : κ.Wire), a = a'_1 → Knobs.prod (X q25).wire a ≍ Knobs.prod a' a'_1) q33
                                                                                                           ((X q26).wire) (eq_of_heq q27) ((Obj.prod (Y q25) (Z q25)).wire) ((Obj.prod (Y q26) (Z q26)).wire) (eq_of_heq q28) :)
                                                           have q40 := fun (q36 : NSA.Obj.El I) (q37 : NSA.Obj.El I) (q38 : X q36 ≍ X q37) => @Eq.ndrec (HX.Obj C) (X q36) (fun self' => (X q36).wire ≍ self'.wire) (@HEq.refl κ.Wire
                                                             ((X q36).wire)) (X q37) (eq_of_heq q38)
                                                           have q41 := RichMeta.Knot.plug (OnKernel.all q40) (@Petit.knotted I _ _ _ X hx)
                                                           have q52 := fun (q42 : NSA.Obj.El I) (q43 : NSA.Obj.El I) (q44 : (Y q42).wire ≍ (Y q43).wire) (q45 : (Z q42).wire ≍ (Z q43).wire) => have q50 := (fun (q46 : κ.Wire) (q47 : κ.Wire)
                                                             (q48 : q46 = q47) => @Eq.ndrec _ q46 (fun a' => Knobs.prod (Y q42).wire q46 ≍ Knobs.prod (Y q42).wire a') (@HEq.refl κ.Wire (Knobs.prod (Y q42).wire q46)) q47 q48 :);
                                                             (@Eq.ndrec κ.Wire ((Y q42).wire) (fun a' => ∀ (a a'_1 : κ.Wire), a = a'_1 → Knobs.prod (Y q42).wire a ≍ Knobs.prod a' a'_1) q50 ((Y q43).wire) (eq_of_heq q44) ((Z q42).wire)
                                                                ((Z q43).wire) (eq_of_heq q45) :)
                                                           have q57 := fun (q53 : NSA.Obj.El I) (q54 : NSA.Obj.El I) (q55 : Y q53 ≍ Y q54) => @Eq.ndrec (HX.Obj C) (Y q53) (fun self' => (Y q53).wire ≍ self'.wire) (@HEq.refl κ.Wire
                                                             ((Y q53).wire)) (Y q54) (eq_of_heq q55)
                                                           have q58 := RichMeta.Knot.plug (OnKernel.all q57) (@Petit.knotted I _ _ _ Y hy)
                                                           have q63 := fun (q59 : NSA.Obj.El I) (q60 : NSA.Obj.El I) (q61 : Z q59 ≍ Z q60) => @Eq.ndrec (HX.Obj C) (Z q59) (fun self' => (Z q59).wire ≍ self'.wire) (@HEq.refl κ.Wire
                                                             ((Z q59).wire)) (Z q60) (eq_of_heq q61)
                                                           have q64 := RichMeta.Knot.plug (OnKernel.all q63) (@Petit.knotted I _ _ _ Z hz)
                                                           have q65 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q52) q58) q64
                                                           have q76 := fun (q66 : Probe) => have q74 := (fun (q67 : Probe) (q68 : NSA.Obj.El (Arr q67.obj q66.obj)) (q69 : NSA.Obj.El q67.obj → NSA.Obj.El I) (q70 : Plot q69) =>
                                                             have q71 := (@Knobs.Coherent.legal_prod _ (@Sig.coherent G κ) q67 :); have q72 := (Plot.app (@legal_wire G κ C q67) (Plot.app (Petit.legal hy q67) q70) :); have q73 := (Plot.app
                                                             (@legal_wire G κ C q67) (Plot.app (Petit.legal hz q67) q70) :); (Plot.app (Plot.app q71 q72) q73 :) :);
                                                             (@plot_fun q66 (fun i => NSA.Obj.El I) (fun i x => κ.Wire) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x => κ.wireLaw) (fun i i_1 =>
                                                                Knobs.prod (Y i_1).wire (Z i_1).wire) q74 :)
                                                           have q77 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q35) q41) (Petit.knotted (Petit.of_knotted q65 q76))
                                                           have q101 := fun (q78 : NSA.Obj.El I) (q79 : NSA.Obj.El I) (q80 : (X q78).wire ≍ (X q79).wire) (q81 : (Obj.prod (Y q78) (Z q78)).wire ≍ (Obj.prod (Y q79) (Z q79)).wire)
                                                             (q82 : (X q78).num ≍ (X q79).num) (q83 : (Obj.prod (Y q78) (Z q78)).num ≍ (Obj.prod (Y q79) (Z q79)).num) => have q99 := (fun (q84 : κ.Wire) (q85 : κ.Wire) (q86 : q84 = q85) =>
                                                             have q97 := (fun (q87 : C.Zone (X q78).wire) (q88 : C.Zone (X q78).wire) (q89 : q87 ≍ q88) => have q95 := (fun (q90 : C.Zone q84) (q91 : C.Zone q84) (q92 : q90 ≍ q91) =>
                                                             have q93 := (@HEq.refl (C.Zone (Knobs.prod (X q78).wire q84)) (Zone.prod q87 q90) :); (@Eq.ndrec (C.Zone q84) q90 (fun V' => Zone.prod q87 q90 ≍ Zone.prod q87 V') q93 q91
                                                             (eq_of_heq q92) :) :); (@Eq.ndrec _ _ (fun U' => ∀ (V V' : C.Zone q84), V ≍ V' → Zone.prod q87 V ≍ Zone.prod U' V') q95 _ (eq_of_heq q89) :) :); (@Eq.ndrec _ _ (fun B' =>
                                                             ∀ (U U' : C.Zone (X q78).wire), U ≍ U' → ∀ (V : C.Zone q84) (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q97 _ q86 :) :);
                                                             (@Eq.ndrec κ.Wire ((X q78).wire) (fun A' => ∀ (B B' : κ.Wire), B = B' → ∀ (U : C.Zone (X q78).wire) (U' : C.Zone A'), U ≍ U' → ∀ (V : C.Zone B)
                                                                (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q99 ((X q79).wire) (eq_of_heq q80) ((Obj.prod (Y q78) (Z q78)).wire) ((Obj.prod (Y q79) (Z q79)).wire)
                                                                (eq_of_heq q81) ((X q78).num) ((X q79).num) q82 ((Obj.prod (Y q78) (Z q78)).num) ((Obj.prod (Y q79) (Z q79)).num) q83 :)
                                                           have q102 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q101) q41) (Petit.knotted (Petit.of_knotted q65 q76))
                                                           have q107 := fun (q103 : NSA.Obj.El I) (q104 : NSA.Obj.El I) (q105 : X q103 ≍ X q104) => @Eq.ndrec (HX.Obj C) (X q103) (fun self' => (X q103).num ≍ self'.num) (@HEq.refl (C.Zone
                                                             (X q103).wire) ((X q103).num)) (X q104) (eq_of_heq q105)
                                                           have q108 := RichMeta.Knot.plug (OnKernel.all q107) (@Petit.knotted I _ _ _ X hx)
                                                           have q132 := fun (q109 : NSA.Obj.El I) (q110 : NSA.Obj.El I) (q111 : (Y q109).wire ≍ (Y q110).wire) (q112 : (Z q109).wire ≍ (Z q110).wire) (q113 : (Y q109).num ≍ (Y q110).num)
                                                             (q114 : (Z q109).num ≍ (Z q110).num) => have q130 := (fun (q115 : κ.Wire) (q116 : κ.Wire) (q117 : q115 = q116) => have q128 := (fun (q118 : C.Zone (Y q109).wire) (q119 : C.Zone
                                                             (Y q109).wire) (q120 : q118 ≍ q119) => have q126 := (fun (q121 : C.Zone q115) (q122 : C.Zone q115) (q123 : q121 ≍ q122) => have q124 := (@HEq.refl (C.Zone (Knobs.prod
                                                             (Y q109).wire q115)) (Zone.prod q118 q121) :); (@Eq.ndrec (C.Zone q115) q121 (fun V' => Zone.prod q118 q121 ≍ Zone.prod q118 V') q124 q122 (eq_of_heq q123) :) :); (@Eq.ndrec _ _
                                                             (fun U' => ∀ (V V' : C.Zone q115), V ≍ V' → Zone.prod q118 V ≍ Zone.prod U' V') q126 _ (eq_of_heq q120) :) :); (@Eq.ndrec _ _ (fun B' => ∀ (U U' : C.Zone
                                                             (Y q109).wire), U ≍ U' → ∀ (V : C.Zone q115) (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q128 _ q117 :) :);
                                                             (@Eq.ndrec κ.Wire ((Y q109).wire) (fun A' => ∀ (B B' : κ.Wire), B = B' → ∀ (U : C.Zone (Y q109).wire) (U' : C.Zone A'), U ≍ U' → ∀ (V : C.Zone B)
                                                                (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q130 ((Y q110).wire) (eq_of_heq q111) ((Z q109).wire) ((Z q110).wire) (eq_of_heq q112) ((Y q109).num)
                                                                ((Y q110).num) q113 ((Z q109).num) ((Z q110).num) q114 :)
                                                           have q133 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q132) q58) q64
                                                           have q138 := fun (q134 : NSA.Obj.El I) (q135 : NSA.Obj.El I) (q136 : Y q134 ≍ Y q135) => @Eq.ndrec (HX.Obj C) (Y q134) (fun self' => (Y q134).num ≍ self'.num) (@HEq.refl (C.Zone
                                                             (Y q134).wire) ((Y q134).num)) (Y q135) (eq_of_heq q136)
                                                           have q139 := RichMeta.Knot.plug (OnKernel.all q138) (@Petit.knotted I _ _ _ Y hy)
                                                           have q144 := fun (q140 : NSA.Obj.El I) (q141 : NSA.Obj.El I) (q142 : Z q140 ≍ Z q141) => @Eq.ndrec (HX.Obj C) (Z q140) (fun self' => (Z q140).num ≍ self'.num) (@HEq.refl (C.Zone
                                                             (Z q140).wire) ((Z q140).num)) (Z q141) (eq_of_heq q142)
                                                           have q145 := RichMeta.Knot.plug (OnKernel.all q144) (@Petit.knotted I _ _ _ Z hz)
                                                           have q146 := RichMeta.Knot.plug (RichMeta.Knot.plug q133 q139) q145
                                                           have q159 := fun (q147 : Probe) => have q157 := (fun (q148 : Probe) (q149 : NSA.Obj.El (Arr q148.obj q147.obj)) (q150 : NSA.Obj.El q148.obj → NSA.Obj.El I) (q151 : Plot q150) =>
                                                             have q152 := (Plot.app (@legal_wire G κ C q148) (Plot.app (Petit.legal hy q148) q151) :); have q153 := (Plot.app (@legal_wire G κ C q148) (Plot.app (Petit.legal hz q148) q151) :);
                                                             have q154 := (Plot.app (Plot.app (@Zone.legal_prod G κ C q148) q152) q153 :); have q155 := (Plot.app (@legal_num G κ C q148) (Plot.app (Petit.legal hy q148) q151) :); (Plot.app
                                                             (Plot.app q154 q155) (@Plot.app q148 _ _ _ _ _ _ _ (@legal_num G κ C q148) _ (Plot.app (Petit.legal hz q148) q151)) :) :);
                                                             (@plot_fun q147 (fun i => NSA.Obj.El I) (fun i x => C.Zone (Knobs.prod (Y x).wire (Z x).wire)) (internalSpace Dyn) C.zoneSpace (fun i => instLawElInternalSpaceDyn I) (fun i x =>
                                                                C.zoneLaw (Knobs.prod (Y x).wire (Z x).wire)) (fun i i_1 => Zone.prod (Y i_1).num (Z i_1).num) q157 :)
                                                           have q160 := RichMeta.Knot.plug (RichMeta.Knot.plug q102 q108) (Petit.knotted (Petit.of_knotted q146 q159))
                                                           have q161 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q24) q77) q160
                                                           have q185 := fun (q162 : NSA.Obj.El I) (q163 : NSA.Obj.El I) (q164 : (X q162).wire ≍ (X q163).wire) (q165 : (Obj.prod (Y q162) (Z q162)).wire ≍ (Obj.prod (Y q163) (Z q163)).wire)
                                                             (q166 : (X q162).den ≍ (X q163).den) (q167 : (Obj.prod (Y q162) (Z q162)).den ≍ (Obj.prod (Y q163) (Z q163)).den) => have q183 := (fun (q168 : κ.Wire) (q169 : κ.Wire)
                                                             (q170 : q168 = q169) => have q181 := (fun (q171 : C.Zone (X q162).wire) (q172 : C.Zone (X q162).wire) (q173 : q171 ≍ q172) => have q179 := (fun (q174 : C.Zone q168)
                                                             (q175 : C.Zone q168) (q176 : q174 ≍ q175) => have q177 := (@HEq.refl (C.Zone (Knobs.prod (X q162).wire q168)) (Zone.prod q171 q174) :); (@Eq.ndrec (C.Zone q168) q174 (fun V' =>
                                                             Zone.prod q171 q174 ≍ Zone.prod q171 V') q177 q175 (eq_of_heq q176) :) :); (@Eq.ndrec _ _ (fun U' => ∀ (V V' : C.Zone q168), V ≍ V' → Zone.prod q171 V ≍ Zone.prod U' V') q179 _
                                                             (eq_of_heq q173) :) :); (@Eq.ndrec _ _ (fun B' => ∀ (U U' : C.Zone (X q162).wire), U ≍ U' → ∀ (V : C.Zone q168)
                                                             (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q181 _ q170 :) :);
                                                             (@Eq.ndrec κ.Wire ((X q162).wire) (fun A' => ∀ (B B' : κ.Wire), B = B' → ∀ (U : C.Zone (X q162).wire) (U' : C.Zone A'), U ≍ U' → ∀ (V : C.Zone B)
                                                                (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q183 ((X q163).wire) (eq_of_heq q164) ((Obj.prod (Y q162) (Z q162)).wire) ((Obj.prod (Y q163) (Z q163)).wire)
                                                                (eq_of_heq q165) ((X q162).den) ((X q163).den) q166 ((Obj.prod (Y q162) (Z q162)).den) ((Obj.prod (Y q163) (Z q163)).den) q167 :)
                                                           have q186 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q185) q41) (Petit.knotted (Petit.of_knotted q65 q76))
                                                           have q191 := fun (q187 : NSA.Obj.El I) (q188 : NSA.Obj.El I) (q189 : X q187 ≍ X q188) => @Eq.ndrec (HX.Obj C) (X q187) (fun self' => (X q187).den ≍ self'.den) (@HEq.refl (C.Zone
                                                             (X q187).wire) ((X q187).den)) (X q188) (eq_of_heq q189)
                                                           have q192 := RichMeta.Knot.plug (OnKernel.all q191) (@Petit.knotted I _ _ _ X hx)
                                                           have q216 := fun (q193 : NSA.Obj.El I) (q194 : NSA.Obj.El I) (q195 : (Y q193).wire ≍ (Y q194).wire) (q196 : (Z q193).wire ≍ (Z q194).wire) (q197 : (Y q193).den ≍ (Y q194).den)
                                                             (q198 : (Z q193).den ≍ (Z q194).den) => have q214 := (fun (q199 : κ.Wire) (q200 : κ.Wire) (q201 : q199 = q200) => have q212 := (fun (q202 : C.Zone (Y q193).wire) (q203 : C.Zone
                                                             (Y q193).wire) (q204 : q202 ≍ q203) => have q210 := (fun (q205 : C.Zone q199) (q206 : C.Zone q199) (q207 : q205 ≍ q206) => have q208 := (@HEq.refl (C.Zone (Knobs.prod
                                                             (Y q193).wire q199)) (Zone.prod q202 q205) :); (@Eq.ndrec (C.Zone q199) q205 (fun V' => Zone.prod q202 q205 ≍ Zone.prod q202 V') q208 q206 (eq_of_heq q207) :) :); (@Eq.ndrec _ _
                                                             (fun U' => ∀ (V V' : C.Zone q199), V ≍ V' → Zone.prod q202 V ≍ Zone.prod U' V') q210 _ (eq_of_heq q204) :) :); (@Eq.ndrec _ _ (fun B' => ∀ (U U' : C.Zone
                                                             (Y q193).wire), U ≍ U' → ∀ (V : C.Zone q199) (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q212 _ q201 :) :);
                                                             (@Eq.ndrec κ.Wire ((Y q193).wire) (fun A' => ∀ (B B' : κ.Wire), B = B' → ∀ (U : C.Zone (Y q193).wire) (U' : C.Zone A'), U ≍ U' → ∀ (V : C.Zone B)
                                                                (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q214 ((Y q194).wire) (eq_of_heq q195) ((Z q193).wire) ((Z q194).wire) (eq_of_heq q196) ((Y q193).den)
                                                                ((Y q194).den) q197 ((Z q193).den) ((Z q194).den) q198 :)
                                                           have q217 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q216) q58) q64
                                                           have q222 := fun (q218 : NSA.Obj.El I) (q219 : NSA.Obj.El I) (q220 : Y q218 ≍ Y q219) => @Eq.ndrec (HX.Obj C) (Y q218) (fun self' => (Y q218).den ≍ self'.den) (@HEq.refl (C.Zone
                                                             (Y q218).wire) ((Y q218).den)) (Y q219) (eq_of_heq q220)
                                                           have q223 := RichMeta.Knot.plug (OnKernel.all q222) (@Petit.knotted I _ _ _ Y hy)
                                                           have q228 := fun (q224 : NSA.Obj.El I) (q225 : NSA.Obj.El I) (q226 : Z q224 ≍ Z q225) => @Eq.ndrec (HX.Obj C) (Z q224) (fun self' => (Z q224).den ≍ self'.den) (@HEq.refl (C.Zone
                                                             (Z q224).wire) ((Z q224).den)) (Z q225) (eq_of_heq q226)
                                                           have q229 := RichMeta.Knot.plug (OnKernel.all q228) (@Petit.knotted I _ _ _ Z hz)
                                                           have q230 := RichMeta.Knot.plug (RichMeta.Knot.plug q217 q223) q229
                                                           have q243 := fun (q231 : Probe) => have q241 := (fun (q232 : Probe) (q233 : NSA.Obj.El (Arr q232.obj q231.obj)) (q234 : NSA.Obj.El q232.obj → NSA.Obj.El I) (q235 : Plot q234) =>
                                                             have q236 := (Plot.app (@legal_wire G κ C q232) (Plot.app (Petit.legal hy q232) q235) :); have q237 := (Plot.app (@legal_wire G κ C q232) (Plot.app (Petit.legal hz q232) q235) :);
                                                             have q238 := (Plot.app (Plot.app (@Zone.legal_prod G κ C q232) q236) q237 :); have q239 := (Plot.app (@legal_den G κ C q232) (Plot.app (Petit.legal hy q232) q235) :); (Plot.app
                                                             (Plot.app q238 q239) (@Plot.app q232 _ _ _ _ _ _ _ (@legal_den G κ C q232) _ (Plot.app (Petit.legal hz q232) q235)) :) :);
                                                             (@plot_fun q231 (fun i => NSA.Obj.El I) (fun i x => C.Zone (Knobs.prod (Y x).wire (Z x).wire)) (internalSpace Dyn) C.zoneSpace (fun i => instLawElInternalSpaceDyn I) (fun i x =>
                                                                C.zoneLaw (Knobs.prod (Y x).wire (Z x).wire)) (fun i i_1 => Zone.prod (Y i_1).den (Z i_1).den) q241 :)
                                                           have q244 := RichMeta.Knot.plug (RichMeta.Knot.plug q186 q192) (Petit.knotted (Petit.of_knotted q230 q243))
                                                           have q266 := @Obj.prod._proof_1 G κ C
                                                           have q268 := fun (q245 : Probe) => have q265 := (fun (q246 : Probe) (q247 : NSA.Obj.El (Arr q246.obj q245.obj)) (q248 : NSA.Obj.El q246.obj → NSA.Obj.El I) (q249 : Plot q248) =>
                                                             have q250 := (@Knobs.Coherent.legal_prod _ (@Sig.coherent G κ) q246 :); have q251 := (Plot.app (@legal_wire G κ C q246) (Plot.app (Petit.legal hx q246) q249) :);
                                                             have q252 := (Plot.app (@Obj.legal_prod G κ C q246) (Plot.app (Petit.legal hy q246) q249) :); have q253 := (Plot.app q252 (Plot.app (Petit.legal hz q246) q249) :);
                                                             have q254 := (Plot.app (Plot.app q250 q251) (Plot.app (@legal_wire G κ C q246) q253) :); have q255 := (Plot.app (Plot.app (@Zone.legal_prod G κ C q246) q251) (Plot.app
                                                             (@legal_wire G κ C q246) q253) :); have q256 := (Plot.app (@legal_num G κ C q246) (Plot.app (Petit.legal hx q246) q249) :); have q257 := (Plot.app (Plot.app q255 q256)
                                                             (@Plot.app q246 _ _ _ _ _ _ _ (@legal_num G κ C q246) _ q253) :); have q258 := (Plot.app (Plot.app (@Obj.legal_mk G κ C q246) q254) q257 :); have q259 := (Plot.app
                                                             (@legal_den G κ C q246) (Plot.app (Petit.legal hx q246) q249) :); have q260 := (Plot.app (Plot.app q255 q259) (@Plot.app q246 _ _ _ _ _ _ _ (@legal_den G κ C q246) _ q253) :);
                                                             have q263 := (fun (q261 : NSA.Obj.El q246.obj) => @Obj.prod._proof_1 G κ C (X (q248 q261)) (Obj.prod (Y (q248 q261)) (Z (q248 q261))) :); (@Plot.app _ _ _ _ _ _ _ _
                                                             (Plot.app q258 q260) q263 (@plot_proof q246 _ q263) :) :);
                                                             (@plot_fun q245 (fun i => NSA.Obj.El I) (fun i x => HX.Obj C) (internalSpace Dyn) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G κ C)
                                                                (@zoneSpace G κ C))) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i i_1 =>
                                                                { wire := Knobs.prod (X i_1).wire (Obj.prod (Y i_1) (Z i_1)).wire, num := Zone.prod (X i_1).num (Obj.prod (Y i_1) (Z i_1)).num, den := Zone.prod (X i_1).den (Obj.prod (Y i_1)
                                                                    (Z i_1)).den, le := q266 (X i_1) (Obj.prod (Y i_1) (Z i_1)) }) q265 :)
                                                           have q269 := Petit.of_knotted (RichMeta.Knot.plug q161 q244) q268
                                                           have q291 := fun (q270 : NSA.Obj.El I) (q271 : NSA.Obj.El I) (q272 : Knobs.prod (X q270).wire (Y q270).wire ≍ Knobs.prod (X q271).wire (Y q271).wire) (q273 : Zone.prod (X q270).num
                                                             (Y q270).num ≍ Zone.prod (X q271).num (Y q271).num) (q274 : Zone.prod (X q270).den (Y q270).den ≍ Zone.prod (X q271).den (Y q271).den) => have q289 := (fun (q275 : C.Zone
                                                             (Knobs.prod (X q270).wire (Y q270).wire)) (q276 : C.Zone (Knobs.prod (X q270).wire (Y q270).wire)) (q277 : q275 ≍ q276) => have q287 := (fun (q278 : C.Zone (Knobs.prod
                                                             (X q270).wire (Y q270).wire)) (q279 : C.Zone (Knobs.prod (X q270).wire (Y q270).wire)) (q280 : q278 ≍ q279) => have q285 := (fun (q281 : q278 ≤ q275) (q282 : q278 ≤ q275)
                                                             (q283 : q281 ≍ q282) => @Eq.ndrec _ q281 (fun (le' : q278 ≤ q275) =>
                                                             { wire := Knobs.prod (X q270).wire
                                                                 (Y q270).wire, num := q275, den := q278, le := q281 : HX.Obj C } ≍ { wire := Knobs.prod (X q270).wire (Y q270).wire, num := q275, den := q278, le := le' : HX.Obj C })
                                                             (@HEq.refl _ _) q282 (@eq_of_heq _ q281 q282 q283) :); (@Eq.ndrec _ _ (fun (den' : C.Zone (Knobs.prod (X q270).wire (Y q270).wire)) => ∀ (le : q278 ≤ q275)
                                                             (le' : den' ≤ q275), le ≍ le' → { wire := Knobs.prod (X q270).wire
                                                                                                 (Y q270).wire, num := q275, den := q278, le := le : HX.Obj C } ≍ { wire := Knobs.prod (X q270).wire (Y q270).wire, num := q275, den := den', le := le' : HX.Obj C }) q285 _
                                                             (eq_of_heq q280) :) :); (@Eq.ndrec _ _ (fun (num' : C.Zone (Knobs.prod (X q270).wire (Y q270).wire)) => ∀ (den den' : C.Zone (Knobs.prod (X q270).wire
                                                             (Y q270).wire)), den ≍ den' → ∀ (le : den ≤ q275)
                                                             (le' : den' ≤ num'), le ≍ le' → { wire := Knobs.prod (X q270).wire
                                                                                                 (Y q270).wire, num := q275, den := den, le := le : HX.Obj C } ≍ { wire := Knobs.prod (X q270).wire (Y q270).wire, num := num', den := den', le := le' : HX.Obj C }) q287 _
                                                             (eq_of_heq q277) :) :); (@Eq.ndrec κ.Wire (Knobs.prod (X q270).wire (Y q270).wire) (fun (wire' : κ.Wire) => ∀ (num : C.Zone (Knobs.prod (X q270).wire (Y q270).wire))
                                                                                        (num' : C.Zone wire'), num ≍ num' → ∀ (den : C.Zone (Knobs.prod (X q270).wire (Y q270).wire)) (den' : C.Zone wire'), den ≍ den' → ∀ (le : den ≤ num)
                                                                                        (le' : den' ≤ num'), le ≍ le' → { wire := Knobs.prod (X q270).wire
                                                                                                                            (Y q270).wire, num := num, den := den, le := le : HX.Obj C } ≍ { wire := wire', num := num', den := den', le := le' : HX.Obj C }) q289
                                                                                        (Knobs.prod (X q271).wire (Y q271).wire) (eq_of_heq q272) (Zone.prod (X q270).num (Y q270).num) (Zone.prod (X q271).num (Y q271).num) q273 (Zone.prod
                                                                                        (X q270).den (Y q270).den) (Zone.prod (X q271).den (Y q271).den) q274 (@Obj.prod._proof_1 G κ C (X q270) (Y q270)) (@Obj.prod._proof_1 G κ C (X q271)
                                                                                        (Y q271)) (@RichMeta.Knot.proof _ _ (@Obj.prod._proof_1 G κ C (X q270) (Y q270)) (@Obj.prod._proof_1 G κ C (X q271) (Y q271))) :)
                                                           have q302 := fun (q292 : NSA.Obj.El I) (q293 : NSA.Obj.El I) (q294 : (X q292).wire ≍ (X q293).wire) (q295 : (Y q292).wire ≍ (Y q293).wire) => have q300 := (fun (q296 : κ.Wire)
                                                             (q297 : κ.Wire) (q298 : q296 = q297) => @Eq.ndrec _ q296 (fun a' => Knobs.prod (X q292).wire q296 ≍ Knobs.prod (X q292).wire a') (@HEq.refl κ.Wire (Knobs.prod
                                                             (X q292).wire q296)) q297 q298 :); (@Eq.ndrec κ.Wire ((X q292).wire) (fun a' => ∀ (a a'_1 : κ.Wire), a = a'_1 → Knobs.prod (X q292).wire a ≍ Knobs.prod a' a'_1) q300
                                                                                                   ((X q293).wire) (eq_of_heq q294) ((Y q292).wire) ((Y q293).wire) (eq_of_heq q295) :)
                                                           have q303 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q302) q41) q58
                                                           have q327 := fun (q304 : NSA.Obj.El I) (q305 : NSA.Obj.El I) (q306 : (X q304).wire ≍ (X q305).wire) (q307 : (Y q304).wire ≍ (Y q305).wire) (q308 : (X q304).num ≍ (X q305).num)
                                                             (q309 : (Y q304).num ≍ (Y q305).num) => have q325 := (fun (q310 : κ.Wire) (q311 : κ.Wire) (q312 : q310 = q311) => have q323 := (fun (q313 : C.Zone (X q304).wire) (q314 : C.Zone
                                                             (X q304).wire) (q315 : q313 ≍ q314) => have q321 := (fun (q316 : C.Zone q310) (q317 : C.Zone q310) (q318 : q316 ≍ q317) => have q319 := (@HEq.refl (C.Zone (Knobs.prod
                                                             (X q304).wire q310)) (Zone.prod q313 q316) :); (@Eq.ndrec (C.Zone q310) q316 (fun V' => Zone.prod q313 q316 ≍ Zone.prod q313 V') q319 q317 (eq_of_heq q318) :) :); (@Eq.ndrec _ _
                                                             (fun U' => ∀ (V V' : C.Zone q310), V ≍ V' → Zone.prod q313 V ≍ Zone.prod U' V') q321 _ (eq_of_heq q315) :) :); (@Eq.ndrec _ _ (fun B' => ∀ (U U' : C.Zone
                                                             (X q304).wire), U ≍ U' → ∀ (V : C.Zone q310) (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q323 _ q312 :) :);
                                                             (@Eq.ndrec κ.Wire ((X q304).wire) (fun A' => ∀ (B B' : κ.Wire), B = B' → ∀ (U : C.Zone (X q304).wire) (U' : C.Zone A'), U ≍ U' → ∀ (V : C.Zone B)
                                                                (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q325 ((X q305).wire) (eq_of_heq q306) ((Y q304).wire) ((Y q305).wire) (eq_of_heq q307) ((X q304).num)
                                                                ((X q305).num) q308 ((Y q304).num) ((Y q305).num) q309 :)
                                                           have q328 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q327) q41) q58
                                                           have q329 := RichMeta.Knot.plug (RichMeta.Knot.plug q328 q108) q139
                                                           have q330 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q291) q303) q329
                                                           have q354 := fun (q331 : NSA.Obj.El I) (q332 : NSA.Obj.El I) (q333 : (X q331).wire ≍ (X q332).wire) (q334 : (Y q331).wire ≍ (Y q332).wire) (q335 : (X q331).den ≍ (X q332).den)
                                                             (q336 : (Y q331).den ≍ (Y q332).den) => have q352 := (fun (q337 : κ.Wire) (q338 : κ.Wire) (q339 : q337 = q338) => have q350 := (fun (q340 : C.Zone (X q331).wire) (q341 : C.Zone
                                                             (X q331).wire) (q342 : q340 ≍ q341) => have q348 := (fun (q343 : C.Zone q337) (q344 : C.Zone q337) (q345 : q343 ≍ q344) => have q346 := (@HEq.refl (C.Zone (Knobs.prod
                                                             (X q331).wire q337)) (Zone.prod q340 q343) :); (@Eq.ndrec (C.Zone q337) q343 (fun V' => Zone.prod q340 q343 ≍ Zone.prod q340 V') q346 q344 (eq_of_heq q345) :) :); (@Eq.ndrec _ _
                                                             (fun U' => ∀ (V V' : C.Zone q337), V ≍ V' → Zone.prod q340 V ≍ Zone.prod U' V') q348 _ (eq_of_heq q342) :) :); (@Eq.ndrec _ _ (fun B' => ∀ (U U' : C.Zone
                                                             (X q331).wire), U ≍ U' → ∀ (V : C.Zone q337) (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q350 _ q339 :) :);
                                                             (@Eq.ndrec κ.Wire ((X q331).wire) (fun A' => ∀ (B B' : κ.Wire), B = B' → ∀ (U : C.Zone (X q331).wire) (U' : C.Zone A'), U ≍ U' → ∀ (V : C.Zone B)
                                                                (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q352 ((X q332).wire) (eq_of_heq q333) ((Y q331).wire) ((Y q332).wire) (eq_of_heq q334) ((X q331).den)
                                                                ((X q332).den) q335 ((Y q331).den) ((Y q332).den) q336 :)
                                                           have q355 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q354) q41) q58
                                                           have q356 := RichMeta.Knot.plug (RichMeta.Knot.plug q355 q192) q223
                                                           have q377 := fun (q357 : Probe) => have q375 := (fun (q358 : Probe) (q359 : NSA.Obj.El (Arr q358.obj q357.obj)) (q360 : NSA.Obj.El q358.obj → NSA.Obj.El I) (q361 : Plot q360) =>
                                                             have q362 := (@Knobs.Coherent.legal_prod _ (@Sig.coherent G κ) q358 :); have q363 := (Plot.app (@legal_wire G κ C q358) (Plot.app (Petit.legal hx q358) q361) :);
                                                             have q364 := (Plot.app (@legal_wire G κ C q358) (Plot.app (Petit.legal hy q358) q361) :); have q365 := (Plot.app (@Obj.legal_mk G κ C q358) (Plot.app
                                                             (Plot.app q362 q363) q364) :); have q366 := (Plot.app (Plot.app (@Zone.legal_prod G κ C q358) q363) q364 :); have q367 := (Plot.app (@legal_num G κ C q358) (Plot.app
                                                             (Petit.legal hx q358) q361) :); have q368 := (Plot.app (Plot.app q366 q367) (@Plot.app q358 _ _ _ _ _ _ _ (@legal_num G κ C q358) _ (Plot.app (Petit.legal hy q358) q361)) :);
                                                             have q369 := (Plot.app (@legal_den G κ C q358) (Plot.app (Petit.legal hx q358) q361) :); have q370 := (Plot.app (Plot.app q366 q369) (@Plot.app q358 _ _ _ _ _ _ _
                                                             (@legal_den G κ C q358) _ (Plot.app (Petit.legal hy q358) q361)) :); have q373 := (fun (q371 : NSA.Obj.El q358.obj) => @Obj.prod._proof_1 G κ C (X (q360 q371)) (Y (q360 q371)) :);
                                                             (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q365 q368) q370) q373 (@plot_proof q358 _ q373) :) :);
                                                             (@plot_fun q357 (fun i => NSA.Obj.El I) (fun i x => HX.Obj C) (internalSpace Dyn) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G κ C)
                                                                (@zoneSpace G κ C))) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i i_1 =>
                                                                { wire := Knobs.prod (X i_1).wire (Y i_1).wire, num := Zone.prod (X i_1).num (Y i_1).num, den := Zone.prod (X i_1).den (Y i_1).den, le := q266 (X i_1) (Y i_1) }) q375 :)
                                                           have q378 := Petit.of_knotted (RichMeta.Knot.plug q330 q356) q377
                                                           have q407 := fun (q379 : NSA.Obj.El I) (q380 : NSA.Obj.El I) (q381 : (X q379).wire ≍ (X q380).wire) (q382 : (Y q379).wire ≍ (Y q380).wire) (q383 : (Obj.prod (X q379) (Obj.prod
                                                             (Y q379) (Z q379))).wire ≍ (Obj.prod (X q380) (Obj.prod (Y q380) (Z q380))).wire) (q384 : Knobs.fst (X q379).wire (Obj.prod (Y q379) (Z q379)).wire ≍ Knobs.fst (X q380).wire
                                                             (Obj.prod (Y q380) (Z q380)).wire) (q385 : Knobs.Arr.comp (Knobs.fst (Y q379).wire (Z q379).wire) (Knobs.snd (X q379).wire (Obj.prod (Y q379) (Z q379)).wire) ≍ Knobs.Arr.comp
                                                             (Knobs.fst (Y q380).wire (Z q380).wire) (Knobs.snd (X q380).wire (Obj.prod (Y q380) (Z q380)).wire)) => have q405 := (fun (q386 : κ.Wire) (q387 : κ.Wire) (q388 : q386 = q387) =>
                                                             have q403 := (fun (q389 : κ.Wire) (q390 : κ.Wire) (q391 : q389 = q390) => have q401 := (fun (q392 : κ.Arr q389 (X q379).wire) (q393 : κ.Arr q389 (X q379).wire)
                                                             (q394 : q392 ≍ q393) => have q399 := (fun (q395 : κ.Arr q389 q386) (q396 : κ.Arr q389 q386) (q397 : q395 ≍ q396) => @Eq.ndrec (κ.Arr q389 q386) q395 (fun a' =>
                                                             Knobs.Arr.pair q392 q395 ≍ Knobs.Arr.pair q392 a') (@HEq.refl _ _) q396 (eq_of_heq q397) :); (@Eq.ndrec _ _ (fun a' =>
                                                             ∀ (a a'_1 : κ.Arr q389 q386), a ≍ a'_1 → Knobs.Arr.pair q392 a ≍ Knobs.Arr.pair a' a'_1) q399 _ (eq_of_heq q394) :) :); (@Eq.ndrec _ _ (fun D' => ∀ (a : κ.Arr q389 (X q379).wire)
                                                             (a' : κ.Arr D' (X q379).wire), a ≍ a' → ∀ (a_1 : κ.Arr q389 q386) (a'_1 : κ.Arr D' q386), a_1 ≍ a'_1 → Knobs.Arr.pair a a_1 ≍ Knobs.Arr.pair a' a'_1) q401 _ q391 :) :);
                                                             (@Eq.ndrec _ _ (fun B' => ∀ (D D' : κ.Wire), D = D' → ∀ (a : κ.Arr D (X q379).wire) (a' : κ.Arr D' (X q379).wire), a ≍ a' → ∀ (a_1 : κ.Arr D q386)
                                                             (a'_1 : κ.Arr D' B'), a_1 ≍ a'_1 → Knobs.Arr.pair a a_1 ≍ Knobs.Arr.pair a' a'_1) q403 _ q388 :) :);
                                                             (@Eq.ndrec κ.Wire ((X q379).wire) (fun A' => ∀ (B B' : κ.Wire), B = B' → ∀ (D D' : κ.Wire), D = D' → ∀ (a : κ.Arr D (X q379).wire) (a' : κ.Arr D' A'), a ≍ a' → ∀ (a_1 : κ.Arr D B)
                                                                (a'_1 : κ.Arr D' B'), a_1 ≍ a'_1 → Knobs.Arr.pair a a_1 ≍ Knobs.Arr.pair a' a'_1) q405 ((X q380).wire) (eq_of_heq q381) ((Y q379).wire) ((Y q380).wire) (eq_of_heq q382)
                                                                ((Obj.prod (X q379) (Obj.prod (Y q379) (Z q379))).wire) ((Obj.prod (X q380) (Obj.prod (Y q380) (Z q380))).wire) (eq_of_heq q383) (Knobs.fst (X q379).wire (Obj.prod (Y q379)
                                                                (Z q379)).wire) (Knobs.fst (X q380).wire (Obj.prod (Y q380) (Z q380)).wire) q384 (Knobs.Arr.comp (Knobs.fst (Y q379).wire (Z q379).wire) (Knobs.snd (X q379).wire (Obj.prod
                                                                (Y q379) (Z q379)).wire)) (Knobs.Arr.comp (Knobs.fst (Y q380).wire (Z q380).wire) (Knobs.snd (X q380).wire (Obj.prod (Y q380) (Z q380)).wire)) q385 :)
                                                           have q408 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q407) q41) q58
                                                           have q421 := fun (q409 : Probe) => have q419 := (fun (q410 : Probe) (q411 : NSA.Obj.El (Arr q410.obj q409.obj)) (q412 : NSA.Obj.El q410.obj → NSA.Obj.El I) (q413 : Plot q412) =>
                                                             have q414 := (@Knobs.Coherent.legal_prod _ (@Sig.coherent G κ) q410 :); have q415 := (Plot.app (@legal_wire G κ C q410) (Plot.app (Petit.legal hx q410) q413) :);
                                                             have q416 := (Plot.app (@Obj.legal_prod G κ C q410) (Plot.app (Petit.legal hy q410) q413) :); have q417 := (Plot.app q416 (Plot.app (Petit.legal hz q410) q413) :); (Plot.app
                                                             (Plot.app q414 q415) (Plot.app (@legal_wire G κ C q410) q417) :) :); (@plot_fun q409 (fun i => NSA.Obj.El I) (fun i x => κ.Wire) (internalSpace Dyn) (internalSpace Dyn) (fun i =>
                                                                                                                                     instLawElInternalSpaceDyn I) (fun i x => κ.wireLaw) (fun i i_1 => Knobs.prod (X i_1).wire (Obj.prod (Y i_1)
                                                                                                                                     (Z i_1)).wire) q419 :)
                                                           have q422 := RichMeta.Knot.plug q408 (Petit.knotted (Petit.of_knotted q77 q421))
                                                           have q433 := fun (q423 : NSA.Obj.El I) (q424 : NSA.Obj.El I) (q425 : (X q423).wire ≍ (X q424).wire) (q426 : (Obj.prod (Y q423) (Z q423)).wire ≍ (Obj.prod (Y q424) (Z q424)).wire) =>
                                                             have q431 := (fun (q427 : κ.Wire) (q428 : κ.Wire) (q429 : q427 = q428) => @Eq.ndrec κ.Wire q427 (fun B' => Knobs.fst (X q423).wire q427 ≍ Knobs.fst (X q423).wire B')
                                                             (@HEq.refl _ _) q428 q429 :); (@Eq.ndrec κ.Wire ((X q423).wire) (fun A' => ∀ (B B' : κ.Wire), B = B' → Knobs.fst (X q423).wire B ≍ Knobs.fst A' B') q431 ((X q424).wire)
                                                                                              (eq_of_heq q425) ((Obj.prod (Y q423) (Z q423)).wire) ((Obj.prod (Y q424) (Z q424)).wire) (eq_of_heq q426) :)
                                                           have q434 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q433) q41) (Petit.knotted (Petit.of_knotted q65 q76))
                                                           have q463 := fun (q435 : NSA.Obj.El I) (q436 : NSA.Obj.El I) (q437 : (Obj.prod (X q435) (Obj.prod (Y q435) (Z q435))).wire ≍ (Obj.prod (X q436) (Obj.prod (Y q436) (Z q436))).wire)
                                                             (q438 : (Obj.prod (Y q435) (Z q435)).wire ≍ (Obj.prod (Y q436) (Z q436)).wire) (q439 : (Y q435).wire ≍ (Y q436).wire) (q440 : Knobs.fst (Y q435).wire (Z q435).wire ≍ Knobs.fst
                                                             (Y q436).wire (Z q436).wire) (q441 : Knobs.snd (X q435).wire (Obj.prod (Y q435) (Z q435)).wire ≍ Knobs.snd (X q436).wire (Obj.prod (Y q436) (Z q436)).wire) => have q461 := (fun
                                                             (q442 : κ.Wire) (q443 : κ.Wire) (q444 : q442 = q443) => have q459 := (fun (q445 : κ.Wire) (q446 : κ.Wire) (q447 : q445 = q446) => have q457 := (fun (q448 : κ.Arr q442 q445)
                                                             (q449 : κ.Arr q442 q445) (q450 : q448 ≍ q449) => have q455 := (fun (q451 : κ.Arr (Obj.prod (X q435) (Obj.prod (Y q435) (Z q435))).wire q442) (q452 : κ.Arr (Obj.prod (X q435)
                                                             (Obj.prod (Y q435) (Z q435))).wire q442) (q453 : q451 ≍ q452) => @Eq.ndrec (κ.Arr (Obj.prod (X q435) (Obj.prod (Y q435) (Z q435))).wire q442) q451 (fun a' =>
                                                             Knobs.Arr.comp q448 q451 ≍ Knobs.Arr.comp q448 a') (@HEq.refl _ _) q452 (@eq_of_heq _ q451 q452 q453) :); (@Eq.ndrec _ _ (fun a' => ∀ (a a'_1 : κ.Arr (Obj.prod (X q435) (Obj.prod
                                                             (Y q435) (Z q435))).wire q442), a ≍ a'_1 → Knobs.Arr.comp q448 a ≍ Knobs.Arr.comp a' a'_1) q455 _ (eq_of_heq q450) :) :); (@Eq.ndrec _ _ (fun D' => ∀ (a : κ.Arr q442 q445)
                                                             (a' : κ.Arr q442 D'), a ≍ a' → ∀ (a_1 a'_1 : κ.Arr (Obj.prod (X q435) (Obj.prod (Y q435)
                                                             (Z q435))).wire q442), a_1 ≍ a'_1 → Knobs.Arr.comp a a_1 ≍ Knobs.Arr.comp a' a'_1) q457 _ q447 :) :); (@Eq.ndrec _ _ (fun B' => ∀ (D D' : κ.Wire), D = D' → ∀ (a : κ.Arr q442 D)
                                                             (a' : κ.Arr B' D'), a ≍ a' → ∀ (a_1 : κ.Arr (Obj.prod (X q435) (Obj.prod (Y q435) (Z q435))).wire q442) (a'_1 : κ.Arr (Obj.prod (X q435) (Obj.prod (Y q435)
                                                             (Z q435))).wire B'), a_1 ≍ a'_1 → Knobs.Arr.comp a a_1 ≍ Knobs.Arr.comp a' a'_1) q459 _ q444 :) :);
                                                             (@Eq.ndrec κ.Wire ((Obj.prod (X q435) (Obj.prod (Y q435) (Z q435))).wire) (fun A' => ∀ (B B' : κ.Wire), B = B' → ∀ (D D' : κ.Wire), D = D' → ∀ (a : κ.Arr B D)
                                                                (a' : κ.Arr B' D'), a ≍ a' → ∀ (a_1 : κ.Arr (Obj.prod (X q435) (Obj.prod (Y q435) (Z q435))).wire B)
                                                                (a'_1 : κ.Arr A' B'), a_1 ≍ a'_1 → Knobs.Arr.comp a a_1 ≍ Knobs.Arr.comp a' a'_1) q461 ((Obj.prod (X q436) (Obj.prod (Y q436) (Z q436))).wire) (eq_of_heq q437) ((Obj.prod
                                                                (Y q435) (Z q435)).wire) ((Obj.prod (Y q436) (Z q436)).wire) (eq_of_heq q438) ((Y q435).wire) ((Y q436).wire) (eq_of_heq q439) (Knobs.fst (Y q435).wire (Z q435).wire)
                                                                (Knobs.fst (Y q436).wire (Z q436).wire) q440 (Knobs.snd (X q435).wire (Obj.prod (Y q435) (Z q435)).wire) (Knobs.snd (X q436).wire (Obj.prod (Y q436) (Z q436)).wire) q441 :)
                                                           have q464 := RichMeta.Knot.plug (OnKernel.all q463) (Petit.knotted (Petit.of_knotted q77 q421))
                                                           have q465 := RichMeta.Knot.plug q464 (Petit.knotted (Petit.of_knotted q65 q76))
                                                           have q476 := fun (q466 : NSA.Obj.El I) (q467 : NSA.Obj.El I) (q468 : (Y q466).wire ≍ (Y q467).wire) (q469 : (Z q466).wire ≍ (Z q467).wire) => have q474 := (fun (q470 : κ.Wire)
                                                             (q471 : κ.Wire) (q472 : q470 = q471) => @Eq.ndrec κ.Wire q470 (fun B' => Knobs.fst (Y q466).wire q470 ≍ Knobs.fst (Y q466).wire B') (@HEq.refl _ _) q471 q472 :);
                                                             (@Eq.ndrec κ.Wire ((Y q466).wire) (fun A' => ∀ (B B' : κ.Wire), B = B' → Knobs.fst (Y q466).wire B ≍ Knobs.fst A' B') q474 ((Y q467).wire) (eq_of_heq q468) ((Z q466).wire)
                                                                ((Z q467).wire) (eq_of_heq q469) :)
                                                           have q477 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q476) q58) q64
                                                           have q478 := RichMeta.Knot.plug (RichMeta.Knot.plug q465 q58) q477
                                                           have q489 := fun (q479 : NSA.Obj.El I) (q480 : NSA.Obj.El I) (q481 : (X q479).wire ≍ (X q480).wire) (q482 : (Obj.prod (Y q479) (Z q479)).wire ≍ (Obj.prod (Y q480) (Z q480)).wire) =>
                                                             have q487 := (fun (q483 : κ.Wire) (q484 : κ.Wire) (q485 : q483 = q484) => @Eq.ndrec κ.Wire q483 (fun B' => Knobs.snd (X q479).wire q483 ≍ Knobs.snd (X q479).wire B')
                                                             (@HEq.refl _ _) q484 q485 :); (@Eq.ndrec κ.Wire ((X q479).wire) (fun A' => ∀ (B B' : κ.Wire), B = B' → Knobs.snd (X q479).wire B ≍ Knobs.snd A' B') q487 ((X q480).wire)
                                                                                              (eq_of_heq q481) ((Obj.prod (Y q479) (Z q479)).wire) ((Obj.prod (Y q480) (Z q480)).wire) (eq_of_heq q482) :)
                                                           have q490 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q489) q41) (Petit.knotted (Petit.of_knotted q65 q76))
                                                           have q491 := RichMeta.Knot.plug (RichMeta.Knot.plug q422 q434) (RichMeta.Knot.plug q478 q490)
                                                           have q514 := fun (q492 : Probe) => have q512 := (fun (q493 : Probe) (q494 : NSA.Obj.El (Arr q493.obj q492.obj)) (q495 : NSA.Obj.El q493.obj → NSA.Obj.El I) (q496 : Plot q495) =>
                                                             have q497 := (@Knobs.Coherent.legal_pair _ (@Sig.coherent G κ) q493 :); have q498 := (Plot.app (@legal_wire G κ C q493) (Plot.app (Petit.legal hx q493) q496) :);
                                                             have q499 := (Plot.app (@legal_wire G κ C q493) (Plot.app (Petit.legal hy q493) q496) :); have q500 := (Plot.app (@Obj.legal_prod G κ C q493) (Plot.app
                                                             (Petit.legal hx q493) q496) :); have q501 := (Plot.app (@Plot.app q493 _ _ _ _ _ _ _ (@Obj.legal_prod G κ C q493) _ (Plot.app (Petit.legal hy q493) q496)) (Plot.app
                                                             (Petit.legal hz q493) q496) :); have q502 := (Plot.app (@legal_wire G κ C q493) (Plot.app q500 q501) :); have q503 := (Plot.app (Plot.app (Plot.app q497 q498) q499) q502 :);
                                                             have q504 := (@Knobs.Coherent.legal_fst _ (@Sig.coherent G κ) q493 :); have q505 := (Plot.app (Plot.app q504 q498) (@Plot.app q493 _ _ _ _ _ _ _
                                                             (@legal_wire G κ C q493) _ q501) :); have q506 := (@Knobs.Coherent.legal_comp _ (@Sig.coherent G κ) q493 :); have q507 := (Plot.app (Plot.app q506 q502)
                                                             (@Plot.app q493 _ _ _ _ _ _ _ (@legal_wire G κ C q493) _ q501) :); have q508 := (Plot.app (Plot.app q507 q499) (@Plot.app q493 _ _ _ _ _ _ _
                                                             (@Plot.app q493 _ _ _ _ _ _ _ q504 _ q499) _ (@Plot.app q493 _ _ _ _ _ _ _ (@legal_wire G κ C q493) _ (Plot.app (Petit.legal hz q493) q496))) :);
                                                             have q509 := (@Knobs.Coherent.legal_snd _ (@Sig.coherent G κ) q493 :); have q510 := (Plot.app (Plot.app q509 q498) (@Plot.app q493 _ _ _ _ _ _ _
                                                             (@legal_wire G κ C q493) _ q501) :); (Plot.app (Plot.app q503 q505) (Plot.app q508 q510) :) :);
                                                             (@plot_fun q492 (fun i => NSA.Obj.El I) (fun i x => κ.Arr (Obj.prod (X x) (Obj.prod (Y x) (Z x))).wire (Knobs.prod (X x).wire (Y x).wire)) (internalSpace Dyn) (internalSpace Dyn)
                                                                (fun i => instLawElInternalSpaceDyn I) (fun i x => κ.arrLaw (Obj.prod (X x) (Obj.prod (Y x) (Z x))).wire (Knobs.prod (X x).wire (Y x).wire)) (fun i i_1 => Knobs.Arr.pair
                                                                (Knobs.fst (X i_1).wire (Obj.prod (Y i_1) (Z i_1)).wire) (Knobs.Arr.comp (Knobs.fst (Y i_1).wire (Z i_1).wire) (Knobs.snd (X i_1).wire (Obj.prod (Y i_1)
                                                                (Z i_1)).wire))) q512 :)
                                                           have q516 := fun (q515 : NSA.Obj.El I) => @after._proof_2 G κ C (X q515) (Y q515) (Z q515)
                                                           have q517 := @Descends.rich_pull _ _ _ qi1 _ _ _ _ q269 q378 hr _ (Petit.of_knotted q491 q514) q516
                                                           have q539 := fun (q518 : NSA.Obj.El I) (q519 : NSA.Obj.El I) (q520 : Knobs.prod (X q518).wire (Z q518).wire ≍ Knobs.prod (X q519).wire (Z q519).wire) (q521 : Zone.prod (X q518).num
                                                             (Z q518).num ≍ Zone.prod (X q519).num (Z q519).num) (q522 : Zone.prod (X q518).den (Z q518).den ≍ Zone.prod (X q519).den (Z q519).den) => have q537 := (fun (q523 : C.Zone
                                                             (Knobs.prod (X q518).wire (Z q518).wire)) (q524 : C.Zone (Knobs.prod (X q518).wire (Z q518).wire)) (q525 : q523 ≍ q524) => have q535 := (fun (q526 : C.Zone (Knobs.prod
                                                             (X q518).wire (Z q518).wire)) (q527 : C.Zone (Knobs.prod (X q518).wire (Z q518).wire)) (q528 : q526 ≍ q527) => have q533 := (fun (q529 : q526 ≤ q523) (q530 : q526 ≤ q523)
                                                             (q531 : q529 ≍ q530) => @Eq.ndrec _ q529 (fun (le' : q526 ≤ q523) =>
                                                             { wire := Knobs.prod (X q518).wire
                                                                 (Z q518).wire, num := q523, den := q526, le := q529 : HX.Obj C } ≍ { wire := Knobs.prod (X q518).wire (Z q518).wire, num := q523, den := q526, le := le' : HX.Obj C })
                                                             (@HEq.refl _ _) q530 (@eq_of_heq _ q529 q530 q531) :); (@Eq.ndrec _ _ (fun (den' : C.Zone (Knobs.prod (X q518).wire (Z q518).wire)) => ∀ (le : q526 ≤ q523)
                                                             (le' : den' ≤ q523), le ≍ le' → { wire := Knobs.prod (X q518).wire
                                                                                                 (Z q518).wire, num := q523, den := q526, le := le : HX.Obj C } ≍ { wire := Knobs.prod (X q518).wire (Z q518).wire, num := q523, den := den', le := le' : HX.Obj C }) q533 _
                                                             (eq_of_heq q528) :) :); (@Eq.ndrec _ _ (fun (num' : C.Zone (Knobs.prod (X q518).wire (Z q518).wire)) => ∀ (den den' : C.Zone (Knobs.prod (X q518).wire
                                                             (Z q518).wire)), den ≍ den' → ∀ (le : den ≤ q523)
                                                             (le' : den' ≤ num'), le ≍ le' → { wire := Knobs.prod (X q518).wire
                                                                                                 (Z q518).wire, num := q523, den := den, le := le : HX.Obj C } ≍ { wire := Knobs.prod (X q518).wire (Z q518).wire, num := num', den := den', le := le' : HX.Obj C }) q535 _
                                                             (eq_of_heq q525) :) :); (@Eq.ndrec κ.Wire (Knobs.prod (X q518).wire (Z q518).wire) (fun (wire' : κ.Wire) => ∀ (num : C.Zone (Knobs.prod (X q518).wire (Z q518).wire))
                                                                                        (num' : C.Zone wire'), num ≍ num' → ∀ (den : C.Zone (Knobs.prod (X q518).wire (Z q518).wire)) (den' : C.Zone wire'), den ≍ den' → ∀ (le : den ≤ num)
                                                                                        (le' : den' ≤ num'), le ≍ le' → { wire := Knobs.prod (X q518).wire
                                                                                                                            (Z q518).wire, num := num, den := den, le := le : HX.Obj C } ≍ { wire := wire', num := num', den := den', le := le' : HX.Obj C }) q537
                                                                                        (Knobs.prod (X q519).wire (Z q519).wire) (eq_of_heq q520) (Zone.prod (X q518).num (Z q518).num) (Zone.prod (X q519).num (Z q519).num) q521 (Zone.prod
                                                                                        (X q518).den (Z q518).den) (Zone.prod (X q519).den (Z q519).den) q522 (@Obj.prod._proof_1 G κ C (X q518) (Z q518)) (@Obj.prod._proof_1 G κ C (X q519)
                                                                                        (Z q519)) (@RichMeta.Knot.proof _ _ (@Obj.prod._proof_1 G κ C (X q518) (Z q518)) (@Obj.prod._proof_1 G κ C (X q519) (Z q519))) :)
                                                           have q550 := fun (q540 : NSA.Obj.El I) (q541 : NSA.Obj.El I) (q542 : (X q540).wire ≍ (X q541).wire) (q543 : (Z q540).wire ≍ (Z q541).wire) => have q548 := (fun (q544 : κ.Wire)
                                                             (q545 : κ.Wire) (q546 : q544 = q545) => @Eq.ndrec _ q544 (fun a' => Knobs.prod (X q540).wire q544 ≍ Knobs.prod (X q540).wire a') (@HEq.refl κ.Wire (Knobs.prod
                                                             (X q540).wire q544)) q545 q546 :); (@Eq.ndrec κ.Wire ((X q540).wire) (fun a' => ∀ (a a'_1 : κ.Wire), a = a'_1 → Knobs.prod (X q540).wire a ≍ Knobs.prod a' a'_1) q548
                                                                                                   ((X q541).wire) (eq_of_heq q542) ((Z q540).wire) ((Z q541).wire) (eq_of_heq q543) :)
                                                           have q551 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q550) q41) q64
                                                           have q575 := fun (q552 : NSA.Obj.El I) (q553 : NSA.Obj.El I) (q554 : (X q552).wire ≍ (X q553).wire) (q555 : (Z q552).wire ≍ (Z q553).wire) (q556 : (X q552).num ≍ (X q553).num)
                                                             (q557 : (Z q552).num ≍ (Z q553).num) => have q573 := (fun (q558 : κ.Wire) (q559 : κ.Wire) (q560 : q558 = q559) => have q571 := (fun (q561 : C.Zone (X q552).wire) (q562 : C.Zone
                                                             (X q552).wire) (q563 : q561 ≍ q562) => have q569 := (fun (q564 : C.Zone q558) (q565 : C.Zone q558) (q566 : q564 ≍ q565) => have q567 := (@HEq.refl (C.Zone (Knobs.prod
                                                             (X q552).wire q558)) (Zone.prod q561 q564) :); (@Eq.ndrec (C.Zone q558) q564 (fun V' => Zone.prod q561 q564 ≍ Zone.prod q561 V') q567 q565 (eq_of_heq q566) :) :); (@Eq.ndrec _ _
                                                             (fun U' => ∀ (V V' : C.Zone q558), V ≍ V' → Zone.prod q561 V ≍ Zone.prod U' V') q569 _ (eq_of_heq q563) :) :); (@Eq.ndrec _ _ (fun B' => ∀ (U U' : C.Zone
                                                             (X q552).wire), U ≍ U' → ∀ (V : C.Zone q558) (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q571 _ q560 :) :);
                                                             (@Eq.ndrec κ.Wire ((X q552).wire) (fun A' => ∀ (B B' : κ.Wire), B = B' → ∀ (U : C.Zone (X q552).wire) (U' : C.Zone A'), U ≍ U' → ∀ (V : C.Zone B)
                                                                (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q573 ((X q553).wire) (eq_of_heq q554) ((Z q552).wire) ((Z q553).wire) (eq_of_heq q555) ((X q552).num)
                                                                ((X q553).num) q556 ((Z q552).num) ((Z q553).num) q557 :)
                                                           have q576 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q575) q41) q64
                                                           have q577 := RichMeta.Knot.plug (RichMeta.Knot.plug q576 q108) q145
                                                           have q578 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q539) q551) q577
                                                           have q602 := fun (q579 : NSA.Obj.El I) (q580 : NSA.Obj.El I) (q581 : (X q579).wire ≍ (X q580).wire) (q582 : (Z q579).wire ≍ (Z q580).wire) (q583 : (X q579).den ≍ (X q580).den)
                                                             (q584 : (Z q579).den ≍ (Z q580).den) => have q600 := (fun (q585 : κ.Wire) (q586 : κ.Wire) (q587 : q585 = q586) => have q598 := (fun (q588 : C.Zone (X q579).wire) (q589 : C.Zone
                                                             (X q579).wire) (q590 : q588 ≍ q589) => have q596 := (fun (q591 : C.Zone q585) (q592 : C.Zone q585) (q593 : q591 ≍ q592) => have q594 := (@HEq.refl (C.Zone (Knobs.prod
                                                             (X q579).wire q585)) (Zone.prod q588 q591) :); (@Eq.ndrec (C.Zone q585) q591 (fun V' => Zone.prod q588 q591 ≍ Zone.prod q588 V') q594 q592 (eq_of_heq q593) :) :); (@Eq.ndrec _ _
                                                             (fun U' => ∀ (V V' : C.Zone q585), V ≍ V' → Zone.prod q588 V ≍ Zone.prod U' V') q596 _ (eq_of_heq q590) :) :); (@Eq.ndrec _ _ (fun B' => ∀ (U U' : C.Zone
                                                             (X q579).wire), U ≍ U' → ∀ (V : C.Zone q585) (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q598 _ q587 :) :);
                                                             (@Eq.ndrec κ.Wire ((X q579).wire) (fun A' => ∀ (B B' : κ.Wire), B = B' → ∀ (U : C.Zone (X q579).wire) (U' : C.Zone A'), U ≍ U' → ∀ (V : C.Zone B)
                                                                (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q600 ((X q580).wire) (eq_of_heq q581) ((Z q579).wire) ((Z q580).wire) (eq_of_heq q582) ((X q579).den)
                                                                ((X q580).den) q583 ((Z q579).den) ((Z q580).den) q584 :)
                                                           have q603 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q602) q41) q64
                                                           have q604 := RichMeta.Knot.plug (RichMeta.Knot.plug q603 q192) q229
                                                           have q625 := fun (q605 : Probe) => have q623 := (fun (q606 : Probe) (q607 : NSA.Obj.El (Arr q606.obj q605.obj)) (q608 : NSA.Obj.El q606.obj → NSA.Obj.El I) (q609 : Plot q608) =>
                                                             have q610 := (@Knobs.Coherent.legal_prod _ (@Sig.coherent G κ) q606 :); have q611 := (Plot.app (@legal_wire G κ C q606) (Plot.app (Petit.legal hx q606) q609) :);
                                                             have q612 := (Plot.app (@legal_wire G κ C q606) (Plot.app (Petit.legal hz q606) q609) :); have q613 := (Plot.app (@Obj.legal_mk G κ C q606) (Plot.app
                                                             (Plot.app q610 q611) q612) :); have q614 := (Plot.app (Plot.app (@Zone.legal_prod G κ C q606) q611) q612 :); have q615 := (Plot.app (@legal_num G κ C q606) (Plot.app
                                                             (Petit.legal hx q606) q609) :); have q616 := (Plot.app (Plot.app q614 q615) (@Plot.app q606 _ _ _ _ _ _ _ (@legal_num G κ C q606) _ (Plot.app (Petit.legal hz q606) q609)) :);
                                                             have q617 := (Plot.app (@legal_den G κ C q606) (Plot.app (Petit.legal hx q606) q609) :); have q618 := (Plot.app (Plot.app q614 q617) (@Plot.app q606 _ _ _ _ _ _ _
                                                             (@legal_den G κ C q606) _ (Plot.app (Petit.legal hz q606) q609)) :); have q621 := (fun (q619 : NSA.Obj.El q606.obj) => @Obj.prod._proof_1 G κ C (X (q608 q619)) (Z (q608 q619)) :);
                                                             (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q613 q616) q618) q621 (@plot_proof q606 _ q621) :) :);
                                                             (@plot_fun q605 (fun i => NSA.Obj.El I) (fun i x => HX.Obj C) (internalSpace Dyn) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G κ C)
                                                                (@zoneSpace G κ C))) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i i_1 =>
                                                                { wire := Knobs.prod (X i_1).wire (Z i_1).wire, num := Zone.prod (X i_1).num (Z i_1).num, den := Zone.prod (X i_1).den (Z i_1).den, le := q266 (X i_1) (Z i_1) }) q623 :)
                                                           have q626 := Petit.of_knotted (RichMeta.Knot.plug q578 q604) q625
                                                           have q655 := fun (q627 : NSA.Obj.El I) (q628 : NSA.Obj.El I) (q629 : (X q627).wire ≍ (X q628).wire) (q630 : (Z q627).wire ≍ (Z q628).wire) (q631 : (Obj.prod (X q627) (Obj.prod
                                                             (Y q627) (Z q627))).wire ≍ (Obj.prod (X q628) (Obj.prod (Y q628) (Z q628))).wire) (q632 : Knobs.fst (X q627).wire (Obj.prod (Y q627) (Z q627)).wire ≍ Knobs.fst (X q628).wire
                                                             (Obj.prod (Y q628) (Z q628)).wire) (q633 : Knobs.Arr.comp (Knobs.snd (Y q627).wire (Z q627).wire) (Knobs.snd (X q627).wire (Obj.prod (Y q627) (Z q627)).wire) ≍ Knobs.Arr.comp
                                                             (Knobs.snd (Y q628).wire (Z q628).wire) (Knobs.snd (X q628).wire (Obj.prod (Y q628) (Z q628)).wire)) => have q653 := (fun (q634 : κ.Wire) (q635 : κ.Wire) (q636 : q634 = q635) =>
                                                             have q651 := (fun (q637 : κ.Wire) (q638 : κ.Wire) (q639 : q637 = q638) => have q649 := (fun (q640 : κ.Arr q637 (X q627).wire) (q641 : κ.Arr q637 (X q627).wire)
                                                             (q642 : q640 ≍ q641) => have q647 := (fun (q643 : κ.Arr q637 q634) (q644 : κ.Arr q637 q634) (q645 : q643 ≍ q644) => @Eq.ndrec (κ.Arr q637 q634) q643 (fun a' =>
                                                             Knobs.Arr.pair q640 q643 ≍ Knobs.Arr.pair q640 a') (@HEq.refl _ _) q644 (eq_of_heq q645) :); (@Eq.ndrec _ _ (fun a' =>
                                                             ∀ (a a'_1 : κ.Arr q637 q634), a ≍ a'_1 → Knobs.Arr.pair q640 a ≍ Knobs.Arr.pair a' a'_1) q647 _ (eq_of_heq q642) :) :); (@Eq.ndrec _ _ (fun D' => ∀ (a : κ.Arr q637 (X q627).wire)
                                                             (a' : κ.Arr D' (X q627).wire), a ≍ a' → ∀ (a_1 : κ.Arr q637 q634) (a'_1 : κ.Arr D' q634), a_1 ≍ a'_1 → Knobs.Arr.pair a a_1 ≍ Knobs.Arr.pair a' a'_1) q649 _ q639 :) :);
                                                             (@Eq.ndrec _ _ (fun B' => ∀ (D D' : κ.Wire), D = D' → ∀ (a : κ.Arr D (X q627).wire) (a' : κ.Arr D' (X q627).wire), a ≍ a' → ∀ (a_1 : κ.Arr D q634)
                                                             (a'_1 : κ.Arr D' B'), a_1 ≍ a'_1 → Knobs.Arr.pair a a_1 ≍ Knobs.Arr.pair a' a'_1) q651 _ q636 :) :);
                                                             (@Eq.ndrec κ.Wire ((X q627).wire) (fun A' => ∀ (B B' : κ.Wire), B = B' → ∀ (D D' : κ.Wire), D = D' → ∀ (a : κ.Arr D (X q627).wire) (a' : κ.Arr D' A'), a ≍ a' → ∀ (a_1 : κ.Arr D B)
                                                                (a'_1 : κ.Arr D' B'), a_1 ≍ a'_1 → Knobs.Arr.pair a a_1 ≍ Knobs.Arr.pair a' a'_1) q653 ((X q628).wire) (eq_of_heq q629) ((Z q627).wire) ((Z q628).wire) (eq_of_heq q630)
                                                                ((Obj.prod (X q627) (Obj.prod (Y q627) (Z q627))).wire) ((Obj.prod (X q628) (Obj.prod (Y q628) (Z q628))).wire) (eq_of_heq q631) (Knobs.fst (X q627).wire (Obj.prod (Y q627)
                                                                (Z q627)).wire) (Knobs.fst (X q628).wire (Obj.prod (Y q628) (Z q628)).wire) q632 (Knobs.Arr.comp (Knobs.snd (Y q627).wire (Z q627).wire) (Knobs.snd (X q627).wire (Obj.prod
                                                                (Y q627) (Z q627)).wire)) (Knobs.Arr.comp (Knobs.snd (Y q628).wire (Z q628).wire) (Knobs.snd (X q628).wire (Obj.prod (Y q628) (Z q628)).wire)) q633 :)
                                                           have q656 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q655) q41) q64
                                                           have q657 := RichMeta.Knot.plug q656 (Petit.knotted (Petit.of_knotted q77 q421))
                                                           have q686 := fun (q658 : NSA.Obj.El I) (q659 : NSA.Obj.El I) (q660 : (Obj.prod (X q658) (Obj.prod (Y q658) (Z q658))).wire ≍ (Obj.prod (X q659) (Obj.prod (Y q659) (Z q659))).wire)
                                                             (q661 : (Obj.prod (Y q658) (Z q658)).wire ≍ (Obj.prod (Y q659) (Z q659)).wire) (q662 : (Z q658).wire ≍ (Z q659).wire) (q663 : Knobs.snd (Y q658).wire (Z q658).wire ≍ Knobs.snd
                                                             (Y q659).wire (Z q659).wire) (q664 : Knobs.snd (X q658).wire (Obj.prod (Y q658) (Z q658)).wire ≍ Knobs.snd (X q659).wire (Obj.prod (Y q659) (Z q659)).wire) => have q684 := (fun
                                                             (q665 : κ.Wire) (q666 : κ.Wire) (q667 : q665 = q666) => have q682 := (fun (q668 : κ.Wire) (q669 : κ.Wire) (q670 : q668 = q669) => have q680 := (fun (q671 : κ.Arr q665 q668)
                                                             (q672 : κ.Arr q665 q668) (q673 : q671 ≍ q672) => have q678 := (fun (q674 : κ.Arr (Obj.prod (X q658) (Obj.prod (Y q658) (Z q658))).wire q665) (q675 : κ.Arr (Obj.prod (X q658)
                                                             (Obj.prod (Y q658) (Z q658))).wire q665) (q676 : q674 ≍ q675) => @Eq.ndrec (κ.Arr (Obj.prod (X q658) (Obj.prod (Y q658) (Z q658))).wire q665) q674 (fun a' =>
                                                             Knobs.Arr.comp q671 q674 ≍ Knobs.Arr.comp q671 a') (@HEq.refl _ _) q675 (@eq_of_heq _ q674 q675 q676) :); (@Eq.ndrec _ _ (fun a' => ∀ (a a'_1 : κ.Arr (Obj.prod (X q658) (Obj.prod
                                                             (Y q658) (Z q658))).wire q665), a ≍ a'_1 → Knobs.Arr.comp q671 a ≍ Knobs.Arr.comp a' a'_1) q678 _ (eq_of_heq q673) :) :); (@Eq.ndrec _ _ (fun D' => ∀ (a : κ.Arr q665 q668)
                                                             (a' : κ.Arr q665 D'), a ≍ a' → ∀ (a_1 a'_1 : κ.Arr (Obj.prod (X q658) (Obj.prod (Y q658)
                                                             (Z q658))).wire q665), a_1 ≍ a'_1 → Knobs.Arr.comp a a_1 ≍ Knobs.Arr.comp a' a'_1) q680 _ q670 :) :); (@Eq.ndrec _ _ (fun B' => ∀ (D D' : κ.Wire), D = D' → ∀ (a : κ.Arr q665 D)
                                                             (a' : κ.Arr B' D'), a ≍ a' → ∀ (a_1 : κ.Arr (Obj.prod (X q658) (Obj.prod (Y q658) (Z q658))).wire q665) (a'_1 : κ.Arr (Obj.prod (X q658) (Obj.prod (Y q658)
                                                             (Z q658))).wire B'), a_1 ≍ a'_1 → Knobs.Arr.comp a a_1 ≍ Knobs.Arr.comp a' a'_1) q682 _ q667 :) :);
                                                             (@Eq.ndrec κ.Wire ((Obj.prod (X q658) (Obj.prod (Y q658) (Z q658))).wire) (fun A' => ∀ (B B' : κ.Wire), B = B' → ∀ (D D' : κ.Wire), D = D' → ∀ (a : κ.Arr B D)
                                                                (a' : κ.Arr B' D'), a ≍ a' → ∀ (a_1 : κ.Arr (Obj.prod (X q658) (Obj.prod (Y q658) (Z q658))).wire B)
                                                                (a'_1 : κ.Arr A' B'), a_1 ≍ a'_1 → Knobs.Arr.comp a a_1 ≍ Knobs.Arr.comp a' a'_1) q684 ((Obj.prod (X q659) (Obj.prod (Y q659) (Z q659))).wire) (eq_of_heq q660) ((Obj.prod
                                                                (Y q658) (Z q658)).wire) ((Obj.prod (Y q659) (Z q659)).wire) (eq_of_heq q661) ((Z q658).wire) ((Z q659).wire) (eq_of_heq q662) (Knobs.snd (Y q658).wire (Z q658).wire)
                                                                (Knobs.snd (Y q659).wire (Z q659).wire) q663 (Knobs.snd (X q658).wire (Obj.prod (Y q658) (Z q658)).wire) (Knobs.snd (X q659).wire (Obj.prod (Y q659) (Z q659)).wire) q664 :)
                                                           have q687 := RichMeta.Knot.plug (OnKernel.all q686) (Petit.knotted (Petit.of_knotted q77 q421))
                                                           have q688 := RichMeta.Knot.plug q687 (Petit.knotted (Petit.of_knotted q65 q76))
                                                           have q699 := fun (q689 : NSA.Obj.El I) (q690 : NSA.Obj.El I) (q691 : (Y q689).wire ≍ (Y q690).wire) (q692 : (Z q689).wire ≍ (Z q690).wire) => have q697 := (fun (q693 : κ.Wire)
                                                             (q694 : κ.Wire) (q695 : q693 = q694) => @Eq.ndrec κ.Wire q693 (fun B' => Knobs.snd (Y q689).wire q693 ≍ Knobs.snd (Y q689).wire B') (@HEq.refl _ _) q694 q695 :);
                                                             (@Eq.ndrec κ.Wire ((Y q689).wire) (fun A' => ∀ (B B' : κ.Wire), B = B' → Knobs.snd (Y q689).wire B ≍ Knobs.snd A' B') q697 ((Y q690).wire) (eq_of_heq q691) ((Z q689).wire)
                                                                ((Z q690).wire) (eq_of_heq q692) :)
                                                           have q700 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q699) q58) q64
                                                           have q701 := RichMeta.Knot.plug (RichMeta.Knot.plug q688 q64) q700
                                                           have q702 := RichMeta.Knot.plug (RichMeta.Knot.plug q657 q434) (RichMeta.Knot.plug q701 q490)
                                                           have q726 := fun (q703 : Probe) => have q724 := (fun (q704 : Probe) (q705 : NSA.Obj.El (Arr q704.obj q703.obj)) (q706 : NSA.Obj.El q704.obj → NSA.Obj.El I) (q707 : Plot q706) =>
                                                             have q708 := (@Knobs.Coherent.legal_pair _ (@Sig.coherent G κ) q704 :); have q709 := (Plot.app (@legal_wire G κ C q704) (Plot.app (Petit.legal hx q704) q707) :);
                                                             have q710 := (Plot.app (@legal_wire G κ C q704) (Plot.app (Petit.legal hz q704) q707) :); have q711 := (Plot.app (@Obj.legal_prod G κ C q704) (Plot.app
                                                             (Petit.legal hx q704) q707) :); have q712 := (Plot.app (@Obj.legal_prod G κ C q704) (Plot.app (Petit.legal hy q704) q707) :); have q713 := (Plot.app q712 (Plot.app
                                                             (Petit.legal hz q704) q707) :); have q714 := (Plot.app (@legal_wire G κ C q704) (Plot.app q711 q713) :); have q715 := (Plot.app (Plot.app (Plot.app q708 q709) q710) q714 :);
                                                             have q716 := (@Knobs.Coherent.legal_fst _ (@Sig.coherent G κ) q704 :); have q717 := (Plot.app (Plot.app q716 q709) (@Plot.app q704 _ _ _ _ _ _ _
                                                             (@legal_wire G κ C q704) _ q713) :); have q718 := (@Knobs.Coherent.legal_comp _ (@Sig.coherent G κ) q704 :); have q719 := (Plot.app (Plot.app q718 q714)
                                                             (@Plot.app q704 _ _ _ _ _ _ _ (@legal_wire G κ C q704) _ q713) :); have q720 := (@Knobs.Coherent.legal_snd _ (@Sig.coherent G κ) q704 :); have q721 := (Plot.app q720
                                                             (@Plot.app q704 _ _ _ _ _ _ _ (@legal_wire G κ C q704) _ (Plot.app (Petit.legal hy q704) q707)) :); have q722 := (Plot.app (Plot.app q719 q710) (Plot.app q721 q710) :);
                                                             have q723 := (Plot.app q722 (@Plot.app q704 _ _ _ _ _ _ _ (@Plot.app q704 _ _ _ _ _ _ _ q720 _ q709) _ (@Plot.app q704 _ _ _ _ _ _ _ (@legal_wire G κ C q704) _ q713)) :);
                                                             (Plot.app (Plot.app q715 q717) q723 :) :); (@plot_fun q703 (fun i => NSA.Obj.El I) (fun i x => κ.Arr (Obj.prod (X x) (Obj.prod (Y x) (Z x))).wire (Knobs.prod (X x).wire
                                                                                                           (Z x).wire)) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x => κ.arrLaw (Obj.prod (X x)
                                                                                                           (Obj.prod (Y x) (Z x))).wire (Knobs.prod (X x).wire (Z x).wire)) (fun i i_1 => Knobs.Arr.pair (Knobs.fst (X i_1).wire (Obj.prod
                                                                                                           (Y i_1) (Z i_1)).wire) (Knobs.Arr.comp (Knobs.snd (Y i_1).wire (Z i_1).wire) (Knobs.snd (X i_1).wire (Obj.prod (Y i_1)
                                                                                                           (Z i_1)).wire))) q724 :)
                                                           have q728 := fun (q727 : NSA.Obj.El I) => @after._proof_1 G κ C (X q727) (Y q727) (Z q727)
                                                           have q729 := @Descends.rich_pull _ _ _ qi1 _ _ _ _ q269 q626 hs _ (Petit.of_knotted q702 q726) q728
                                                           exact @rich_inf _ _ _ qi1 _ _ _ _ q517 q729)

end Obj.Sub

namespace Hom

variable {f : ∀ i, X i ⟶ₕ Y i} (hf : Richly (fun i => (f i).graph))
include hx hy hf

include hu in
theorem rich_image : Richly (fun i => (f i).image (U i)) := by unfold image; (set_option backward.isDefEq.respectTransparency false in
                                                                              rename_i qi1
                                                                              exact @Obj.Sub.rich_relImage _ _ _ qi1 _ _ _ _ hx hy hu _ hf)

include hv in
theorem rich_preimage : Richly (fun i => (f i).preimage (V i)) := by unfold preimage; (set_option backward.isDefEq.respectTransparency false in
                                                                                       rename_i qi1
                                                                                       exact @Obj.Sub.rich_relPreimage _ _ _ qi1 _ _ _ _ hx hy hv _ hf)

theorem rich_ker : Richly (fun i => (f i).ker) := by unfold ker; (set_option backward.isDefEq.respectTransparency false in
                                                                  rename_i qi1
                                                                  have q12 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) (q3 : Obj.Sub (Y q1) ≍ Obj.Sub (Y q2)) (q4 : HEq (α := Bot (Obj.Sub (Y q1))) Obj.Sub.instBot (β := Bot (Obj.Sub
                                                                    (Y q2))) Obj.Sub.instBot) => have q10 := (fun (q5 : Bot (Obj.Sub (Y q1))) (q6 : Bot (Obj.Sub (Y q1))) (q7 : q5 ≍ q6) => have q8 := (@HEq.refl (Obj.Sub (Y q1)) (@Bot.bot
                                                                    (Obj.Sub (Y q1)) q5) :); (@Eq.ndrec (Bot (Obj.Sub (Y q1))) q5 (fun (self' : Bot (Obj.Sub (Y q1))) => @HEq (Obj.Sub (Y q1)) (@Bot.bot (Obj.Sub (Y q1)) q5) (Obj.Sub
                                                                    (Y q1)) ⊥) q8 q6 (eq_of_heq q7) :) :); (@Eq.ndrec (Type 1) (Obj.Sub (Y q1)) (fun (α' : Type 1) => ∀ (self : Bot (Obj.Sub (Y q1))) (self' : Bot α'), self ≍ self' → HEq
                                                                                                              (α := Obj.Sub (Y q1)) ⊥ (β := α') ⊥) q10 (Obj.Sub (Y q2)) (eq_of_heq q3) Obj.Sub.instBot Obj.Sub.instBot q4 :)
                                                                  have q17 := fun (q13 : NSA.Obj.El I) (q14 : NSA.Obj.El I) (q15 : Y q13 ≍ Y q14) => @Eq.ndrec (HX.Obj C) (Y q13) (fun X' => Obj.Sub (Y q13) ≍ Obj.Sub X') (@HEq.refl (Type 1)
                                                                    (Obj.Sub (Y q13))) (Y q14) (eq_of_heq q15)
                                                                  have q18 := RichMeta.Knot.plug (OnKernel.all q17) (@Petit.knotted I _ _ _ Y hy)
                                                                  have q24 := fun (q19 : NSA.Obj.El I) (q20 : NSA.Obj.El I) (q21 : Y q19 ≍ Y q20) => have q22 := (@HEq.refl (Bot (Obj.Sub (Y q19))) Obj.Sub.instBot :);
                                                                    (@Eq.ndrec (HX.Obj C) (Y q19) (fun (X' : HX.Obj C) => HEq (α := Bot (Obj.Sub (Y q19))) Obj.Sub.instBot (β := Bot (Obj.Sub X')) Obj.Sub.instBot) q22 (Y q20)
                                                                       (eq_of_heq q21) :)
                                                                  have q25 := RichMeta.Knot.plug (OnKernel.all q24) (@Petit.knotted I _ _ _ Y hy)
                                                                  have q26 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q12) q18) q25
                                                                  have q35 := fun (q27 : Probe) => have q33 := (fun (q28 : Probe) (q29 : NSA.Obj.El (Arr q28.obj q27.obj)) (q30 : NSA.Obj.El q28.obj → NSA.Obj.El I) (q31 : Plot q30) =>
                                                                    Plot.app (@Obj.Sub.legal_bot G κ C q28) (Plot.app (Petit.legal hy q28) q31) :);
                                                                    (@plot_fun q27 (fun i => NSA.Obj.El I) (fun i x => Obj.Sub (Y x)) (internalSpace Dyn) C.zoneSpace (fun i => instLawElInternalSpaceDyn I) (fun i x =>
                                                                       Obj.Sub.instLawZoneSpace) (fun i i_1 => ⊥) q33 :)
                                                                  have q36 := @Obj.Sub.rich_petit _ _ _ qi1 _ _ _ hy (Petit.of_knotted q26 q35)
                                                                  exact @rich_preimage _ _ _ qi1 _ _ _ _ hx hy q36 _ hf)

theorem rich_range : Richly (fun i => (f i).range) := by unfold range; (set_option backward.isDefEq.respectTransparency false in
                                                                        rename_i qi1
                                                                        have q12 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) (q3 : Obj.Sub (X q1) ≍ Obj.Sub (X q2)) (q4 : HEq (α := Top (Obj.Sub (X q1))) Obj.Sub.instTop (β := Top (Obj.Sub
                                                                          (X q2))) Obj.Sub.instTop) => have q10 := (fun (q5 : Top (Obj.Sub (X q1))) (q6 : Top (Obj.Sub (X q1))) (q7 : q5 ≍ q6) => have q8 := (@HEq.refl (Obj.Sub (X q1))
                                                                          (@Top.top (Obj.Sub (X q1)) q5) :); (@Eq.ndrec (Top (Obj.Sub (X q1))) q5 (fun (self' : Top (Obj.Sub (X q1))) => @HEq (Obj.Sub (X q1)) (@Top.top (Obj.Sub (X q1)) q5)
                                                                          (Obj.Sub (X q1)) ⊤) q8 q6 (eq_of_heq q7) :) :); (@Eq.ndrec (Type 1) (Obj.Sub (X q1)) (fun (α' : Type 1) => ∀ (self : Top (Obj.Sub (X q1)))
                                                                                                                             (self' : Top α'), self ≍ self' → HEq (α := Obj.Sub (X q1)) ⊤ (β := α') ⊤) q10 (Obj.Sub (X q2))
                                                                                                                             (eq_of_heq q3) Obj.Sub.instTop Obj.Sub.instTop q4 :)
                                                                        have q17 := fun (q13 : NSA.Obj.El I) (q14 : NSA.Obj.El I) (q15 : X q13 ≍ X q14) => @Eq.ndrec (HX.Obj C) (X q13) (fun X' => Obj.Sub (X q13) ≍ Obj.Sub X') (@HEq.refl
                                                                          (Type 1) (Obj.Sub (X q13))) (X q14) (eq_of_heq q15)
                                                                        have q18 := RichMeta.Knot.plug (OnKernel.all q17) (@Petit.knotted I _ _ _ X hx)
                                                                        have q24 := fun (q19 : NSA.Obj.El I) (q20 : NSA.Obj.El I) (q21 : X q19 ≍ X q20) => have q22 := (@HEq.refl (Top (Obj.Sub (X q19))) Obj.Sub.instTop :);
                                                                          (@Eq.ndrec (HX.Obj C) (X q19) (fun (X' : HX.Obj C) => HEq (α := Top (Obj.Sub (X q19))) Obj.Sub.instTop (β := Top (Obj.Sub X')) Obj.Sub.instTop) q22 (X q20)
                                                                             (eq_of_heq q21) :)
                                                                        have q25 := RichMeta.Knot.plug (OnKernel.all q24) (@Petit.knotted I _ _ _ X hx)
                                                                        have q26 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q12) q18) q25
                                                                        have q35 := fun (q27 : Probe) => have q33 := (fun (q28 : Probe) (q29 : NSA.Obj.El (Arr q28.obj q27.obj)) (q30 : NSA.Obj.El q28.obj → NSA.Obj.El I) (q31 : Plot q30) =>
                                                                          Plot.app (@Obj.Sub.legal_top G κ C q28) (Plot.app (Petit.legal hx q28) q31) :);
                                                                          (@plot_fun q27 (fun i => NSA.Obj.El I) (fun i x => Obj.Sub (X x)) (internalSpace Dyn) C.zoneSpace (fun i => instLawElInternalSpaceDyn I) (fun i x =>
                                                                             Obj.Sub.instLawZoneSpace) (fun i i_1 => ⊤) q33 :)
                                                                        have q36 := @Obj.Sub.rich_petit _ _ _ qi1 _ _ _ hx (Petit.of_knotted q26 q35)
                                                                        exact @rich_image _ _ _ qi1 _ _ _ _ hx hy q36 _ hf)

theorem twoway_rank : TwoWay (fun i => (f i).rank) := by unfold rank; (set_option backward.isDefEq.respectTransparency false in
                                                                       rename_i qi1
                                                                       exact @Obj.Sub.twoway_dim _ _ _ qi1 _ _ _ hy (@rich_range _ _ _ qi1 _ _ _ hx hy _ hf))

end Hom
end OAI.NumberTheory.RankCircuits.HX
