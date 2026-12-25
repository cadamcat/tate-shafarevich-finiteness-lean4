-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Kayak.Road

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Kayak
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current

def bill (Y : Run V) (i : Time) (w : Stream) (C S T L R : Mask) :=
  gap
    (Y (hval i) w (S ∪ C ∪ L))
    (Y (hval i) w (T ∪ C ∪ L))
    (Y (hval i) w (T ∪ C ∪ R))
    (Y (hval i) w (S ∪ C ∪ R))

set_option maxRecDepth 100000 in
theorem legal_bill : Legal (@bill G κ C) := by unfold bill; (set_option backward.isDefEq.respectTransparency false in
                                                                      let q10 := internalSpace Dyn
                                                                      let q11 := Space.hom q10 (Space.hom q10 (Space.hom q10 (Space.hom q10 (Flag.space C))))
                                                                      have q51 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                                                                      have q52 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                                                                      have q53 := @instAirArrOfSmallRoot _ _ instSmallRootCol (@instAirOfSmallRoot _ q52)
                                                                      have q54 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q51 q53)
                                                                      have q58 := @instNonemptyElProdObj _ _ (@tape_nonempty Col Row) (@tape_nonempty Col Row)
                                                                      have q64 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
                                                                      have q72 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Type)))
                                                                      let q77 := fun (ρ : (_ : PUnit.{1}) × Type) => Finset ρ.2
                                                                      let q106 := Space.hom q10 (Space.witness q10)
                                                                      let q109 := Space.hom q10 q106
                                                                      let q112 := Space.hom q10 q109
                                                                      let q115 := Space.hom q10 q112
                                                                      let q118 := Space.hom q10 q115
                                                                      let q121 := Space.hom q10 q118
                                                                      let q124 := Space.hom q10 q121
                                                                      exact fun (q1 : Probe) => have q126 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HX.Obj C) (q5 : Plot q4) => have q123 := (fun
                                                                        (q6 : Probe) (q7 : NSA.Obj.El (Arr q6.obj q2.obj)) (q8 : (j : NSA.Obj.El q6.obj) → Run (q4 (ieval q7 j))) (q9 : Plot q8) => have q120 := (fun (q12 : Probe)
                                                                        (q13 : NSA.Obj.El (Arr q12.obj q6.obj)) (q14 : NSA.Obj.El q12.obj → NSA.Obj.El Time) (q15 : Plot q14) => have q117 := (fun (q16 : Probe) (q17 : NSA.Obj.El
                                                                        (Arr q16.obj q12.obj)) (q18 : NSA.Obj.El q16.obj → NSA.Obj.El Stream) (q19 : Plot q18) => have q114 := (fun (q20 : Probe) (q21 : NSA.Obj.El (Arr q20.obj q16.obj))
                                                                        (q22 : NSA.Obj.El q20.obj → NSA.Obj.El Mask) (q23 : Plot q22) => have q111 := (fun (q24 : Probe) (q25 : NSA.Obj.El (Arr q24.obj q20.obj))
                                                                        (q26 : NSA.Obj.El q24.obj → NSA.Obj.El Mask) (q27 : Plot q26) => have q108 := (fun (q28 : Probe) (q29 : NSA.Obj.El (Arr q28.obj q24.obj))
                                                                        (q30 : NSA.Obj.El q28.obj → NSA.Obj.El Mask) (q31 : Plot q30) => have q105 := (fun (q32 : Probe) (q33 : NSA.Obj.El (Arr q32.obj q28.obj))
                                                                        (q34 : NSA.Obj.El q32.obj → NSA.Obj.El Mask) (q35 : Plot q34) => have q103 := (fun (q36 : Probe) (q37 : NSA.Obj.El (Arr q36.obj q32.obj))
                                                                        (q38 : NSA.Obj.El q36.obj → NSA.Obj.El Mask) (q39 : Plot q38) => have q40 := (Plot.app (@legal_ieval_const q36.obj q32.obj q37 q36) (plot_id q36) :);
                                                                        have q41 := (Plot.app (@legal_ieval_const q32.obj q28.obj q33 q36) q40 :); have q42 := (Plot.app (@legal_ieval_const q28.obj q24.obj q29 q36) q41 :);
                                                                        have q43 := (Plot.app (@legal_ieval_const q24.obj q20.obj q25 q36) q42 :); have q44 := (Plot.app (@legal_ieval_const q20.obj q16.obj q21 q36) q43 :);
                                                                        have q45 := (Plot.app (@legal_ieval_const q16.obj q12.obj q17 q36) q44 :); have q46 := (Plot.app (@legal_ieval_const q12.obj q6.obj q13 q36) q45 :);
                                                                        have q47 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q36) q46 :); have q48 := (Plot.app (@legal_gap G κ C q36) (Plot.app (Plot.asLegal q5 q36) q47) :);
                                                                        have q49 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) World q36 :); have q55 := (fun (q50 : NSA.Obj.El q36.obj) =>
                                                                        @testable_prod _ _ q54 q54 :); have q56 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q48 q49) q55 (plot_proof q55) :); have q59 := (plot_proof (fun
                                                                        (q57 : NSA.Obj.El q36.obj) => q58) :); have q60 := (@Plot.app _ _ _ _ _ _ _ _ q56 (fun (q57 : NSA.Obj.El q36.obj) => q58) q59 :); have q63 := (fun
                                                                        (q61 : NSA.Obj.El q36.obj) => @hval._proof_1 rounds (q14 (ieval q17 (ieval q21 (ieval q25 (ieval q29 (ieval q33 (ieval q37 q61))))))) :);
                                                                        have q65 := (@legal_auto _ _ _ q64 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty rounds) q36 :); have q66 := (Transfer.Prog.plot_push _
                                                                        (fun ρ => Fin ρ.2) q65 (Plot.app (Plot.asLegal q15 q36) q45) :); have q67 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.asLegal q9 q36) q46) (fun i => hval (q14
                                                                        (ieval q17 (ieval q21 (ieval q25 (ieval q29 (ieval q33 (ieval q37 i)))))))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q63 q66) :); have q68 := (Plot.app q67 (Plot.app
                                                                        (Plot.asLegal q19 q36) q44) :); have q71 := (fun (q69 : NSA.Obj.El q36.obj) => @HFinset.instUnionEl._proof_1 Col (q26 (ieval q29 (ieval q33 (ieval q37 q69))) ∪ q22
                                                                        (ieval q25 (ieval q29 (ieval q33 (ieval q37 q69))))) (q34 (ieval q37 q69)) :); have q73 := (@legal_auto _ _ _ q72 (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                        (GermKit.U.standard Type) Transfer.Prog.empty Col) q36 :); have q76 := (fun (q74 : NSA.Obj.El q36.obj) => @HFinset.instUnionEl._proof_1 Col (q26 (ieval q29 (ieval q33
                                                                        (ieval q37 q74)))) (q22 (ieval q25 (ieval q29 (ieval q33 (ieval q37 q74))))) :); have q78 := (Transfer.Prog.plot_push _ q77 q73 (Plot.app
                                                                        (Plot.asLegal q27 q36) q42) :); have q79 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.1.2) q78 (Plot.app (Plot.asLegal q23 q36) q43) :);
                                                                        have q80 := (Transfer.Prog.plot_push _ q77 q73 (@Transfer.Prog.plot_read _ _ _ _ _ _ q76 q79) :); have q81 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.1.2) q80
                                                                        (Plot.app (Plot.asLegal q35 q36) q40) :); have q82 := (Plot.app q68 (@Transfer.Prog.plot_read _ _ _ _ _ _ q71 q81) :); have q85 := (fun (q83 : NSA.Obj.El q36.obj) =>
                                                                        @HFinset.instUnionEl._proof_1 Col (q30 (ieval q33 (ieval q37 q83)) ∪ q22 (ieval q25 (ieval q29 (ieval q33 (ieval q37 q83))))) (q34 (ieval q37 q83)) :); have q88 := (fun
                                                                        (q86 : NSA.Obj.El q36.obj) => @HFinset.instUnionEl._proof_1 Col (q30 (ieval q33 (ieval q37 q86))) (q22 (ieval q25 (ieval q29 (ieval q33 (ieval q37 q86))))) :);
                                                                        have q89 := (Transfer.Prog.plot_push _ q77 q73 (Plot.app (Plot.asLegal q31 q36) q41) :); have q90 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.1.2) q89 (Plot.app
                                                                        (Plot.asLegal q23 q36) q43) :); have q91 := (Transfer.Prog.plot_push _ q77 q73 (@Transfer.Prog.plot_read _ _ _ _ _ _ q88 q90) :); have q92 := (Transfer.Prog.plot_push _
                                                                        (fun ρ => Finset ρ.1.2) q91 (Plot.app (Plot.asLegal q35 q36) q40) :); have q93 := (Plot.app q68 (@Transfer.Prog.plot_read _ _ _ _ _ _ q85 q92) :); have q96 := (fun
                                                                        (q94 : NSA.Obj.El q36.obj) => @HFinset.instUnionEl._proof_1 Col (q30 (ieval q33 (ieval q37 q94)) ∪ q22 (ieval q25 (ieval q29 (ieval q33 (ieval q37 q94)))))
                                                                        (q38 q94) :); have q97 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q96 (@Transfer.Prog.plot_push q36 _ _ _ _ q38 q91 q39) :); have q98 := (Plot.app (Plot.app
                                                                        (Plot.app q60 q82) q93) (Plot.app q68 q97) :); have q101 := (fun (q99 : NSA.Obj.El q36.obj) => @HFinset.instUnionEl._proof_1 Col (q26 (ieval q29 (ieval q33
                                                                        (ieval q37 q99))) ∪ q22 (ieval q25 (ieval q29 (ieval q33 (ieval q37 q99))))) (q38 q99) :); have q102 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q101
                                                                        (@Transfer.Prog.plot_push q36 _ _ _ _ q38 q80 q39) :); (Plot.app q98 (Plot.app q68 q102) :) :); (@plot_fun q32 (fun i => NSA.Obj.El Mask) (fun i x => Scale.R G) q10
                                                                        (Space.witness q10) (fun i => instLawElInternalSpaceDyn Mask) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i R => gap (q8 (ieval q13 (ieval q17 (ieval q21
                                                                        (ieval q25 (ieval q29 (ieval q33 i)))))) (hval (q14 (ieval q17 (ieval q21 (ieval q25 (ieval q29 (ieval q33 i))))))) (q18 (ieval q21 (ieval q25 (ieval q29
                                                                        (ieval q33 i))))) (q26 (ieval q29 (ieval q33 i)) ∪ q22 (ieval q25 (ieval q29 (ieval q33 i))) ∪ q34 i)) (q8 (ieval q13 (ieval q17 (ieval q21 (ieval q25 (ieval q29
                                                                        (ieval q33 i)))))) (hval (q14 (ieval q17 (ieval q21 (ieval q25 (ieval q29 (ieval q33 i))))))) (q18 (ieval q21 (ieval q25 (ieval q29 (ieval q33 i))))) (q30
                                                                        (ieval q33 i) ∪ q22 (ieval q25 (ieval q29 (ieval q33 i))) ∪ q34 i)) (q8 (ieval q13 (ieval q17 (ieval q21 (ieval q25 (ieval q29 (ieval q33 i)))))) (hval (q14 (ieval q17
                                                                        (ieval q21 (ieval q25 (ieval q29 (ieval q33 i))))))) (q18 (ieval q21 (ieval q25 (ieval q29 (ieval q33 i))))) (q30 (ieval q33 i) ∪ q22 (ieval q25 (ieval q29
                                                                        (ieval q33 i))) ∪ R)) (q8 (ieval q13 (ieval q17 (ieval q21 (ieval q25 (ieval q29 (ieval q33 i)))))) (hval (q14 (ieval q17 (ieval q21 (ieval q25 (ieval q29
                                                                        (ieval q33 i))))))) (q18 (ieval q21 (ieval q25 (ieval q29 (ieval q33 i))))) (q26 (ieval q29 (ieval q33 i)) ∪ q22 (ieval q25 (ieval q29
                                                                        (ieval q33 i))) ∪ R))) q103 :) :); (@plot_fun q28 (fun i => NSA.Obj.El Mask) (fun i x => NSA.Obj.El Mask → Scale.R G) q10 q106 (fun i => instLawElInternalSpaceDyn Mask)
                                                                        (fun i x => instLawForallHom) (fun i L R => gap (q8 (ieval q13 (ieval q17 (ieval q21 (ieval q25 (ieval q29 i))))) (hval (q14 (ieval q17 (ieval q21 (ieval q25
                                                                        (ieval q29 i)))))) (q18 (ieval q21 (ieval q25 (ieval q29 i)))) (q26 (ieval q29 i) ∪ q22 (ieval q25 (ieval q29 i)) ∪ L)) (q8 (ieval q13 (ieval q17 (ieval q21 (ieval q25
                                                                        (ieval q29 i))))) (hval (q14 (ieval q17 (ieval q21 (ieval q25 (ieval q29 i)))))) (q18 (ieval q21 (ieval q25 (ieval q29 i)))) (q30 i ∪ q22 (ieval q25
                                                                        (ieval q29 i)) ∪ L)) (q8 (ieval q13 (ieval q17 (ieval q21 (ieval q25 (ieval q29 i))))) (hval (q14 (ieval q17 (ieval q21 (ieval q25 (ieval q29 i)))))) (q18 (ieval q21
                                                                        (ieval q25 (ieval q29 i)))) (q30 i ∪ q22 (ieval q25 (ieval q29 i)) ∪ R)) (q8 (ieval q13 (ieval q17 (ieval q21 (ieval q25 (ieval q29 i))))) (hval (q14 (ieval q17
                                                                        (ieval q21 (ieval q25 (ieval q29 i)))))) (q18 (ieval q21 (ieval q25 (ieval q29 i)))) (q26 (ieval q29 i) ∪ q22 (ieval q25 (ieval q29 i)) ∪ R))) q105 :) :);
                                                                        (@plot_fun q24 (fun i => NSA.Obj.El Mask) (fun i x => NSA.Obj.El Mask → NSA.Obj.El Mask → Scale.R G) q10 q109 (fun i => instLawElInternalSpaceDyn Mask) (fun i x =>
                                                                        instLawForallHom) (fun i T L R => gap (q8 (ieval q13 (ieval q17 (ieval q21 (ieval q25 i)))) (hval (q14 (ieval q17 (ieval q21 (ieval q25 i))))) (q18 (ieval q21
                                                                        (ieval q25 i))) (q26 i ∪ q22 (ieval q25 i) ∪ L)) (q8 (ieval q13 (ieval q17 (ieval q21 (ieval q25 i)))) (hval (q14 (ieval q17 (ieval q21 (ieval q25 i))))) (q18
                                                                        (ieval q21 (ieval q25 i))) (T ∪ q22 (ieval q25 i) ∪ L)) (q8 (ieval q13 (ieval q17 (ieval q21 (ieval q25 i)))) (hval (q14 (ieval q17 (ieval q21 (ieval q25 i))))) (q18
                                                                        (ieval q21 (ieval q25 i))) (T ∪ q22 (ieval q25 i) ∪ R)) (q8 (ieval q13 (ieval q17 (ieval q21 (ieval q25 i)))) (hval (q14 (ieval q17 (ieval q21 (ieval q25 i))))) (q18
                                                                        (ieval q21 (ieval q25 i))) (q26 i ∪ q22 (ieval q25 i) ∪ R))) q108 :) :); (@plot_fun q20 (fun i => NSA.Obj.El Mask) (fun i x =>
                                                                        NSA.Obj.El Mask → NSA.Obj.El Mask → NSA.Obj.El Mask → Scale.R G) q10 q112 (fun i => instLawElInternalSpaceDyn Mask) (fun i x => instLawForallHom) (fun i S T L R => gap
                                                                        (q8 (ieval q13 (ieval q17 (ieval q21 i))) (hval (q14 (ieval q17 (ieval q21 i)))) (q18 (ieval q21 i)) (S ∪ q22 i ∪ L)) (q8 (ieval q13 (ieval q17 (ieval q21 i))) (hval
                                                                        (q14 (ieval q17 (ieval q21 i)))) (q18 (ieval q21 i)) (T ∪ q22 i ∪ L)) (q8 (ieval q13 (ieval q17 (ieval q21 i))) (hval (q14 (ieval q17 (ieval q21 i)))) (q18
                                                                        (ieval q21 i)) (T ∪ q22 i ∪ R)) (q8 (ieval q13 (ieval q17 (ieval q21 i))) (hval (q14 (ieval q17 (ieval q21 i)))) (q18 (ieval q21 i)) (S ∪ q22 i ∪ R))) q111 :) :);
                                                                        (@plot_fun q16 (fun i => NSA.Obj.El Mask) (fun i x => NSA.Obj.El Mask → NSA.Obj.El Mask → NSA.Obj.El Mask → NSA.Obj.El Mask → Scale.R G) q10 q115 (fun i =>
                                                                        instLawElInternalSpaceDyn Mask) (fun i x => instLawForallHom) (fun i C_1 S T L R => gap (q8 (ieval q13 (ieval q17 i)) (hval (q14 (ieval q17 i))) (q18 i) (S ∪ C_1 ∪ L))
                                                                        (q8 (ieval q13 (ieval q17 i)) (hval (q14 (ieval q17 i))) (q18 i) (T ∪ C_1 ∪ L)) (q8 (ieval q13 (ieval q17 i)) (hval (q14 (ieval q17 i))) (q18 i) (T ∪ C_1 ∪ R)) (q8
                                                                        (ieval q13 (ieval q17 i)) (hval (q14 (ieval q17 i))) (q18 i) (S ∪ C_1 ∪ R))) q114 :) :); (@plot_fun q12 (fun i => NSA.Obj.El Stream) (fun i x =>
                                                                        NSA.Obj.El Mask → NSA.Obj.El Mask → NSA.Obj.El Mask → NSA.Obj.El Mask → NSA.Obj.El Mask → Scale.R G) q10 q118 (fun i => instLawElInternalSpaceDyn Stream) (fun i x =>
                                                                        instLawForallHom) (fun i w C_1 S T L R => gap (q8 (ieval q13 i) (hval (q14 i)) w (S ∪ C_1 ∪ L)) (q8 (ieval q13 i) (hval (q14 i)) w (T ∪ C_1 ∪ L)) (q8 (ieval q13 i)
                                                                        (hval (q14 i)) w (T ∪ C_1 ∪ R)) (q8 (ieval q13 i) (hval (q14 i)) w (S ∪ C_1 ∪ R))) q117 :) :); (@plot_fun q6 (fun i => NSA.Obj.El Time) (fun i x =>
                                                                        NSA.Obj.El Stream → NSA.Obj.El Mask → NSA.Obj.El Mask → NSA.Obj.El Mask → NSA.Obj.El Mask → NSA.Obj.El Mask → Scale.R G) q10 q121 (fun i =>
                                                                        instLawElInternalSpaceDyn Time) (fun i x => instLawForallHom) (fun i i_1 w C_1 S T L R => gap (q8 i (hval i_1) w (S ∪ C_1 ∪ L)) (q8 i (hval i_1) w (T ∪ C_1 ∪ L)) (q8 i
                                                                        (hval i_1) w (T ∪ C_1 ∪ R)) (q8 i (hval i_1) w (S ∪ C_1 ∪ R))) q120 :) :); (@plot_fun q2 (fun i => Run (q4 i)) (fun i x =>
                                                                        NSA.Obj.El Time → NSA.Obj.El Stream → NSA.Obj.El Mask → NSA.Obj.El Mask → NSA.Obj.El Mask → NSA.Obj.El Mask → NSA.Obj.El Mask → Scale.R G) q11 q124 (fun i =>
                                                                        instLawForallHom) (fun i x => instLawForallHom) (fun i Y i_1 w C_1 S T L R => gap (Y (hval i_1) w (S ∪ C_1 ∪ L)) (Y (hval i_1) w (T ∪ C_1 ∪ L)) (Y (hval i_1) w
                                                                        (T ∪ C_1 ∪ R)) (Y (hval i_1) w (S ∪ C_1 ∪ R))) q123 :) :);
                                                                        (@plot_fun q1 (fun i => HX.Obj C) (fun i x =>
                                                                           Run x → NSA.Obj.El Time → NSA.Obj.El Stream → NSA.Obj.El Mask → NSA.Obj.El Mask → NSA.Obj.El Mask → NSA.Obj.El Mask → NSA.Obj.El Mask → Scale.R G)
                                                                           (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G κ C) (@zoneSpace G κ C))) (Space.hom q11 q124) (fun i =>
                                                                           instLawProdInternalSpaceDynZoneSpace) (fun i x => instLawForallHom) (fun i {V} Y i_1 w C_1 S T L R => gap (Y (hval i_1) w (S ∪ C_1 ∪ L)) (Y (hval i_1) w
                                                                           (T ∪ C_1 ∪ L)) (Y (hval i_1) w (T ∪ C_1 ∪ R)) (Y (hval i_1) w (S ∪ C_1 ∪ R))) q126 :))

/-- Pair cost measured with future suffix. Drift pays 1/4 of expected
rectangle gap (up to errors). -/
def weight (Y : Run V) (t : ℕˢ) (S T : Mask) :=
  ravg fun w => ravg fun b =>
    d2 (Y t w (S ∪ road t w b)) (Y t w (T ∪ road t w b))

set_option maxRecDepth 100000 in
theorem legal_weight : Legal (@weight G κ C) := by unfold weight; (set_option backward.isDefEq.respectTransparency false in
                                                                            let q10 := internalSpace Dyn
                                                                            let q11 := Space.hom q10 (Space.hom q10 (Space.hom q10 (Space.hom q10 (Flag.space C))))
                                                                            have q26 := @instAirProdObj _ _ (@instAirOfSmallRoot _ instSmallRootSize) (@instAirOfSmallRoot _ instSmallRootSize)
                                                                            have q27 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ instSmallRootTime q26)
                                                                            have q31 := @instHFiniteProdObj _ _ (instHFiniteHFin (short + 1)) (instHFiniteHFin (short + 1))
                                                                            have q35 := @instNonemptyElProdObj _ _ instNonemptyElSize instNonemptyElSize
                                                                            have q44 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                                                                            have q45 := @instAirArrOfSmallRoot _ _ instSmallRootTime (@instAirOfSmallRoot _ q44)
                                                                            have q49 := @instHFiniteArr _ _ (instHFiniteHFin rounds) (@instHFiniteFixedOfFinite _ Bool.instFinite)
                                                                            have q68 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                                                                            have q69 := @instAirArrOfSmallRoot _ _ instSmallRootCol (@instAirOfSmallRoot _ q44)
                                                                            have q70 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q68 q69)
                                                                            have q74 := @instNonemptyElProdObj _ _ (@tape_nonempty Col Row) (@tape_nonempty Col Row)
                                                                            have q82 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Type)))
                                                                            let q96 := Space.witness q10
                                                                            let q103 := Space.hom q10 q96
                                                                            let q106 := Space.hom q10 q103
                                                                            let q109 := Space.hom q10 q106
                                                                            exact fun (q1 : Probe) => have q111 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HX.Obj C) (q5 : Plot q4) =>
                                                                              have q108 := (fun (q6 : Probe) (q7 : NSA.Obj.El (Arr q6.obj q2.obj)) (q8 : (j : NSA.Obj.El q6.obj) → Run (q4 (ieval q7 j))) (q9 : Plot q8) => have q105 := (fun
                                                                              (q12 : Probe) (q13 : NSA.Obj.El (Arr q12.obj q6.obj)) (q14 : NSA.Obj.El q12.obj → NSA.Obj.El (fixed ℕ)) (q15 : Plot q14) => have q102 := (fun (q16 : Probe)
                                                                              (q17 : NSA.Obj.El (Arr q16.obj q12.obj)) (q18 : NSA.Obj.El q16.obj → NSA.Obj.El Mask) (q19 : Plot q18) => have q100 := (fun (q20 : Probe) (q21 : NSA.Obj.El
                                                                              (Arr q20.obj q16.obj)) (q22 : NSA.Obj.El q20.obj → NSA.Obj.El Mask) (q23 : Plot q22) => have q24 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                                                              (GermKit.U.standard Type)) Stream q20 :); have q28 := (plot_proof (fun (q25 : NSA.Obj.El q20.obj) => q27) :); have q29 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
                                                                              (@legal_ravg G q20) q24) (fun (q25 : NSA.Obj.El q20.obj) => q27) q28 :); have q32 := (fun (q30 : NSA.Obj.El q20.obj) => @instHFiniteArr _ _
                                                                              (instHFiniteHFin rounds) q31 :); have q33 := (@Plot.app _ _ _ _ _ _ _ _ q29 q32 (plot_proof q32) :); have q36 := (fun (q34 : NSA.Obj.El q20.obj) =>
                                                                              @instNonemptyElArr (HFin rounds) _ q35 :); have q37 := (@Plot.app _ _ _ _ _ _ _ _ q33 q36 (plot_proof q36) :); have q98 := (fun (q38 : Probe) (q39 : NSA.Obj.El
                                                                              (Arr q38.obj q20.obj)) (q40 : NSA.Obj.El q38.obj → NSA.Obj.El Stream) (q41 : Plot q40) => have q42 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                                                              (GermKit.U.standard Type)) Flip q38 :); have q46 := (fun (q43 : NSA.Obj.El q38.obj) => @instTestableOfAir _ q45 :); have q47 := (@Plot.app _ _ _ _ _ _ _ _
                                                                              (Plot.app (@legal_ravg G q38) q42) q46 (plot_proof q46) :); have q50 := (plot_proof (fun (q48 : NSA.Obj.El q38.obj) => q49) :);
                                                                              have q51 := (@Plot.app _ _ _ _ _ _ _ _ q47 (fun (q48 : NSA.Obj.El q38.obj) => q49) q50 :); have q53 := (fun (q52 : NSA.Obj.El q38.obj) => @packet_nonempty
                                                                              (HFin rounds) :); have q54 := (@Plot.app _ _ _ _ _ _ _ _ q51 q53 (plot_proof q53) :); have q95 := (fun (q55 : Probe) (q56 : NSA.Obj.El (Arr q55.obj q38.obj))
                                                                              (q57 : NSA.Obj.El q55.obj → NSA.Obj.El Flip) (q58 : Plot q57) => have q59 := (Plot.app (@legal_ieval_const q55.obj q38.obj q56 q55) (plot_id q55) :);
                                                                              have q60 := (Plot.app (@legal_ieval_const q38.obj q20.obj q39 q55) q59 :); have q61 := (Plot.app (@legal_ieval_const q20.obj q16.obj q21 q55) q60 :);
                                                                              have q62 := (Plot.app (@legal_ieval_const q16.obj q12.obj q17 q55) q61 :); have q63 := (Plot.app (@legal_ieval_const q12.obj q6.obj q13 q55) q62 :);
                                                                              have q64 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q55) q63 :); have q65 := (Plot.app (@legal_d2 G κ C q55) (Plot.app (Plot.asLegal q5 q55) q64) :);
                                                                              have q66 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) World q55 :); have q71 := (fun (q67 : NSA.Obj.El q55.obj) =>
                                                                              @testable_prod _ _ q70 q70 :); have q72 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q65 q66) q71 (plot_proof q71) :); have q75 := (plot_proof (fun
                                                                              (q73 : NSA.Obj.El q55.obj) => q74) :); have q76 := (@Plot.app _ _ _ _ _ _ _ _ q72 (fun (q73 : NSA.Obj.El q55.obj) => q74) q75 :); have q77 := (Plot.app (Plot.app
                                                                              (Plot.asLegal q9 q55) q63) (Plot.app (Plot.asLegal q15 q55) q62) :); have q78 := (Plot.app q77 (Plot.app (Plot.asLegal q41 q55) q59) :); have q81 := (fun
                                                                              (q79 : NSA.Obj.El q55.obj) => @HFinset.instUnionEl._proof_1 Col (q18 (ieval q21 (ieval q39 (ieval q56 q79)))) (road (q14 (ieval q17 (ieval q21 (ieval q39
                                                                              (ieval q56 q79))))) (q40 (ieval q56 q79)) (q57 q79)) :); have q83 := (@legal_auto _ _ _ q82 (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                              (GermKit.U.standard Type) Transfer.Prog.empty Col) q55 :); have q84 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.2) q83 (Plot.app
                                                                              (Plot.asLegal q19 q55) q61) :); have q85 := (Plot.app (legal_road q55) (Plot.app (Plot.asLegal q15 q55) q62) :); have q86 := (Plot.app q85 (Plot.app
                                                                              (Plot.asLegal q41 q55) q59) :); have q87 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.1.2) q84 (Plot.app q86 q58) :); have q88 := (Plot.app q78
                                                                              (@Transfer.Prog.plot_read _ _ _ _ _ _ q81 q87) :); have q91 := (fun (q89 : NSA.Obj.El q55.obj) => @HFinset.instUnionEl._proof_1 Col (q22 (ieval q39
                                                                              (ieval q56 q89))) (road (q14 (ieval q17 (ieval q21 (ieval q39 (ieval q56 q89))))) (q40 (ieval q56 q89)) (q57 q89)) :); have q92 := (Transfer.Prog.plot_push _
                                                                              (fun ρ => Finset ρ.2) q83 (Plot.app (Plot.asLegal q23 q55) q60) :); have q93 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.1.2) q92 (Plot.app q86 q58) :);
                                                                              have q94 := (Plot.app q78 (@Transfer.Prog.plot_read _ _ _ _ _ _ q91 q93) :); (Plot.app (Plot.app q76 q88) q94 :) :); have q97 := (@plot_fun q38 (fun i =>
                                                                              NSA.Obj.El Flip) (fun i x => Scale.R G) q10 q96 (fun i => instLawElInternalSpaceDyn Flip) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i b => d2 (q8
                                                                              (ieval q13 (ieval q17 (ieval q21 (ieval q39 i)))) (q14 (ieval q17 (ieval q21 (ieval q39 i)))) (q40 i) (q18 (ieval q21 (ieval q39 i)) ∪ road (q14 (ieval q17
                                                                              (ieval q21 (ieval q39 i)))) (q40 i) b)) (q8 (ieval q13 (ieval q17 (ieval q21 (ieval q39 i)))) (q14 (ieval q17 (ieval q21 (ieval q39 i)))) (q40 i) (q22
                                                                              (ieval q39 i) ∪ road (q14 (ieval q17 (ieval q21 (ieval q39 i)))) (q40 i) b))) q95 :); (Plot.app q54 q97 :) :); have q99 := (@plot_fun q20 (fun i =>
                                                                              NSA.Obj.El Stream) (fun i x => Scale.R G) q10 q96 (fun i => instLawElInternalSpaceDyn Stream) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i w =>
                                                                              ravg fun b => d2 (q8 (ieval q13 (ieval q17 (ieval q21 i))) (q14 (ieval q17 (ieval q21 i))) w (q18 (ieval q21 i) ∪ road (q14 (ieval q17 (ieval q21 i))) w b)) (q8
                                                                              (ieval q13 (ieval q17 (ieval q21 i))) (q14 (ieval q17 (ieval q21 i))) w (q22 i ∪ road (q14 (ieval q17 (ieval q21 i))) w b))) q98 :); (Plot.app q37 q99 :) :);
                                                                              (@plot_fun q16 (fun i => NSA.Obj.El Mask) (fun i x => Scale.R G) q10 q96 (fun i => instLawElInternalSpaceDyn Mask) (fun i x =>
                                                                              Scale.instLawRWitnessInternalSpaceDyn G) (fun i T => ravg fun w => ravg fun b => d2 (q8 (ieval q13 (ieval q17 i)) (q14 (ieval q17 i)) w (q18 i ∪ road (q14
                                                                              (ieval q17 i)) w b)) (q8 (ieval q13 (ieval q17 i)) (q14 (ieval q17 i)) w (T ∪ road (q14 (ieval q17 i)) w b))) q100 :) :); (@plot_fun q12 (fun i =>
                                                                              NSA.Obj.El Mask) (fun i x => NSA.Obj.El Mask → Scale.R G) q10 q103 (fun i => instLawElInternalSpaceDyn Mask) (fun i x => instLawForallHom) (fun i S T => ravg
                                                                              fun w => ravg fun b => d2 (q8 (ieval q13 i) (q14 i) w (S ∪ road (q14 i) w b)) (q8 (ieval q13 i) (q14 i) w (T ∪ road (q14 i) w b))) q102 :) :); (@plot_fun q6
                                                                              (fun i => NSA.Obj.El (fixed ℕ)) (fun i x => NSA.Obj.El Mask → NSA.Obj.El Mask → Scale.R G) q10 q106 (fun i => instLawElInternalSpaceDyn (fixed ℕ)) (fun i x =>
                                                                              instLawForallHom) (fun i t S T => ravg fun w => ravg fun b => d2 (q8 i t w (S ∪ road t w b)) (q8 i t w (T ∪ road t w b))) q105 :) :); (@plot_fun q2 (fun i => Run
                                                                              (q4 i)) (fun i x => NSA.Obj.El (fixed ℕ) → NSA.Obj.El Mask → NSA.Obj.El Mask → Scale.R G) q11 q109 (fun i => instLawForallHom) (fun i x => instLawForallHom)
                                                                              (fun i Y t S T => ravg fun w => ravg fun b => d2 (Y t w (S ∪ road t w b)) (Y t w (T ∪ road t w b))) q108 :) :);
                                                                              (@plot_fun q1 (fun i => HX.Obj C) (fun i x => Run x → NSA.Obj.El (fixed ℕ) → NSA.Obj.El Mask → NSA.Obj.El Mask → Scale.R G)
                                                                                 (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G κ C) (@zoneSpace G κ C))) (Space.hom q11 q109) (fun i =>
                                                                                 instLawProdInternalSpaceDynZoneSpace) (fun i x => instLawForallHom) (fun i {V} Y t S T => ravg fun w => ravg fun b => d2 (Y t w (S ∪ road t w b)) (Y t w
                                                                                 (T ∪ road t w b))) q111 :))

theorem union_assoc {I : NSA.Obj.{0}} (a b c : HFinset I) : a ∪ b ∪ c = a ∪ (b ∪ c) :=
  HFinset.ext (by simp [or_assoc])


namespace Good
variable {f : File} {X : Vertex → V.Flag} {r : G.R} {Y : Run V}
variable (h : Good f X r Y)
include h

theorem bill_nn (i w C S T L R) : 0 ≤ bill Y i w C S T L R := by
  have ly : Legal Y := h.legal
  exact gap_nn (by exact fun I => Plot.app (Plot.app (Plot.app (ly I) (legal_auto (hval i) I)) (legal_auto w I)) (legal_auto (S ∪ C ∪ L) I))
    (by exact fun I => Plot.app (Plot.app (Plot.app (ly I) (legal_auto (hval i) I)) (legal_auto w I)) (legal_auto (T ∪ C ∪ L) I)) (by exact fun I => Plot.app (Plot.app (Plot.app (ly I) (legal_auto (hval i) I)) (legal_auto w I)) (legal_auto
    (T ∪ C ∪ R) I)) (by exact fun I => Plot.app (Plot.app (Plot.app (ly I) (legal_auto (hval i) I)) (legal_auto w I)) (legal_auto (S ∪ C ∪ R) I))

private theorem steps (i : Time) (w S T C) :
    let t := hval i
    let L := left t (w i)
    let R := rhs t (w i)
    let d s z := d2 (Y s w (S ∪ z)) (Y s w (T ∪ z))
    d (t+1) C ≤ (d t (C ∪ L) + d t (C ∪ R))/2 - bill Y i w C S T L R / 4 + 4*fee r := by
  have ly : Legal Y := h.legal
  have st := h.step (hval i) (by (suffices q0 : ∀ (capture : ℕ) (i : Fin capture), i.val < capture from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 rounds q2) => have q16 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i)))
                                       (q6 : Rep q4.stage i q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ rounds _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                                       have q8 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin rounds) _ i _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 rounds i) _ q8 :);
                                       have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q5 i).val) (@Transfer.Prog.models_empty q4.stage) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                       (fixed ℕ) _ rounds _ (fun i => q2 (q4.run i)) q10 (Rep.reidx q3 q4) :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q11 :); have q14 := (fun (q13 : ShelfModel.Sample) => q0 (q2
                                       (q4.run q13)) (q5 q13) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q12 q14) :) :); (Transfer.discharge _ _ Time _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                       (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q18 :)
                                     exact Transfer.doneClose _ _ q20); clear i; intro capture i); exact i.isLt) w
  simp_rw [show peek (hval i) w = w i from by (suffices q0 : ∀ (capture capture_1 : ℕ) (i : Fin capture_1) (w : Fin capture_1 → Fin (capture + 1) × Fin (capture + 1)) (capture_2 : Nonempty (Fin (capture + 1) × Fin
                                                 (capture + 1))), (if h : i.val < capture_1 then w ⟨i.val, h⟩ else Classical.choice (peek._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, Fin (capture + 1) × Fin
                                                 (capture + 1)⟩, i.val⟩, capture_1⟩, w⟩, capture_2⟩)) = w i from (by
                                                  set_option backward.isDefEq.respectTransparency false in
                                                  let q9 := GermKit.U.standard Type
                                                  let q10 := HFin rounds
                                                  have q23 := @instNonemptyElProdObj _ _ instNonemptyElSize instNonemptyElSize
                                                  have q68 := fun (q1 : ShelfModel.Stage) => have q66 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 short q2) => have q64 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 rounds q4) =>
                                                    have q62 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fin (q4 (q6.run i))) (q8 : Rep q6.stage i q7) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q10 _
                                                    (fun i => Fin (q4 (q6.run i))) (@Transfer.Prog.models_empty q6.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                    (@Transfer.Prog.models_empty q6.stage) (@Rep.reidx q1 _ _ _ q4 q5 q6))) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat short 1) _
                                                    (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q6.stage) (@Rep.reidx q1 _ _ _ q2 q3 q6))
                                                    (@Transfer.tr_std _ ℕ _)) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (short + 1) _ (fun i => q2 (q6.run i) + 1) (@Transfer.Prog.models_empty q6.stage) q12 :);
                                                    have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Size _ (fun i => Fin (q2 (q6.run i) + 1))
                                                    (@Transfer.Prog.models_empty q6.stage) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Size _ (fun i => Fin (q2 (q6.run i) + 1)) q15 q14 :);
                                                    have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Pair _ (fun i => Fin (q2 (q6.run i) + 1) × Fin
                                                    (q2 (q6.run i) + 1)) q11 q17 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q61 := (fun (q20 : Reidx q6.stage) (q21 : (i : ShelfModel.Sample) → Fin
                                                    (q4 (q6.run (q20.run i))) → Fin (q2 (q6.run (q20.run i)) + 1) × Fin (q2 (q6.run (q20.run i)) + 1)) (q22 : Rep q20.stage w q21) => have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                    (fixed ℕ) _ short _ (fun i => q2 (q6.run (q20.run i))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx q3 q6) q20) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                    (fixed ℕ) _ 1 _ (fun i => 1) q24 (@Transfer.tr_std q20.stage ℕ 1) :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat short 1) _ q25 :);
                                                    have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (short + 1) _ (fun i => q2 (q6.run (q20.run i)) + 1) (@Transfer.Prog.models_empty q20.stage) q26 :);
                                                    have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Size _ (fun i => Fin (q2 (q6.run (q20.run i)) + 1))
                                                    (@Transfer.Prog.models_empty q20.stage) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Size _ (fun i => Fin (q2 (q6.run (q20.run i)) + 1)) q29 q28 :);
                                                    have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q30 :); have q59 := (fun (q32 : Reidx q20.stage) (q33 : ∀ (i : ShelfModel.Sample), Nonempty (Fin (q2 (q6.run (q20.run
                                                    (q32.run i))) + 1) × Fin (q2 (q6.run (q20.run (q32.run i))) + 1))) => have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat short 1) _
                                                    (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx
                                                    (Rep.reidx q3 q6) q20) q32)) (@Transfer.tr_std _ ℕ _)) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (short + 1) _ (fun i => q2 (q6.run (q20.run (q32.run i))) + 1)
                                                    (@Transfer.Prog.models_empty q32.stage) q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
                                                    Type) q9 _ Size _ (fun i => Fin (q2 (q6.run (q20.run (q32.run i))) + 1)) (@Transfer.Prog.models_empty q32.stage) q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
                                                    Type) q9 _ Size _ (fun i => Fin (q2 (q6.run (q20.run (q32.run i))) + 1)) q37 q36 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q38 :);
                                                    have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Pair _ (fun i => Fin (q2 (q6.run (q20.run (q32.run i))) + 1) × Fin (q2 (q6.run (q20.run (q32.run i))) + 1))
                                                    (@Transfer.Prog.models_empty q32.stage) q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ rounds _ (fun i => q4 (q6.run (q20.run (q32.run i))))
                                                    (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q6) q20) q32) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) q10 _ i _ (fun i => q7 (q20.run
                                                    (q32.run i))) q41 (Rep.reidx (Rep.reidx q8 q20) q32) :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 rounds i) _ q42 :); have q44 := (Transfer.Prog.models_push _
                                                    (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q7 (q20.run (q32.run i))).val) q40 q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ rounds _ (fun i => q4 (q6.run
                                                    (q20.run (q32.run i)))) q44 (Rep.reidx (Rep.reidx (Rep.reidx q5 q6) q20) q32) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → ρ.1.1.2) (Draw rounds Pair) _ w _ (fun i =>
                                                    q21 (q32.run i)) q45 (@Rep.reidx _ _ _ w q21 q22 q32) :); have q47 := (@Transfer.Prog.models_assumeProof q32.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.2 → ρ.1.1.2))
                                                    (fun ρ => Nonempty ρ.1.1.1.2) _ (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Fin ρ.2 → ρ.1.1.2) (Draw rounds Pair) (Transfer.Prog.push
                                                    ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                    Type) q9 Transfer.Prog.empty Pair) (hval i)) rounds) w) q23 (fun i => ⟨⟨⟨⟨PUnit.unit, Fin (q2 (q6.run (q20.run (q32.run i))) + 1) × Fin (q2 (q6.run (q20.run (q32.run i))) + 1)⟩, (q7
                                                    (q20.run (q32.run i))).val⟩, q4 (q6.run (q20.run (q32.run i)))⟩, q21 (q32.run i)⟩) q33 q46 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@peek._proof_2 rounds _ q23
                                                    (hval i) w) _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q10 _ (fun i => Fin (q4 (q6.run (q20.run (q32.run i))))) (@Transfer.Prog.models_empty q32.stage)
                                                    (@Transfer.Prog.rep_readType _ _ _ _ _ q41) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Pair _ (fun i => Fin (q2 (q6.run (q20.run (q32.run i))) + 1) × Fin (q2 (q6.run
                                                    (q20.run (q32.run i))) + 1)) q49 q39 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q10 Pair) _ w _ (fun i => q21 (q32.run i)) q50 (Rep.reidx q22 q32) :);
                                                    have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q10 _ i _ (fun i => q7 (q20.run (q32.run i))) q51 (Rep.reidx (Rep.reidx q8 q20) q32) :);
                                                    have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q10 Pair w i) _ q52 :); have q54 := (Transfer.tr_eq _ _ (peek (hval i) w) (ieval w i) _ _ q48 q53 :); have q57 := (fun
                                                    (q55 : ShelfModel.Sample) => q0 _ (q4 (q6.run (q20.run (q32.run q55)))) (q7 (q20.run (q32.run q55))) (q21 (q32.run q55)) (q33 q55) :); (Transfer.doneBase q32.stage _
                                                    (Transfer.finish _ _ q54 q57) :) :); (Transfer.dischargeProof _ _ _ (id q23) _ (Transfer.tr_nonempty Pair _ q31) q59 :) :); (Transfer.discharge _ _ Stream _ _ q19 q61 :) :);
                                                    (Transfer.discharge _ _ Time _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q4 (@Transfer.Prog.models_empty q1) q5)) q62 :) :);
                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q66 :)
                                                  exact Transfer.doneClose _ _ q68); clear i w st; intro capture capture i w capture); simp] at st
  dsimp only
  simp only [← union_assoc]
  exact gap_step (la := by exact fun I => Plot.app (Plot.app (Plot.app (ly I) (legal_auto (hval i + 1) I)) (legal_auto w I)) (legal_auto (S ∪ C) I))
    (lb := by exact fun I => Plot.app (Plot.app (Plot.app (ly I) (legal_auto (hval i + 1) I)) (legal_auto w I)) (legal_auto (T ∪ C) I))
    (lx := by exact fun I => Plot.app (Plot.app (Plot.app (ly I) (legal_auto (hval i) I)) (legal_auto w I)) (legal_auto (S ∪ C ∪ left (hval i) (ieval w i)) I))
    (ly := by exact fun I => Plot.app (Plot.app (Plot.app (ly I) (legal_auto (hval i) I)) (legal_auto w I)) (legal_auto (T ∪ C ∪ left (hval i) (ieval w i)) I))
    (lz := by exact fun I => Plot.app (Plot.app (Plot.app (ly I) (legal_auto (hval i) I)) (legal_auto w I)) (legal_auto (T ∪ C ∪ rhs (hval i) (ieval w i)) I))
    (lw := by exact fun I => Plot.app (Plot.app (Plot.app (ly I) (legal_auto (hval i) I)) (legal_auto w I)) (legal_auto (S ∪ C ∪ rhs (hval i) (ieval w i)) I)) h.charge.dim (h.unit _ _ _) (h.unit _ _ _) (st _) (st _)

def toll (Y : Run V) (i : Time) (S T : Mask) (w) (b) (p) :=
  bill Y i w (road (hval i+1) w b) S T (left (hval i) p) (rhs (hval i) p)

omit h in
theorem legal_toll : Legal (@toll G κ C) := by unfold toll; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun
                                                 fun J_5 r_4 x_5 a => plot_fun fun J_6 r_5 x_6 a => plot_fun fun J_7 r_6 x_7 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_bill J_7)
  (Plot.app (Plot.asLegal ‹Plot x› J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app
  (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app
  (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_7) (Plot.app
  (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))) (Plot.app
  (Plot.asLegal ‹Plot x_5› J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))) (Plot.app (Plot.app (Plot.app (legal_road J_7) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ =>
  ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_7) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2)
  (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty rounds) J_7) (Plot.app (Plot.asLegal ‹Plot x_2› J_7)
  (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (legal_auto 1 J_7))))
  (Plot.app (Plot.asLegal ‹Plot x_5› J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))) (Plot.app (Plot.asLegal ‹Plot x_6› J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))
  (Plot.app (Plot.asLegal ‹Plot x_3› J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))) (Plot.app
  (Plot.asLegal ‹Plot x_4› J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))) (Plot.app (Plot.app (legal_left J_7) (Transfer.Prog.plot_read
  ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2)
                                                          (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty rounds) J_7) (Plot.app
                                                            (Plot.asLegal ‹Plot x_2› J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app
                                                            (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7)
                                                            (plot_id J_7)))))))))) ‹Plot x_7›)) (Plot.app (Plot.app (legal_rhs J_7) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty rounds) J_7) (Plot.app (Plot.asLegal ‹Plot x_2› J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) ‹Plot x_7›)

theorem fresh (i S T) :
    ravg (fun w => ravg (fun b => toll Y i S T w b (w i))) =
      ravg (fun w => ravg (fun b => ravg (toll Y i S T w b))) := by
  have ly : Legal Y := h.legal
  rw [ravg_put (lf := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J) (legal_auto Flip J)) (plot_proof fun i => instTestableOfAir Flip)) (plot_proof fun i => instHFiniteArr))
                           (plot_proof fun i => packet_nonempty)) (plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_toll J_1) (legal_auto V J_1)) (ly J_1)) (legal_auto i J_1))
    (legal_auto S J_1)) (legal_auto T J_1)) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J_1) (legal_auto (HFin rounds) J_1))
    (legal_auto Pair J_1)) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (legal_auto i J_1)))) i _]
  congr 1; funext w
  rw [ravg_swap (hf := by (set_option backward.isDefEq.respectTransparency false in
                           let q6 := internalSpace Dyn
                           let q17 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 → ρ.2
                           have q18 := NSA.instAllLegalEl (fixed (Option ((ρ : Sigma q17) × ρ.1.1.2)))
                           exact fun (q1 : Probe) => have q29 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El Pair) (q5 : Plot q4) => have q27 := (fun (q7 : Probe) (q8 : NSA.Obj.El
                             (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → NSA.Obj.El Flip) (q10 : Plot q9) => have q11 := (Plot.app (@legal_toll G κ C q7) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q7) :); have q12 := (Plot.app
                             (Plot.app q11 (ly q7)) (@legal_auto _ _ _ (NSA.instAllLegalEl Time) i q7) :); have q13 := (Plot.app q12 (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) S q7) :); have q14 := (Plot.app q13 (@legal_auto _ _ _
                             (NSA.instAllLegalEl Mask) T q7) :); have q16 := (fun (q15 : NSA.Obj.El q7.obj) => @put._proof_1 Time Pair w i (q4 (ieval q8 q15)) :); have q19 := (@legal_auto _ _ _ q18 (Transfer.Prog.push (Sigma q17) (fun ρ =>
                             ρ.1.1.2) Time (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) q17 (Arr Time Pair) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                             (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Time) Pair) w) i) q7 :); have q20 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q7) (plot_id q7) :);
                             have q21 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q19 (Plot.app (Plot.asLegal q5 q7) q20) :); have q22 := (@Plot.app _ _ _ _ _ _ _ _ q14 (fun i_1 => put w i (q4 (ieval q8 i_1)))
                             (@Transfer.Prog.plot_read _ _ _ _ _ _ q16 q21) :); have q23 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (HFin rounds) q7 :); have q24 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                             (GermKit.U.standard Type)) Pair q7 :); have q25 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app (legal_ieval q7) q23) q24) (fun i_1 => put w i (q4 (ieval q8 i_1)))
                             (@Transfer.Prog.plot_read _ _ _ _ _ _ q16 q21) :); have q26 := (Plot.app q25 (@legal_auto _ _ _ (NSA.instAllLegalEl Time) i q7) :); (Plot.app (Plot.app q22 q10) q26 :) :); (@plot_fun q2 (fun i =>
                             NSA.Obj.El Flip) (fun i x => Scale.R G) q6 (Space.witness q6) (fun i => instLawElInternalSpaceDyn Flip) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 b => toll Y i S T (put w i (q4 i_1)) b (ieval
                             (put w i (q4 i_1)) i)) q27 :) :); (@plot_fun q1 (fun i => NSA.Obj.El Pair) (fun i x => NSA.Obj.El Flip → Scale.R G) q6 (Space.hom q6 (Space.witness q6)) (fun i => instLawElInternalSpaceDyn Pair) (fun i x =>
                                                                  instLawForallHom) (fun i_1 j b => toll Y i S T (put w i j) b (ieval (put w i j) i)) q29 :))) _]
  have hold p : Y (hval i) (put w i p) = Y (hval i) w := by
    rw [← h.wipe]
    rw [show Current.wipe (hval i) (put w i p) = Current.wipe (hval i) w from ?_,h.wipe]
    (suffices q0 : ∀ (capture capture_1 : Nat) (i : Fin capture) (w : Fin capture → Prod (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) capture_1 (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (Fin
       (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) capture_1 (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne))))) (p : Prod (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) capture_1 (@OfNat.ofNat Nat (nat_lit 1)
       (@One.toOfNat1 Nat Nat.instOne)))) (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) capture_1 (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne))))) (capture_2 : Nonempty (Prod (Fin (@HAdd.hAdd Nat Nat Nat
       (@instHAdd Nat instAddNat) capture_1 (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) capture_1 (@OfNat.ofNat Nat (nat_lit 1)
       (@One.toOfNat1 Nat Nat.instOne)))))), @Eq (Fin capture → Prod (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) capture_1 (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (Fin (@HAdd.hAdd Nat Nat Nat
       (@instHAdd Nat instAddNat) capture_1 (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne))))) (fun (i_1 : Fin capture) => @ite (Prod (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) capture_1 (@OfNat.ofNat Nat
       (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) capture_1 (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne))))) (@LT.lt Nat instLTNat (@Fin.val capture i_1)
       (@Fin.val capture i)) (Nat.decLt (@Fin.val capture i_1) (@Fin.val capture i)) (@Function.update (Fin capture) (fun (a : Fin capture) => Prod (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) capture_1 (@OfNat.ofNat Nat
       (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) capture_1 (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne))))) (fun (a b : Fin capture) => Classical.propDecidable
       (@Eq (Fin capture) a b)) w i p i_1) (@Classical.choice (Prod (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) capture_1 (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (Fin (@HAdd.hAdd Nat Nat Nat
       (@instHAdd Nat instAddNat) capture_1 (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne))))) (wipe._proof_1 (@Subtype.mk (@Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
       (ρ : PUnit.{1}) => Nat) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) => Nat) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
       Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) => Nat) => Fin ρ.1.1.2 → ρ.1.2) (fun
       (ρ : @Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
       (ρ : PUnit.{1}) => Nat) => Type) => Nat) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
       Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) => Nat) => Fin ρ.1.1.2 → ρ.1.2) => Nonempty ρ.1.1.2) (@Sigma.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
       (ρ : PUnit.{1}) => Nat) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
       Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) => Nat) => Fin ρ.1.1.2 → ρ.1.2)
       (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
       (ρ : PUnit.{1}) => Nat) => Type) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit capture)
       (Prod (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) capture_1 (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) capture_1 (@OfNat.ofNat Nat (nat_lit 1)
       (@One.toOfNat1 Nat Nat.instOne)))))) (@Fin.val capture i)) (@Function.update (Fin capture) (fun (a : Fin capture) => Prod (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) capture_1 (@OfNat.ofNat Nat (nat_lit 1)
       (@One.toOfNat1 Nat Nat.instOne)))) (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) capture_1 (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne))))) (fun (a b : Fin capture) => Classical.propDecidable (@Eq
       (Fin capture) a b)) w i p)) capture_2)))) fun (i_1 : Fin capture) => @ite (Prod (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) capture_1 (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (Fin
       (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) capture_1 (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne))))) (@LT.lt Nat instLTNat (@Fin.val capture i_1) (@Fin.val capture i)) (Nat.decLt (@Fin.val capture i_1)
       (@Fin.val capture i)) (w i_1) (@Classical.choice (Prod (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) capture_1 (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (Fin (@HAdd.hAdd Nat Nat Nat
       (@instHAdd Nat instAddNat) capture_1 (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne))))) (wipe._proof_1 (@Subtype.mk (@Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
       (ρ : PUnit.{1}) => Nat) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) => Nat) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
       Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) => Nat) => Fin ρ.1.1.2 → ρ.1.2) (fun
       (ρ : @Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
       (ρ : PUnit.{1}) => Nat) => Type) => Nat) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
       Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) => Nat) => Fin ρ.1.1.2 → ρ.1.2) => Nonempty ρ.1.1.2) (@Sigma.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
       (ρ : PUnit.{1}) => Nat) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
       Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) => Nat) => Fin ρ.1.1.2 → ρ.1.2)
       (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
       (ρ : PUnit.{1}) => Nat) => Type) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit capture)
       (Prod (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) capture_1 (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) capture_1 (@OfNat.ofNat Nat (nat_lit 1)
       (@One.toOfNat1 Nat Nat.instOne)))))) (@Fin.val capture i)) w) capture_2))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q9 := GermKit.U.standard Type
        let q12 := short + 1
        have q34 := @instNonemptyElProdObj _ _ instNonemptyElSize instNonemptyElSize
        let q64 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
          (fixed ℕ) Transfer.Prog.empty rounds) Pair) (hval i)
        have q86 := fun (q1 : ShelfModel.Stage) => have q84 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 rounds q2) => have q82 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 short q4) => have q80 := (fun (q6 : Reidx q1)
          (q7 : (i : ShelfModel.Sample) → Fin (q2 (q6.run i))) (q8 : Rep q6.stage i q7) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Time _ (fun i => Fin (q2 (q6.run i))) (@Transfer.Prog.models_empty q6.stage)
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q6.stage) (@Rep.reidx q1 _ _ _ q2 q3 q6))) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℕ instAddNat short 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q6.stage) (@Rep.reidx q1 _ _ _ q4 q5 q6))
          (@Transfer.tr_std _ ℕ _)) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i => q4 (q6.run i) + 1) (@Transfer.Prog.models_empty q6.stage) q11 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Fin ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Size _ (fun i => Fin (q4 (q6.run i) + 1)) (@Transfer.Prog.models_empty q6.stage) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q9 _ Size _ (fun i => Fin (q4 (q6.run i) + 1)) q15 q14 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Pair _ (fun i => Fin (q4
          (q6.run i) + 1) × Fin (q4 (q6.run i) + 1)) q10 q17 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q78 := (fun (q20 : Reidx q6.stage) (q21 : (i : ShelfModel.Sample) → Fin (q2 (q6.run
          (q20.run i))) → Fin (q4 (q6.run (q20.run i)) + 1) × Fin (q4 (q6.run (q20.run i)) + 1)) (q22 : Rep q20.stage w q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ short _ (fun i => q4 (q6.run (q20.run i)))
          (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx q5 q6) q20) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q23 (@Transfer.tr_std q20.stage ℕ 1) :);
          have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat short 1) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i => q4 (q6.run (q20.run i)) + 1)
          (@Transfer.Prog.models_empty q20.stage) q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Size _ (fun i => Fin (q4 (q6.run
          (q20.run i)) + 1)) (@Transfer.Prog.models_empty q20.stage) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Size _ (fun i => Fin (q4 (q6.run (q20.run i)) + 1)) q28 q27 :);
          have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q29 :); have q77 := (fun (q31 : Reidx q20.stage) (q32 : (i : ShelfModel.Sample) → Fin (q4 (q6.run (q20.run (q31.run i))) + 1) × Fin (q4 (q6.run (q20.run
          (q31.run i))) + 1)) (q33 : Rep q31.stage p q32) => have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat short 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q31.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q5 q6) q20) q31)) (@Transfer.tr_std _ ℕ _)) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _
          (fun i => q4 (q6.run (q20.run (q31.run i))) + 1) (@Transfer.Prog.models_empty q31.stage) q35 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q9 _ Size _ (fun i => Fin (q4 (q6.run (q20.run (q31.run i))) + 1)) (@Transfer.Prog.models_empty q31.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Size _ (fun i => Fin (q4 (q6.run (q20.run
          (q31.run i))) + 1)) q38 q37 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q39 :); have q75 := (fun (q41 : Reidx q31.stage) (q42 : ∀ (i : ShelfModel.Sample), Nonempty (Fin (q4 (q6.run (q20.run (q31.run
          (q41.run i)))) + 1) × Fin (q4 (q6.run (q20.run (q31.run (q41.run i)))) + 1))) => have q43 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q20) q31) q41 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ rounds _ (fun i => q2 (q6.run (q20.run (q31.run (q41.run i))))) (@Transfer.Prog.models_empty q41.stage) q43 :); have q45 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q6) q20) q31) q41 :);
          have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ short _ (fun i => q4 (q6.run (q20.run (q31.run (q41.run i))))) (@Transfer.Prog.models_empty q41.stage) q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ 1 _ (fun i => 1) q46 (@Transfer.tr_std q41.stage ℕ 1) :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat short 1) _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ q12 _ (fun i => q4 (q6.run (q20.run (q31.run (q41.run i)))) + 1) (@Transfer.Prog.models_empty q41.stage) q48 :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q49 :);
          have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Size _ (fun i => Fin (q4 (q6.run (q20.run (q31.run (q41.run i)))) + 1)) (@Transfer.Prog.models_empty q41.stage) q50 :); have q52 := (Transfer.Prog.models_push _
          (fun ρ => Type) q9 _ Size _ (fun i => Fin (q4 (q6.run (q20.run (q31.run (q41.run i)))) + 1)) q51 q50 :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q52 :); have q54 := (Transfer.Prog.models_push _
          (fun ρ => Type) q9 _ Pair _ (fun i => Fin (q4 (q6.run (q20.run (q31.run (q41.run i)))) + 1) × Fin (q4 (q6.run (q20.run (q31.run (q41.run i)))) + 1)) q44 q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2)
          (HFin rounds) _ i _ (fun i => q7 (q20.run (q31.run (q41.run i)))) q44 (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q7 q8 q20) q31) q41) :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hval._proof_1 rounds i) _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q7 (q20.run (q31.run (q41.run i)))).val) q54 q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q9 _ (HFin rounds) _ (fun i => Fin (q2 (q6.run (q20.run (q31.run (q41.run i)))))) (@Transfer.Prog.models_empty q41.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q44) :); have q59 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q9 _ Pair _ (fun i => Fin (q4 (q6.run (q20.run (q31.run (q41.run i)))) + 1) × Fin (q4 (q6.run (q20.run (q31.run (q41.run i)))) + 1)) q58 q53 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr
          (HFin rounds) Pair) _ w _ (fun i => q21 (q31.run (q41.run i))) q59 (Rep.reidx (@Rep.reidx _ _ _ w q21 q22 q31) q41) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (HFin rounds) _ i _ (fun i => q7 (q20.run (q31.run
          (q41.run i)))) q60 (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q7 q8 q20) q31) q41) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Pair _ p _ (fun i => q32 (q41.run i)) q61
          (@Rep.reidx _ _ _ p q32 q33 q41) :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@put._proof_1 (HFin rounds) Pair w i p) _ q62 :); have q65 := (@Transfer.Prog.models_push q41.stage ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ)
          (fun ρ => Fin ρ.1.1.2 → ρ.1.2) (Draw rounds Pair) q64 (put w i p) (fun i => ⟨⟨⟨PUnit.unit, q2 (q6.run (q20.run (q31.run (q41.run i))))⟩, Fin (q4 (q6.run (q20.run (q31.run (q41.run i)))) + 1) × Fin (q4 (q6.run (q20.run (q31.run
          (q41.run i)))) + 1)⟩, (q7 (q20.run (q31.run (q41.run i)))).val⟩) (fun (x80 : ShelfModel.Sample) => @Function.update (Fin (q2 (q6.run (q20.run (q31.run (q41.run x80)))))) (fun a => Fin (q4 (q6.run (q20.run (q31.run
          (q41.run x80)))) + 1) × Fin (q4 (q6.run (q20.run (q31.run (q41.run x80)))) + 1)) (fun a b => Classical.propDecidable (a = b)) (q21 (q31.run (q41.run x80))) (q7 (q20.run (q31.run (q41.run x80)))) (q32 (q41.run x80))) q57 q63 :);
          have q66 := (@Transfer.Prog.models_assumeProof q41.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun ρ => Nonempty ρ.1.1.2) _ (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ)
          (fun ρ => Fin ρ.1.1.2 → ρ.1.2) (Draw rounds Pair) q64 (put w i p)) q34 (fun (x82 : ShelfModel.Sample) => @Sigma.mk ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => Fin ρ.1.1.2 → ρ.1.2) (⟨⟨⟨PUnit.unit, q2 (q6.run (q20.run
          (q31.run (q41.run x82))))⟩, Fin (q4 (q6.run (q20.run (q31.run (q41.run x82)))) + 1) × Fin (q4 (q6.run (q20.run (q31.run (q41.run x82)))) + 1)⟩, (q7 (q20.run (q31.run (q41.run x82)))).val⟩) (@Function.update (Fin (q2 (q6.run
          (q20.run (q31.run (q41.run x82)))))) (fun a => Fin (q4 (q6.run (q20.run (q31.run (q41.run x82)))) + 1) × Fin (q4 (q6.run (q20.run (q31.run (q41.run x82)))) + 1)) (fun a b => Classical.propDecidable (a = b)) (q21 (q31.run
          (q41.run x82))) (q7 (q20.run (q31.run (q41.run x82)))) (q32 (q41.run x82)))) q42 q65 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@wipe._proof_2 rounds _ q34 (hval i) (put w i p)) _ q66 :);
          have q68 := (@Transfer.Prog.models_assumeProof q41.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun ρ => Nonempty ρ.1.1.2) _ (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ)
          (fun ρ => Fin ρ.1.1.2 → ρ.1.2) (Draw rounds Pair) q64 w) q34 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q6.run (q20.run (q31.run (q41.run i))))⟩, Fin (q4 (q6.run (q20.run (q31.run (q41.run i)))) + 1) × Fin (q4 (q6.run (q20.run (q31.run
          (q41.run i)))) + 1)⟩, (q7 (q20.run (q31.run (q41.run i)))).val⟩, q21 (q31.run (q41.run i))⟩) q42 (@Transfer.Prog.models_push _ _ _ _ q64 w _ _ q57 (Rep.reidx (@Rep.reidx _ _ _ w q21 q22 q31) q41)) :);
          have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@wipe._proof_2 rounds _ q34 (hval i) w) _ q68 :); have q70 := (Transfer.tr_eq _ _ (Current.wipe (hval i) (put w i p)) (Current.wipe (hval i) w) _ _ q67 q69 :); have q73 := (fun
          (q71 : ShelfModel.Sample) => q0 (q2 (q6.run (q20.run (q31.run (q41.run q71))))) _ (q7 (q20.run (q31.run (q41.run q71)))) (q21 (q31.run (q41.run q71))) (q32 (q41.run q71)) (q42 q71) :); (Transfer.doneBase q41.stage _
          (Transfer.finish _ _ q70 q73) :) :); (Transfer.dischargeProof _ _ _ (id q34) _ (Transfer.tr_nonempty Pair _ q40) q75 :) :); (Transfer.discharge _ _ Pair _ _ q30 q77 :) :); (Transfer.discharge _ _ (Arr Time Pair) _ _ q19 q78 :) :);
          (Transfer.discharge _ _ Time _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q80 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q1 Type ℕ) q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q84 :)
        exact Transfer.doneClose _ _ q86); clear i w p; intro capture capture i w p capture); funext j; by_cases e : j = i <;> simp [e]
  unfold toll bill
  simp only [put_here,road_fresh,hold]

set_option maxHeartbeats 4000000 in
theorem drift (i : Time) (S T) :
    weight Y (hval i+1) S T ≤ weight Y (hval i) S T -
      ravg (fun w => ravg (fun b => ravg (toll Y i S T w b)))/4 + 4*fee r := by
  have ly : Legal Y := h.legal
  rw [← h.fresh]
  unfold weight
  (suffices q0 : ∀ (x14 : NSA.Obj.El Stream), @LE.le (Scale.R G) _ (@ravg G Flip weight._proof_3 weight._proof_4 (fun (b : NSA.Obj.El Flip) => @d2 G κ C V World bill._proof_1 bill._proof_2 (Y (hval i + 1) x14 (S ∪ road (hval i + 1) x14 b))
     (Y (hval i + 1) x14 (T ∪ road (hval i + 1) x14 b)))) (@HAdd.hAdd (Scale.R G) (Scale.R G) (Scale.R G) _ (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (@ravg G Flip weight._proof_3 weight._proof_4 (fun (b : NSA.Obj.El Flip) =>
     @d2 G κ C V World bill._proof_1 bill._proof_2 (Y (hval i) x14 (S ∪ road (hval i) x14 b)) (Y (hval i) x14 (T ∪ road (hval i) x14 b)))) ((ravg fun b => toll Y i S T x14 b (ieval x14 i)) / 4)) (4 * fee r)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 : (Space.{1}) := internalSpace Dyn
      have q7 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
      have q8 := @instAirArrOfSmallRoot _ _ instSmallRootTime (@instAirOfSmallRoot _ q7)
      have q12 := @instHFiniteArr _ _ (instHFiniteHFin rounds) (@instHFiniteFixedOfFinite _ Bool.instFinite)
      have q26 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
      have q27 := @instAirArrOfSmallRoot _ _ instSmallRootCol (@instAirOfSmallRoot _ q7)
      have q28 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q26 q27)
      have q32 := @instNonemptyElProdObj _ _ (@tape_nonempty Col Row) (@tape_nonempty Col Row)
      have q41 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2)))
      let q42 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Col) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Col) S
      let q49 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Col) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Col) T
      let q53 := Space.witness q4
      have q54 := @testable_prod _ _ q28 q28
      have q56 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El Stream) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Flip q1 :); have q9 := (fun (q6 : NSA.Obj.El q1.obj) =>
        @instTestableOfAir _ q8 :); have q10 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q1) q5) q9 (plot_proof q9) :); have q13 := (plot_proof (fun (q11 : NSA.Obj.El q1.obj) => q12) :);
        have q14 := (@Plot.app _ _ _ _ _ _ _ _ q10 (fun (q11 : NSA.Obj.El q1.obj) => q12) q13 :); have q16 := (fun (q15 : NSA.Obj.El q1.obj) => @packet_nonempty (HFin rounds) :); have q17 := (@Plot.app _ _ _ _ _ _ _ _ q14 q16
        (plot_proof q16) :); have q52 := (fun (q18 : Probe) (q19 : NSA.Obj.El (Arr q18.obj q1.obj)) (q20 : NSA.Obj.El q18.obj → NSA.Obj.El Flip) (q21 : Plot q20) => have q22 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q18 :);
        have q23 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) World q18 :); have q24 := (Plot.app (Plot.app (@legal_d2 G κ C q18) q22) q23 :); have q29 := (fun (q25 : NSA.Obj.El q18.obj) =>
        @testable_prod _ _ q28 q28 :); have q30 := (@Plot.app _ _ _ _ _ _ _ _ q24 q29 (plot_proof q29) :); have q33 := (plot_proof (fun (q31 : NSA.Obj.El q18.obj) => q32) :); have q34 := (@Plot.app _ _ _ _ _ _ _ _ q30 (fun
        (q31 : NSA.Obj.El q18.obj) => q32) q33 :); have q35 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval i + 1) q18 :); have q36 := (Plot.app (@legal_ieval_const q18.obj q1.obj q19 q18) (plot_id q18) :); have q37 := (Plot.app
        (Plot.app (ly q18) q35) (Plot.app (Plot.asLegal q3 q18) q36) :); have q40 := (fun (q38 : NSA.Obj.El q18.obj) => @HFinset.instUnionEl._proof_1 Col S (road (hval i + 1) (q2 (ieval q19 q38)) (q20 q38)) :); have q43 := (Plot.app
        (Plot.app (legal_road q18) q35) (Plot.app (Plot.asLegal q3 q18) q36) :); have q44 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.1.2) (@legal_auto _ _ _ q41 q42 q18) (Plot.app q43 q21) :); have q45 := (Plot.app q37
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q40 q44) :); have q48 := (fun (q46 : NSA.Obj.El q18.obj) => @HFinset.instUnionEl._proof_1 Col T (road (hval i + 1) (q2 (ieval q19 q46)) (q20 q46)) :); have q50 := (Transfer.Prog.plot_push _
        (fun ρ => Finset ρ.1.2) (@legal_auto _ _ _ q41 q49 q18) (Plot.app q43 q21) :); have q51 := (Plot.app q37 (@Transfer.Prog.plot_read _ _ _ _ _ _ q48 q50) :); (Plot.app (Plot.app q34 q45) q51 :) :); have q55 := (@plot_fun q1 (fun i =>
        NSA.Obj.El Flip) (fun i x => Scale.R G) q4 q53 (fun i => instLawElInternalSpaceDyn Flip) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 b => d2 (Y (hval i + 1) (q2 i_1) (S ∪ road (hval i + 1) (q2 i_1) b)) (Y
        (hval i + 1) (q2 i_1) (T ∪ road (hval i + 1) (q2 i_1) b))) q52 :); (Plot.app q17 q55 :)
      have q57 := @packet_nonempty (HFin rounds)
      have q58 := @legal_fun (NSA.Obj.El Stream) (fun x => Scale.R G) q4 q53 (instLawElInternalSpaceDyn Stream) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => ravg fun b => d2 (Y (hval i + 1) i_1 (S ∪ road
        (hval i + 1) i_1 b)) (Y (hval i + 1) i_1 (T ∪ road (hval i + 1) i_1 b))) q56
      have q59 := @instHFiniteProdObj _ _ (instHFiniteHFin (short + 1)) (instHFiniteHFin (short + 1))
      have q60 := @instHFiniteArr _ _ (instHFiniteHFin rounds) q59
      have q61 := @instNonemptyElProdObj _ _ instNonemptyElSize instNonemptyElSize
      have q62 := @instNonemptyElArr (HFin rounds) _ q61
      let q63 := HDist.measure (HDist.unif Stream)
      have q64 := @instAirProdObj _ _ (@instAirOfSmallRoot _ instSmallRootSize) (@instAirOfSmallRoot _ instSmallRootSize)
      have q65 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ instSmallRootTime q64)
      have q66 := @HMeasure.slim_of_testable _ q63 q65
      have q67 := @instModMassMeasure Stream G (HDist.unif Stream)
      have q68 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Stream) ravg (instSummatorRElReval q63) (fun i_1 => ravg fun b => d2 (Y (hval i + 1) i_1 (S ∪ road (hval i + 1) i_1 b)) (Y (hval i + 1) i_1 (T ∪ road
        (hval i + 1) i_1 b))) q58
      have q111 := fun (q69 : Probe) (q70 : NSA.Obj.El q69.obj → NSA.Obj.El Stream) (q71 : Plot q70) => have q72 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Flip q69 :); have q74 := (fun
        (q73 : NSA.Obj.El q69.obj) => @instTestableOfAir _ q8 :); have q75 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q69) q72) q74 (plot_proof q74) :); have q77 := (plot_proof (fun (q76 : NSA.Obj.El q69.obj) => q12) :);
        have q78 := (@Plot.app _ _ _ _ _ _ _ _ q75 (fun (q76 : NSA.Obj.El q69.obj) => q12) q77 :); have q80 := (plot_proof (fun (q79 : NSA.Obj.El q69.obj) => q57) :); have q81 := (@Plot.app _ _ _ _ _ _ _ _ q78 (fun
        (q79 : NSA.Obj.El q69.obj) => q57) q80 :); have q109 := (fun (q82 : Probe) (q83 : NSA.Obj.El (Arr q82.obj q69.obj)) (q84 : NSA.Obj.El q82.obj → NSA.Obj.El Flip) (q85 : Plot q84) => have q86 := (@legal_auto _ _ _
        (@Obj.instAllLegal G κ C) V q82 :); have q87 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) World q82 :); have q88 := (Plot.app (Plot.app (@legal_d2 G κ C q82) q86) q87 :); have q90 := (plot_proof (fun
        (q89 : NSA.Obj.El q82.obj) => q54) :); have q91 := (@Plot.app _ _ _ _ _ _ _ _ q88 (fun (q89 : NSA.Obj.El q82.obj) => q54) q90 :); have q93 := (plot_proof (fun (q92 : NSA.Obj.El q82.obj) => q32) :);
        have q94 := (@Plot.app _ _ _ _ _ _ _ _ q91 (fun (q92 : NSA.Obj.El q82.obj) => q32) q93 :); have q95 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval i) q82 :); have q96 := (Plot.app
        (@legal_ieval_const q82.obj q69.obj q83 q82) (plot_id q82) :); have q97 := (Plot.app (Plot.app (ly q82) q95) (Plot.app (Plot.asLegal q71 q82) q96) :); have q100 := (fun (q98 : NSA.Obj.El q82.obj) =>
        @HFinset.instUnionEl._proof_1 Col S (road (hval i) (q70 (ieval q83 q98)) (q84 q98)) :); have q101 := (Plot.app (Plot.app (legal_road q82) q95) (Plot.app (Plot.asLegal q71 q82) q96) :); have q102 := (Transfer.Prog.plot_push _
        (fun ρ => Finset ρ.1.2) (@legal_auto _ _ _ q41 q42 q82) (Plot.app q101 q85) :); have q103 := (Plot.app q97 (@Transfer.Prog.plot_read _ _ _ _ _ _ q100 q102) :); have q106 := (fun (q104 : NSA.Obj.El q82.obj) =>
        @HFinset.instUnionEl._proof_1 Col T (road (hval i) (q70 (ieval q83 q104)) (q84 q104)) :); have q107 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.1.2) (@legal_auto _ _ _ q41 q49 q82) (Plot.app q101 q85) :);
        have q108 := (Plot.app q97 (@Transfer.Prog.plot_read _ _ _ _ _ _ q106 q107) :); (Plot.app (Plot.app q94 q103) q108 :) :); have q110 := (@plot_fun q69 (fun i => NSA.Obj.El Flip) (fun i x => Scale.R G) q4 q53 (fun i =>
        instLawElInternalSpaceDyn Flip) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 b => d2 (Y (hval i) (q70 i_1) (S ∪ road (hval i) (q70 i_1) b)) (Y (hval i) (q70 i_1) (T ∪ road (hval i) (q70 i_1) b))) q109 :);
        (Plot.app q81 q110 :)
      have q112 := @legal_fun (NSA.Obj.El Stream) (fun x => Scale.R G) q4 q53 (instLawElInternalSpaceDyn Stream) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => ravg fun b => d2 (Y (hval i) i_1 (S ∪ road (hval i) i_1 b)) (Y
        (hval i) i_1 (T ∪ road (hval i) i_1 b))) q111
      have q113 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Stream) ravg (instSummatorRElReval q63) (fun i_1 => ravg fun b => d2 (Y (hval i) i_1 (S ∪ road (hval i) i_1 b)) (Y (hval i) i_1 (T ∪ road (hval i) i_1 b))) q112
      have q146 := fun (q114 : Probe) (q115 : NSA.Obj.El q114.obj → NSA.Obj.El Stream) (q116 : Plot q115) => have q117 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Flip q114 :); have q119 := (fun
        (q118 : NSA.Obj.El q114.obj) => @instTestableOfAir _ q8 :); have q120 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q114) q117) q119 (plot_proof q119) :); have q122 := (plot_proof (fun (q121 : NSA.Obj.El q114.obj) =>
        q12) :); have q123 := (@Plot.app _ _ _ _ _ _ _ _ q120 (fun (q121 : NSA.Obj.El q114.obj) => q12) q122 :); have q125 := (plot_proof (fun (q124 : NSA.Obj.El q114.obj) => q57) :); have q126 := (@Plot.app _ _ _ _ _ _ _ _ q123 (fun
        (q124 : NSA.Obj.El q114.obj) => q57) q125 :); have q144 := (fun (q127 : Probe) (q128 : NSA.Obj.El (Arr q127.obj q114.obj)) (q129 : NSA.Obj.El q127.obj → NSA.Obj.El Flip) (q130 : Plot q129) => have q131 := (@legal_auto _ _ _
        (@Obj.instAllLegal G κ C) V q127 :); have q132 := (Plot.app (Plot.app (@legal_toll G κ C q127) q131) (ly q127) :); have q133 := (@legal_auto _ _ _ (NSA.instAllLegalEl Time) i q127 :); have q134 := (@legal_auto _ _ _
        (NSA.instAllLegalEl Mask) S q127 :); have q135 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) T q127 :); have q136 := (Plot.app (Plot.app (Plot.app q132 q133) q134) q135 :); have q137 := (Plot.app
        (@legal_ieval_const q127.obj q114.obj q128 q127) (plot_id q127) :); have q138 := (Plot.app q136 (Plot.app (Plot.asLegal q116 q127) q137) :); have q139 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type))
        (HFin rounds) q127 :); have q140 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Pair q127 :); have q141 := (Plot.app (Plot.app (@legal_ieval.{0, 0} q127) q139) q140 :); have q142 := (Plot.app q141 (Plot.app
        (Plot.asLegal q116 q127) q137) :); (Plot.app (Plot.app q138 q130) (Plot.app q142 q133) :) :); have q145 := (@plot_fun q114 (fun i => NSA.Obj.El Flip) (fun i x => Scale.R G) q4 q53 (fun i => instLawElInternalSpaceDyn Flip)
        (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 b => toll Y i S T (q115 i_1) b (ieval (q115 i_1) i)) q144 :); (Plot.app q126 q145 :)
      have q147 := @legal_fun (NSA.Obj.El Stream) (fun x => Scale.R G) q4 q53 (instLawElInternalSpaceDyn Stream) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => ravg fun b => toll Y i S T i_1 b (ieval i_1 i)) q146
      have q148 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Stream) ravg (instSummatorRElReval q63) (fun i_1 => ravg fun b => toll Y i S T i_1 b (ieval i_1 i)) q147
      have q149 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
      have q150 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q66) (4 * fee r) rfl
      have q151 := Sums.add _ (Sums.sub _ q113 (Sums.div _ 4 q148)) q150
      have q152 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q66 q67 _ (@instSupportSupp Stream q63)
      have q153 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q68 q151 True.intro q0)); intro w
  rw [mean_toss (ld := by exact fun I => plot_fun (α := fun i => NSA.Obj.El Mask) (β := fun i x => Scale.R G) fun J r x a => Plot.app (α := fun i => NSA.Obj.El World → Obj.Flag V) (β := fun i x => Scale.R G) (f := fun i_1 => d2 (Y
                            (hval i) w (S ∪ x i_1))) (Plot.app (α := fun i => NSA.Obj.El World → Obj.Flag V) (β := fun i x => (NSA.Obj.El World → Obj.Flag V) → Scale.R G) (f := fun i => d2) (Plot.app (α := fun i => Nonempty
                            (NSA.Obj.El World)) (β := fun i x => (NSA.Obj.El World → Obj.Flag V) → (NSA.Obj.El World → Obj.Flag V) → Scale.R G) (f := fun i => @d2 G κ C V World (testable_prod Vertex Vertex)) (Plot.app (α := fun i =>
                            Testable World) (β := fun i x => [Nonempty (NSA.Obj.El World)] → (NSA.Obj.El World → Obj.Flag V) → (NSA.Obj.El World → Obj.Flag V) → Scale.R G) (Plot.app (α := fun i => Obj) (β := fun i x =>
                            [Testable x] → [Nonempty (NSA.Obj.El x)] → (NSA.Obj.El x → Obj.Flag V) → (NSA.Obj.El x → Obj.Flag V) → Scale.R G) (Plot.app (α := fun i => HX.Obj C) (β := fun i x => {I : Obj.{0}} → [Testable I] → [Nonempty
                            (NSA.Obj.El I)] → (NSA.Obj.El I → Obj.Flag x) → (NSA.Obj.El I → Obj.Flag x) → Scale.R G) (legal_d2 J) (legal_auto V J)) (legal_auto World J)) (x := fun i => testable_prod Vertex Vertex) (plot_proof (p := fun i =>
                            Testable World) fun i => testable_prod Vertex Vertex)) (x := fun i => instNonemptyElProdObj) (plot_proof (p := fun i => Nonempty (NSA.Obj.El World)) fun i => instNonemptyElProdObj)) (x := fun i_1 => Y (hval i) w
                            (S ∪ x i_1)) (Plot.app (α := fun i => NSA.Obj.El Mask) (β := fun i x => NSA.Obj.El World → Obj.Flag V) (Plot.app (α := fun i => NSA.Obj.El Stream) (β := fun i x => NSA.Obj.El Mask → NSA.Obj.El World → Obj.Flag V)
                            (Plot.app (α := fun i => NSA.Obj.El (fixed ℕ)) (β := fun i x => NSA.Obj.El Stream → NSA.Obj.El Mask → NSA.Obj.El World → Obj.Flag V) (ly J) (legal_auto (hval i) J)) (legal_auto w J)) (x := fun i => S ∪ x i)
                            (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) × Finset ρ.1.2) (fun ρ => Finset ρ.1.1.2) (fun ρ => Union.union (self := @Finset.instUnion _ fun a b => Classical.propDecidable
                            (a = b)) ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => Finset ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Col)
                            (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Col) S) J) ‹Plot (α := fun i => NSA.Obj.El Mask) (S := internalSpace Dyn) x›)))) (x := fun i_1 => Y (hval i) w
                            (T ∪ x i_1)) (Plot.app (α := fun i => NSA.Obj.El Mask) (β := fun i x => NSA.Obj.El World → Obj.Flag V) (Plot.app (α := fun i => NSA.Obj.El Stream) (β := fun i x => NSA.Obj.El Mask → NSA.Obj.El World → Obj.Flag V)
    (Plot.app (α := fun i => NSA.Obj.El (fixed ℕ)) (β := fun i x => NSA.Obj.El Stream → NSA.Obj.El Mask → NSA.Obj.El World → Obj.Flag V) (ly J) (legal_auto (hval i) J)) (legal_auto w J)) (x := fun i => T ∪ x i) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) × Finset ρ.1.2)
    (fun ρ => Finset ρ.1.1.2) (fun ρ => Union.union (self := @Finset.instUnion _ fun a b => Classical.propDecidable (a = b)) ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => Finset ρ.1.2) (legal_auto
      (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Col) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Col) T) J) ‹Plot (α := fun i => NSA.Obj.El Mask)
      (S := internalSpace Dyn) x›)))) i w (fun C => d2 (Y (hval i) w (S ∪ C)) (Y (hval i) w (T ∪ C)))]
  (suffices q0 : ∀ (x15 : NSA.Obj.El Flip), @LE.le (Scale.R G) _ (@d2 G κ C V World bill._proof_1 bill._proof_2 (Y (hval i + 1) w (S ∪ road (hval i + 1) w x15)) (Y (hval i + 1) w (T ∪ road (hval i + 1) w x15))) ((d2 (Y (hval i) w (S ∪ (road
     (hval i + 1) w x15 ∪ left (hval i) (ieval w i)))) (Y (hval i) w (T ∪ (road (hval i + 1) w x15 ∪ left (hval i) (ieval w i)))) + d2 (Y (hval i) w (S ∪ (road (hval i + 1) w x15 ∪ rhs (hval i) (ieval w i)))) (Y (hval i) w (T ∪ (road
     (hval i + 1) w x15 ∪ rhs (hval i) (ieval w i))))) / 2 - toll Y i S T w x15 (ieval w i) / 4 + 4 * fee r) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q7 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
      have q8 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
      have q9 := @instAirArrOfSmallRoot _ _ instSmallRootCol (@instAirOfSmallRoot _ q8)
      have q10 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q7 q9)
      have q14 := @instNonemptyElProdObj _ _ (@tape_nonempty Col Row) (@tape_nonempty Col Row)
      let q17 := hval i + 1
      have q23 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2)))
      let q24 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Col
      let q25 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Col) q24 S
      let q32 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Col) q24 T
      have q35 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El Flip) (q3 : Plot q2) => have q4 := (Plot.app (@legal_d2 G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q5 := (@legal_auto _ _ _
        (NSA.instAllLegalEl (GermKit.U.standard Type)) World q1 :); have q11 := (fun (q6 : NSA.Obj.El q1.obj) => @testable_prod _ _ q10 q10 :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q4 q5) q11 (plot_proof q11) :);
        have q15 := (plot_proof (fun (q13 : NSA.Obj.El q1.obj) => q14) :); have q16 := (@Plot.app _ _ _ _ _ _ _ _ q12 (fun (q13 : NSA.Obj.El q1.obj) => q14) q15 :); have q18 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) q17 q1 :);
        have q19 := (@legal_auto _ _ _ (NSA.instAllLegalEl Stream) w q1 :); have q22 := (fun (q20 : NSA.Obj.El q1.obj) => @HFinset.instUnionEl._proof_1 Col S (road q17 w (q2 q20)) :); have q26 := (Plot.app (Plot.app (Plot.app
        (legal_road q1) q18) q19) q3 :); have q27 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.1.2) (@legal_auto _ _ _ q23 q25 q1) q26 :); have q28 := (Plot.app (Plot.app (Plot.app (ly q1) q18) q19)
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q22 q27) :); have q31 := (fun (q29 : NSA.Obj.El q1.obj) => @HFinset.instUnionEl._proof_1 Col T (road q17 w (q2 q29)) :); have q33 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.1.2)
        (@legal_auto _ _ _ q23 q32 q1) q26 :); have q34 := (Plot.app (Plot.app (Plot.app (ly q1) q18) q19) (@Transfer.Prog.plot_read _ _ _ _ _ _ q31 q33) :); (Plot.app (Plot.app q16 q28) q34 :)
      let q36 : (Space.{1}) := Space.witness (internalSpace Dyn)
      have q37 := @testable_prod _ _ q10 q10
      have q38 := @legal_fun (NSA.Obj.El Flip) (fun x => Scale.R G) (internalSpace Dyn) q36 (instLawElInternalSpaceDyn Flip) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => d2 (Y q17 w (S ∪ road q17 w i)) (Y q17 w
        (T ∪ road q17 w i))) q35
      have q39 := @instHFiniteArr _ _ (instHFiniteHFin rounds) (@instHFiniteFixedOfFinite _ Bool.instFinite)
      have q40 := @packet_nonempty (HFin rounds)
      let q41 := HDist.measure (HDist.unif Flip)
      have q42 := @instAirArrOfSmallRoot _ _ instSmallRootTime (@instAirOfSmallRoot _ q8)
      have q43 := @HMeasure.slim_of_testable _ q41 (@instTestableOfAir _ q42)
      have q44 := @instModMassMeasure Flip G (HDist.unif Flip)
      have q45 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Flip) ravg (instSummatorRElReval q41) (fun i => d2 (Y q17 w (S ∪ road q17 w i)) (Y q17 w (T ∪ road q17 w i))) q38
      have q49 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q62 := left (hval i) (ieval w i)
      have q68 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Type)))
      let q83 := rhs (hval i) (ieval w i)
      have q99 := fun (q46 : Probe) (q47 : NSA.Obj.El q46.obj → NSA.Obj.El Flip) (q48 : Plot q47) => have q50 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q46 :); have q51 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (GermKit.U.standard Type)) World q46 :); have q52 := (Plot.app (Plot.app (@legal_d2 G κ C q46) q50) q51 :); have q54 := (plot_proof (fun (q53 : NSA.Obj.El q46.obj) => q37) :); have q55 := (@Plot.app _ _ _ _ _ _ _ _ q52 (fun
        (q53 : NSA.Obj.El q46.obj) => q37) q54 :); have q57 := (plot_proof (fun (q56 : NSA.Obj.El q46.obj) => q14) :); have q58 := (@Plot.app _ _ _ _ _ _ _ _ q55 (fun (q56 : NSA.Obj.El q46.obj) => q14) q57 :); have q59 := (@legal_auto _ _ _
        (NSA.instAllLegalEl (fixed ℕ)) (hval i) q46 :); have q60 := (@legal_auto _ _ _ (NSA.instAllLegalEl Stream) w q46 :); have q64 := (fun (q61 : NSA.Obj.El q46.obj) => @HFinset.instUnionEl._proof_1 Col S (road q17 w (q47 q61) ∪ q62) :);
        have q67 := (fun (q65 : NSA.Obj.El q46.obj) => @HFinset.instUnionEl._proof_1 Col (road q17 w (q47 q65)) q62 :); have q69 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) q17 q46 :); have q70 := (Plot.app (Plot.app (Plot.app
        (legal_road q46) q69) q60) q48 :); have q71 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.2) (@legal_auto _ _ _ q68 q24 q46) q70 :); have q72 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) q62 q46 :);
        have q73 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.1.2) q71 q72 :); have q74 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.1.2) (@legal_auto _ _ _ q23 q25 q46) (@Transfer.Prog.plot_read _ _ _ _ _ _ q67 q73) :);
        have q75 := (Plot.app (Plot.app (Plot.app (ly q46) q59) q60) (@Transfer.Prog.plot_read _ _ _ _ _ _ q64 q74) :); have q78 := (fun (q76 : NSA.Obj.El q46.obj) => @HFinset.instUnionEl._proof_1 Col T (road q17 w (q47 q76) ∪ q62) :);
        have q79 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.1.2) (@legal_auto _ _ _ q23 q32 q46) (@Transfer.Prog.plot_read _ _ _ _ _ _ q67 q73) :); have q80 := (Plot.app (Plot.app (Plot.app (ly q46) q59) q60)
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q78 q79) :); have q81 := (Plot.app (@Scale.legal_add G q46) (Plot.app (Plot.app q58 q75) q80) :); have q85 := (fun (q82 : NSA.Obj.El q46.obj) => @HFinset.instUnionEl._proof_1 Col S (road q17 w
        (q47 q82) ∪ q83) :); have q88 := (fun (q86 : NSA.Obj.El q46.obj) => @HFinset.instUnionEl._proof_1 Col (road q17 w (q47 q86)) q83 :); have q89 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) q83 q46 :);
        have q90 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.1.2) q71 q89 :); have q91 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.1.2) (@legal_auto _ _ _ q23 q25 q46) (@Transfer.Prog.plot_read _ _ _ _ _ _ q88 q90) :);
        have q92 := (Plot.app (Plot.app (Plot.app (ly q46) q59) q60) (@Transfer.Prog.plot_read _ _ _ _ _ _ q85 q91) :); have q95 := (fun (q93 : NSA.Obj.El q46.obj) => @HFinset.instUnionEl._proof_1 Col T (road q17 w (q47 q93) ∪ q83) :);
        have q96 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q95 (@Transfer.Prog.plot_push q46 _ _ _ _ _ (@legal_auto _ _ _ q23 q32 q46) (@Transfer.Prog.plot_read _ _ _ _ _ _ q88 q90)) :); have q97 := (Plot.app (Plot.app (Plot.app
        (ly q46) q59) q60) q96 :); (Plot.app (@Scale.legal_div_const G 2 q46) (Plot.app q81 (Plot.app (Plot.app q58 q92) q97)) :)
      have q100 := @legal_fun (NSA.Obj.El Flip) (fun x => Scale.R G) (internalSpace Dyn) q36 (instLawElInternalSpaceDyn Flip) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => (d2 (Y (hval i) w (S ∪ (road q17 w i_1 ∪ q62))) (Y
        (hval i) w (T ∪ (road q17 w i_1 ∪ q62))) + d2 (Y (hval i) w (S ∪ (road q17 w i_1 ∪ q83))) (Y (hval i) w (T ∪ (road q17 w i_1 ∪ q83)))) / 2) q99
      have q101 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Flip) ravg (instSummatorRElReval q41) (fun i_1 => (d2 (Y (hval i) w (S ∪ (road q17 w i_1 ∪ q62))) (Y (hval i) w (T ∪ (road q17 w i_1 ∪ q62))) + d2 (Y (hval i) w
        (S ∪ (road q17 w i_1 ∪ q83))) (Y (hval i) w (T ∪ (road q17 w i_1 ∪ q83)))) / 2) q100
      have q114 := fun (q102 : Probe) (q103 : NSA.Obj.El q102.obj → NSA.Obj.El Flip) (q104 : Plot q103) => have q105 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q102 :); have q106 := (Plot.app (Plot.app (@legal_toll G κ C q102) q105)
        (ly q102) :); have q107 := (@legal_auto _ _ _ (NSA.instAllLegalEl Time) i q102 :); have q108 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) S q102 :); have q109 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) T q102 :);
        have q110 := (Plot.app (Plot.app (Plot.app q106 q107) q108) q109 :); have q111 := (@legal_auto _ _ _ (NSA.instAllLegalEl Stream) w q102 :); have q112 := (@legal_auto _ _ _ (NSA.instAllLegalEl Pair) (ieval w i) q102 :);
        (Plot.app (Plot.app (Plot.app q110 q111) q104) q112 :)
      have q115 := @legal_fun (NSA.Obj.El Flip) (fun x => Scale.R G) (internalSpace Dyn) q36 (instLawElInternalSpaceDyn Flip) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => toll Y i S T w i_1 (ieval w i)) q114
      have q116 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Flip) ravg (instSummatorRElReval q41) (fun i_1 => toll Y i S T w i_1 (ieval w i)) q115
      have q117 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
      have q118 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q43) (4 * fee r) rfl
      have q119 := Sums.add _ (Sums.sub _ q101 (Sums.div _ 4 q116)) q118
      have q120 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q43 q44 _ (@instSupportSupp Flip q41)
      have q121 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q45 q119 True.intro q0)); intro b
  exact h.steps i w S T _

set_option maxHeartbeats 4000000 in
theorem pair_from {t} (m : t ≤ rounds) (w) (S T C : Mask) {D : Mask}
    (l : S ⊆ D) (k : T ⊆ D) :
    d2 (Y t w (S ∪ C)) (Y t w (T ∪ C)) ≤
      12 * dust r + 32 * (cap G D * (2^80*r)) := by
  have ly : Legal Y := h.legal
  apply (via (lx := by exact fun I => Plot.app (Plot.app (Plot.app (ly I) (legal_auto t I)) (legal_auto w I)) (legal_auto (S ∪ C) I))
    (ly := by exact fun I => Plot.app (Plot.app (Plot.app (ly I) (legal_auto t I)) (legal_auto w I)) (legal_auto C I)) (lz := by exact fun I => Plot.app (Plot.app (Plot.app (ly I) (legal_auto t I)) (legal_auto w I)) (legal_auto
    (T ∪ C) I)) _ (Y t w C) _).trans
  rw [d2_sym (Y t w (S ∪ C))]
  have b {A : Mask} (u : A ⊆ D) :
      d2 (Y t w C) (Y t w (A ∪ C)) ≤ 3*dust r + 8 * (cap G D * (2^80*r)) := by
    apply (h.nested m w (show C ⊆ A ∪ C from fun _ j => HFinset.mem_union.mpr (.inr j))).trans
    have c : HFinset.card ((A ∪ C) \ C) ≤ HFinset.card D := by
      (suffices q0 : ∀ (capture : ℕ), ∀ {x23 : Finset (Fin capture)}, ∀ {x24 : Finset (Fin capture)}, (∀ ⦃i : Fin capture⦄, i ∈ x23 → i ∈ x24) → ∀ (x26 : Finset (Fin capture)), @LE.le ℕ _ (@Finset.card (Fin capture) (@sdiff (Finset
         (Fin capture)) (@Finset.instSDiff (Fin capture) (fun a b => Classical.propDecidable (a = b))) (@Union.union (Finset (Fin capture)) (@Finset.instUnion (Fin capture) (fun a b => Classical.propDecidable (a = b))) x23 x26) x26))
         (Finset.card x24) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q23 := HFinset Col
          have q64 := fun (q1 : ShelfModel.Stage) => have q62 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 cols q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ q2 (@Transfer.Prog.models_empty q1) q3 :);
            have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Col _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q5 :);
            have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q6 :); have q61 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Finset (Fin (q2 (q8.run i)))) (q10 : Rep q8.stage A q9) =>
            have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Col _ (fun i => Fin (q2 (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
            (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q8.stage) (@Rep.reidx q1 _ _ _ q2 q3 q8))) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q11 :); have q60 := (fun
            (q13 : Reidx q8.stage) (q14 : (i : ShelfModel.Sample) → Finset (Fin (q2 (q8.run (q13.run i))))) (q15 : Rep q13.stage D q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q2 (q8.run
            (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q8) q13) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q16 :); have q30 := (fun (q18 : NSA.Obj.El Col) (q19 : Reidx q13.stage)
            (q20 : (i : ShelfModel.Sample) → Fin (q2 (q8.run (q13.run (q19.run i))))) (q21 : Rep q19.stage q18 q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Col _ (fun i => Fin (q2 (q8.run
            (q13.run (q19.run i))))) (@Transfer.Prog.models_empty q19.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q19.stage) (@Rep.reidx _ _ _ _ _
            (Rep.reidx (Rep.reidx q3 q8) q13) q19))) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q23 _ A _ (fun i => q9 (q13.run (q19.run i))) q22 (Rep.reidx (Rep.reidx q10 q13) q19) :);
            have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Col _ q18 _ q20 q24 q21 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
            Finset ρ.2) q23 _ D _ (fun i => q14 (q19.run i)) q22 (Rep.reidx q15 q19) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Col _ q18 _ q20 q27 q21 :); have q29 := (Transfer.Prog.tr_readProp _ (fun ρ =>
            ρ.2 ∈ ρ.1.2) _ _ q28 :); (Transfer.tr_arrow _ _ _ _ q26 q29 :) :); have q31 := (Transfer.tr_all Col _ (fun ⦃i⦄ => i ∈ A → i ∈ D) (fun i ⦃i_1⦄ => i_1 ∈ q9 (q13.run i) → i_1 ∈ q14 i) q17 q30 :); have q59 := (fun
            (q32 : Reidx q13.stage) (q33 : ∀ (i : ShelfModel.Sample) ⦃i_1 : Fin (q2 (q8.run (q13.run (q32.run i))))⦄, i_1 ∈ q9 (q13.run (q32.run i)) → i_1 ∈ q14 (q32.run i)) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Type)
            (GermKit.U.standard Type) _ Col _ (fun i => Fin (q2 (q8.run (q13.run (q32.run i))))) (@Transfer.Prog.models_empty q32.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
            (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q8) q13) q32))) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q34 :); have q58 := (fun (q36 : Reidx q32.stage)
            (q37 : (i : ShelfModel.Sample) → Finset (Fin (q2 (q8.run (q13.run (q32.run (q36.run i))))))) (q38 : Rep q36.stage C q37) => have q39 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q13) q32) q36 :);
            have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q2 (q8.run (q13.run (q32.run (q36.run i))))) (@Transfer.Prog.models_empty q36.stage) q39 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ =>
            Fin ρ.2) _ _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Col _ (fun i => Fin (q2 (q8.run (q13.run (q32.run (q36.run i)))))) (@Transfer.Prog.models_empty q36.stage) q41 :);
            have q43 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q23 _ A _ (fun i => q9 (q13.run (q32.run (q36.run i)))) q42 (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A _ (Rep.reidx q10 q13) q32) q36) :);
            have q44 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) q23 _ C _ q37 q43 q38 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instUnionEl._proof_1 Col A C) _ q44 :); have q46 := (Transfer.Prog.models_push _
            (fun ρ => Finset ρ.2) q23 _ (A ∪ C) _ (fun (i : ShelfModel.Sample) => @Union.union (Finset (Fin (q2 (q8.run (q13.run (q32.run (q36.run i))))))) (@Finset.instUnion (Fin (q2 (q8.run (q13.run (q32.run (q36.run i)))))) (fun a b =>
            Classical.propDecidable (a = b))) (q9 (q13.run (q32.run (q36.run i)))) (q37 i)) q42 q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) q23 _ C _ q37 q46 q38 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _
            (@HFinset.instSDiffEl._proof_1 Col (A ∪ C) C) _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q23 _ ((A ∪ C) \ C) _ (fun (i : ShelfModel.Sample) => @sdiff (Finset (Fin (q2 (q8.run (q13.run (q32.run
            (q36.run i))))))) (@Finset.instSDiff (Fin (q2 (q8.run (q13.run (q32.run (q36.run i)))))) (fun a b => Classical.propDecidable (a = b))) (@Union.union (Finset (Fin (q2 (q8.run (q13.run (q32.run (q36.run i))))))) (@Finset.instUnion
            (Fin (q2 (q8.run (q13.run (q32.run (q36.run i)))))) (fun a b => Classical.propDecidable (a = b))) (q9 (q13.run (q32.run (q36.run i)))) (q37 i)) (q37 i)) q42 q48 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _
            (@HFinset.card._proof_1 Col ((A ∪ C) \ C)) _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card ((A ∪ C) \ C)) _ (fun (i : ShelfModel.Sample) => @Finset.card (Fin (q2 (q8.run (q13.run
            (q32.run (q36.run i)))))) (@sdiff (Finset (Fin (q2 (q8.run (q13.run (q32.run (q36.run i))))))) (@Finset.instSDiff (Fin (q2 (q8.run (q13.run (q32.run (q36.run i)))))) (fun a b => Classical.propDecidable (a = b))) (@Union.union
            (Finset (Fin (q2 (q8.run (q13.run (q32.run (q36.run i))))))) (@Finset.instUnion (Fin (q2 (q8.run (q13.run (q32.run (q36.run i)))))) (fun a b => Classical.propDecidable (a = b))) (q9 (q13.run (q32.run (q36.run i)))) (q37 i))
            (q37 i))) (@Transfer.Prog.models_empty q36.stage) q50 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 Col D) _ (@Transfer.Prog.models_push _ _ _ q23 _ D _ _ q42 (@Rep.reidx _ _ _ D _
            (@Rep.reidx _ _ _ D q14 q15 q32) q36)) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card D) _ (fun i => Finset.card (q14 (q32.run (q36.run i)))) q51 q52 :);
            have q54 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q53 :); have q56 := (fun (q55 : ShelfModel.Sample) => q0 _ (q33 (q36.run q55)) (q37 q55) :); (Transfer.doneBase q36.stage _ (Transfer.finish _ _ q54 q56) :) :);
            (Transfer.discharge _ _ Mask _ _ q35 q58 :) :); (Transfer.dischargeProof _ _ _ u _ q31 q59 :) :); (Transfer.discharge _ _ Mask _ _ q12 q60 :) :); (Transfer.discharge _ _ Mask _ _ q7 q61 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q62 :)
          exact Transfer.doneClose _ _ q64); clear C D l k A u; intro capture A D u C)
      apply Finset.card_le_card; intro; simp; tauto
    have rp := h.charge.pos
    gcongr
    unfold cap; (set_option backward.isDefEq.respectTransparency false in
                 rename_i qi1
                 let q2 := HFinset.card ((A ∪ C) \ C)
                 let q3 := Scale.res G (hnatCast q2)
                 let q4 : (Hy ℝ) := hnatCast (HFinset.card D)
                 let q5 := Scale.res G q4
                 have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                 let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                 let q9 := Slack 700000000
                 let q10 := Tropic.Step.zero q8
                 have q12 := fun (q6 : Tropic.Good q8 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q8 true true q9) (Tropic.Op.ltNot q8 q10 q9) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q8 q9 true q6)
                 let q13 := Tropic.Step.one q8
                 have q14 := Tropic.Step.cmp_link q8 (Scale.v root) q9 q13 (@And.right _ _ (@SlackS_cmp _)) q12
                 let q15 := Tropic.Step.cost q8 (Scale.v root)
                 let q16 := Q 509999999
                 let q17 := Scale.R.val q5
                 let q18 := q4 - q17
                 let q19 := Scale.R.val q3
                 let q20 := Tropic.Op.sub q8 q19 q17
                 let q21 : (Hy ℝ) := hnatCast Current.base
                 let q22 := Tropic.Step.cost q8 q21
                 let q23 := q21 ^ 100
                 let q24 : (Hy ℝ) := hnatCast cols
                 let q25 := hnatCast q2 - q19
                 let q26 : (Hy ℝ) := hnatCast (HFinset.card ((A ∪ C) \ C))
                 let q27 : (Tropic.Basis q8) := { base := 409, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q15) (Tropic.fork q8 1 (fun h => q13) fun h => Scale.v root)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h =>
                                                    q16) fun h => Tropic.Step.cost q8 q16) (Tropic.fork q8 5 (fun h => q9) fun h => q18))) (Tropic.fork q8 10 (Tropic.fork q8 8 (Tropic.fork q8 7 (fun h => q20) fun h => q22) (Tropic.fork q8 9
                   (fun h => q21) fun h => q4)) (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => q23) fun h => q24) (Tropic.fork q8 13 (fun h => q25) fun h => q26))) }
                 have q28 := Tropic.spot_intro q8 q27 4 (Tropic.Step.cost q8 q16) 409 rfl rfl
                 let q29 := Tropic.Step.two q8
                 let q30 := Tropic.Mag.join q8 q29 q16
                 let q31 := Tropic.Mag.join q8 q30 (Scale.v G)
                 have q32 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q8 q31)
                 have q33 := Tropic.Mag.marked _ _ _ _ _ q28 (Tropic.Mag.rightMark _ _ _ _ q32)
                 have q36 := fun (q34 : Tropic.Good q8 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q8 true true q16) (Tropic.Op.ltNot q8 q10 q16) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q8 q16 true q34)
                 have q37 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q8 q27 3 q16 409 rfl rfl) _ _ q28 (Tropic.Step.cost_lb q8 q16) q36 (Tropic.Mag.leftMark _ _ _ _ q32)
                 have q38 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ (@Tropic.spot_intro q8 _ 1 q13 409 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q33 _ q37)
                 have q39 := @Iff.mp _ (¬Tropic.Cmp q8 q29 q16 q13) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                 have q40 := Tropic.checked q8 q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 1))
                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 3))))))) 409 rfl rfl
                 have q41 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q27 1 q13 409 rfl rfl) _ _ (Tropic.spot_intro q8 q27 3 q16 409 rfl rfl) q39 q14 _ q38 q40
                 have q42 := @Iff.mp _ (¬Tropic.Cmp q8 q16 q9 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                 have q43 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q27 1 q13 409 rfl rfl)
                 have q44 := Tropic.Mag.ofUnit _ _ q31 _ (Tropic.Mag.negUnit _ _ _ q43)
                 have q45 := Tropic.spot_intro q8 q27 2 (Scale.v root) 409 rfl rfl
                 have q47 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q8 q30)
                 have q48 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q28 q47) _ (@Tropic.Mag.weak q8 q27 q30 q29 q16 _ (Tropic.spot_intro q8 q27 3 q16 409 rfl rfl) _ _ q28 (Tropic.Step.cost_lb q8 q16) q36
                   (@Tropic.Mag.leftMark q8 q30 q29 q16 (Tropic.Mag.rootMark q8 q30)))
                 have q49 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q30 _ q43) _ q48
                 have q50 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q27 1 q13 409 rfl rfl) _ _ (Tropic.spot_intro q8 q27 3 q16 409 rfl rfl) q39 q14 _ q49 q40
                 have q51 := Tropic.Mag.ofUnit _ _ q30 _ (Tropic.Mag.negUnit _ _ _ q43)
                 have q54 := fun (q52 : Tropic.Good q8 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q52)
                 have q55 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q8 q30)
                 have q61 := fun (q46 : Tropic.Cmp q8 q29 q15 q13) => have q56 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q27 0 q15 409 rfl rfl) _ _ (Tropic.spot_intro q8 q27 1 q13 409 rfl rfl) q46 q54 q55 :);
                   have q57 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q27 0 q15 409 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q51 _ q56) (@Tropic.checked q8 q27 _ 409 rfl rfl) :); have q58 := (Tropic.Mag.weak _ _ _ _ _ _
                   (Tropic.spot_intro q8 q27 5 q9 409 rfl rfl) _ _ (Tropic.spot_intro q8 q27 1 q13 409 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q12 q57 :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _
                   (Tropic.spot_intro q8 q27 1 q13 409 rfl rfl) _ _ (Tropic.spot_intro q8 q27 5 q9 409 rfl rfl) q42 q14 _ q58 (@Tropic.checked q8 q27 _ 409 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q50 q59) :)
                 have q62 := Tropic.Step.cmp_link _ q29 _ _ (Tropic.Step.cost_ub _ _ q61) q54
                 have q63 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q8 q31)
                 have q64 := Tropic.Mag.weak _ _ _ _ _ _ q45 _ _ (Tropic.spot_intro q8 q27 1 q13 409 rfl rfl) (root_le h) q62 q63
                 have q65 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q8 q27 0 q15 409 rfl rfl) _ _ q45 (Tropic.Step.cost_ub _ _ q61) q54 (Tropic.Mag.leftMark _ _ _ _ q32)
                 have q66 := Tropic.Mag.plus _ _ _ _ q44 _ (Tropic.Mag.plus _ _ _ _ q64 _ q65)
                 have q67 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q27 0 q15 409 rfl rfl) _ q66 (@Tropic.checked q8 q27 _ 409 rfl rfl)
                 have q68 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q27 5 q9 409 rfl rfl) _ _ (Tropic.spot_intro q8 q27 1 q13 409 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q12 q67
                 have q69 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q27 1 q13 409 rfl rfl) _ _ (Tropic.spot_intro q8 q27 5 q9 409 rfl rfl) q42 q14 _ q68 (@Tropic.checked q8 q27 _ 409 rfl rfl)
                 have q73 := Tropic.Mag.weak q8 q27 q30 q29 q15 (Tropic.Pack.spot (Nat.pow 409 0)) (Tropic.spot_intro q8 q27 0 q15 409 rfl rfl) (Scale.v root) (Tropic.Pack.spot (Nat.pow 409 2)) q45 (Tropic.Step.cost_ub _ _ q61) q54 q55
                 have q76 := fun (q74 : Tropic.Good q8 false false q22) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q74)
                 have q85 := fun (q72 : Tropic.Cmp q8 q29 q22 q13) => have q77 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q27 8 q22 409 rfl rfl) _ _ (Tropic.spot_intro q8 q27 1 q13 409 rfl rfl) q72 q76 q55 :);
                   have q78 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q27 8 q22 409 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q51 _ q77) (@Tropic.checked q8 q27 _ 409 rfl rfl) :); have q79 := (Tropic.Mag.weak _ _ _ _ _ _ q45 _ _
                   (Tropic.spot_intro q8 q27 1 q13 409 rfl rfl) (@And.left _ _ root_cmp) q62 q78 :); have q80 := (Tropic.Mag.plus q8 q27 q30 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 409 0)))) q73 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 2)))) q79 :); have q81 := (Tropic.Mag.forceMark _ _ _ _ _
                   (Tropic.spot_intro q8 q27 0 q15 409 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q51 _ q80) (@Tropic.checked q8 q27 _ 409 rfl rfl) :); have q82 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q27 5 q9 409 rfl rfl) _ _
                   (Tropic.spot_intro q8 q27 1 q13 409 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q12 q81 :); have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q27 1 q13 409 rfl rfl) _ _
                   (Tropic.spot_intro q8 q27 5 q9 409 rfl rfl) q42 q14 _ q82 (@Tropic.checked q8 q27 _ 409 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q50 q83) :)
                 have q86 := Tropic.Mag.weak q8 q27 q31 q29 q22 (Tropic.Pack.spot (Nat.pow 409 8)) (Tropic.spot_intro q8 q27 8 q22 409 rfl rfl) q21 (Tropic.Pack.spot (Nat.pow 409 9)) (Tropic.spot_intro q8 q27 9 q21 409 rfl rfl)
                   (Tropic.Step.cost_ub _ _ q85) q76 (Tropic.Mag.leftMark _ _ _ _ q32)
                 have q87 := Tropic.Step.cmp_link _ q29 _ _ (Tropic.Step.cost_ub _ _ q85) q76
                 have q88 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q27 9 q21 409 rfl rfl) _ _ (Tropic.spot_intro q8 q27 1 q13 409 rfl rfl) (@And.right _ _ root_cmp) q87 q67
                 have q89 := Tropic.Mag.plus _ _ _ _ q44 _ (Tropic.Mag.plus _ _ _ _ q86 _ q88)
                 have q90 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q27 8 q22 409 rfl rfl) _ q89 (@Tropic.checked q8 q27 _ 409 rfl rfl)
                 have q91 := Tropic.Mag.marked q8 q27 q31 q21 (Tropic.Pack.spot (Nat.pow 409 8)) (Tropic.spot_intro q8 q27 8 q22 409 rfl rfl) q90
                 have q92 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q91 100) _ (@Tropic.Mag.times q8 q27 q31 _ (@Tropic.Mag.weak q8 q27 q31 q29 q21 _ (Tropic.spot_intro q8 q27 9 q21 409 rfl rfl) q22 _
                   (Tropic.spot_intro q8 q27 8 q22 409 rfl rfl) (@Tropic.Step.cost_lb q8 q21) q87 (Tropic.Mag.leftMark _ _ _ _ q32)) 100)
                 have q93 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q31 _ q43) _ q92
                 have q95 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                 have q96 := @Cash.Proof.preB _ (Tropic.X.NF.setup q8) q21 _ _ _ 1 1 q95
                 have q97 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q96 rfl
                 let q98 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q21 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))
                 have q99 := Tropic.X.NF.powDouble _ q98 1 _ _ (@Tropic.X.NF.powFirst q8 _) q97
                 have q100 := @Cash.Proof.preB _ (Tropic.X.NF.setup q8) q21 _ _ _ 2 1 q95
                 have q101 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q100 rfl
                 have q102 := Tropic.X.NF.powStep q8 q98 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q21 2 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf
                   (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q21 3 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))) q99 q101
                 have q103 := @Cash.Proof.preB _ (Tropic.X.NF.setup q8) q21 _ _ _ 3 3 q95
                 have q104 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q103 rfl
                 have q105 := @Cash.Proof.preB _ (Tropic.X.NF.setup q8) q21 _ _ _ 6 6 q95
                 have q106 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q105 rfl
                 have q107 := Tropic.X.NF.powDouble _ q98 6 _ _ (Tropic.X.NF.powDouble _ q98 3 _ _ q102 q104) q106
                 have q108 := @Cash.Proof.preB _ (Tropic.X.NF.setup q8) q21 _ _ _ 12 12 q95
                 have q109 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q108 rfl
                 have q110 := @Cash.Proof.preB _ (Tropic.X.NF.setup q8) q21 _ _ _ 24 1 q95
                 have q111 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q110 rfl
                 let q112 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q21 24 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))
                 let q113 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q21 25 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))
                 have q114 := Tropic.X.NF.powStep q8 q98 24 q112 q113 (Tropic.X.NF.powDouble _ q98 12 _ _ q107 q109) q111
                 have q115 := @Cash.Proof.preB _ (Tropic.X.NF.setup q8) q21 _ _ _ 25 25 q95
                 have q116 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q115 rfl
                 have q117 := @Cash.Proof.preB _ (Tropic.X.NF.setup q8) q21 _ _ _ 50 50 q95
                 have q118 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q117 rfl
                 have q119 := Tropic.X.NF.powDouble _ q98 50 _ _ (Tropic.X.NF.powDouble _ q98 25 _ _ q114 q116) q118
                 let q120 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q21 100 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                 let q121 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q120
                 have q122 := Tropic.X.NF.powEnd q8 q21 q23 100 q98 q121 rfl (Tropic.X.NF.atom q8 q21) q119
                 have q124 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q120 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q125 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q120 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 let q126 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q24 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                 let q127 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q126
                 have q128 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q127
                 have q129 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q125 q128
                 have q130 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q24 q23) (Tropic.X.NF.atom q8 q24) q122 q129
                 have q131 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q24 q23) cols_cast)
                 have q132 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q126 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q133 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8))
                 have q134 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q125 q132 q133
                 have q135 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q24 _ _ _ q130 q131) q134
                 have q136 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q126)
                 have q137 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q125 q136
                 have q139 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q126 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 let q152 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q4 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                 let q153 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q152
                 have q154 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q153
                 have q155 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q139 q154
                 have q156 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q4 q24) (Tropic.X.NF.atom q8 q4) (Tropic.X.NF.atom q8 q24) q155
                 have q157 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q4 q24)) (Tropic.Op.leSub q8 q4 q24) (mask_cols D)
                 have q158 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q152 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q159 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q158 q139 q133
                 have q160 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q4 _ _ _ q156 q157) q159
                 let q161 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q152
                 have q162 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q161
                 have q163 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q139 q162
                 have q165 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q152 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have q168 := fun (q70 : ¬Tropic.Cmp q8 (Scale.v G) q4 q13) => have q150 := (fun (q71 : Tropic.Cmp q8 q29 q4 q24) => have q143 := (fun (q94 : ¬Tropic.Cmp q8 q29 q24 q23) =>
                   have q123 := (Tropic.X.D.small q8 true q24 true q23 q121 q122 q94 :); have q138 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q123 q124) q135 q137 :); have q140 := (Tropic.X.D.doneNeg _ _ _ _ _ q138
                   (Tropic.X.NF.atom q8 q24) q139 :); have q141 := (Tropic.Step.sign_zero q8 q24 (Cash.NSARules.nat_nonneg cols) q140 :); (Tropic.Step.cmp_link _ _ _ _ q71 (Tropic.Step.cmp_z _ _ _ _ q70) q141 :) :);
                   have q144 := (Tropic.Step.cmp_link _ _ _ _ q71 (Tropic.Step.cmp_z _ _ _ _ q70) :); have q145 := (Tropic.Mag.weak q8 q27 q31 q29 q24 (Tropic.Pack.spot (Nat.pow 409 12)) (Tropic.spot_intro q8 q27 12 q24 409 rfl rfl) q23
                   (Tropic.Pack.spot (Nat.pow 409 11)) (Tropic.spot_intro q8 q27 11 q23 409 rfl rfl) (Classical.byContradiction q143) q144 (Tropic.Mag.leftMark _ _ _ _ q32) :); have q146 := (Tropic.Mag.weak _ _ _ _ _ _
                   (Tropic.spot_intro q8 q27 10 q4 409 rfl rfl) _ _ (Tropic.spot_intro q8 q27 12 q24 409 rfl rfl) q71 (Tropic.Step.cmp_z _ _ _ _ q70) (Tropic.Mag.leftMark _ _ _ _ q32) :); have q147 := (Tropic.Mag.plus _ _ _ _
                   (@Tropic.Mag.ofUnit q8 q27 q31 _ (@Tropic.Mag.ofPow q8 q27 q21 _ (Tropic.spot_intro q8 q27 9 q21 409 rfl rfl) q23 _ (@Tropic.spot_intro q8 q27 11 q23 409 rfl rfl) 100 rfl q87)) _ (Tropic.Mag.plus _ _ _ _ q145 _ q146) :);
                   have q148 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q27 1 q13 409 rfl rfl) _ _ (Tropic.spot_intro q8 q27 10 q4 409 rfl rfl) q70 q14 _ (Tropic.Mag.plus _ _ _ _ q93 _ q147)
                   (@Tropic.checked q8 q27 _ 409 rfl rfl) :); have q149 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q41 q69) q148 :); (Tropic.Mag.finish _ _ q149 :) :); have q151 := (Tropic.X.D.small q8 true q4 true q24 q127
                   (Tropic.X.NF.atom q8 q24) q150 :); have q164 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q151 q132) q160 q163 :); have q166 := (Tropic.X.D.doneNeg _ _ _ _ _ q164 (Tropic.X.NF.atom q8 q4) q165 :);
                   have q167 := (Tropic.Step.sign_zero q8 q4 (Cash.NSARules.nat_nonneg (HFinset.card D)) q166 :); (Tropic.Step.cmp_z _ _ _ _ q70 q167 :)
                 have q169 := Tropic.Op.impApp _ _ (@Scale.res_approx G q4) (Classical.byContradiction q168)
                 have q170 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q13 q18) (@Iff.refl _) q169
                 let q172 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q26 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                 let q173 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q172
                 have q174 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q173
                 have q175 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q165 q174
                 have q176 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q26 q4) (Tropic.X.NF.atom q8 q26) (Tropic.X.NF.atom q8 q4) q175
                 have q177 := Tropic.X.Map.weak q8 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal (HFinset.card ((A ∪ C) \ C)) (HFinset.card D)
                 have q178 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q26 q4)) q177 c
                 have q179 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q172 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q180 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) q173 q161 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q172) q153 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ)
                   (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q179 q165 q133
                 have q181 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q20 _ _ _ q176 q178) q180
                 have q185 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q139 q174
                 have q186 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q26 q24) (Tropic.X.NF.atom q8 q26) (Tropic.X.NF.atom q8 q24) q185
                 have q187 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q26 q24)) (Tropic.Op.leSub q8 q26 q24) (mask_cols ((A ∪ C) \ C))
                 have q188 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q179 q139 q133
                 have q189 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q26 _ _ _ q186 q187) q188
                 have q192 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q172)
                 have q193 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q139 q192
                 have q194 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q172 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have q208 := fun (q183 : ¬Tropic.Cmp q8 (Scale.v G) q26 q13) => have q197 := (fun (q184 : ¬Tropic.Cmp q8 q29 q26 q24) => have q190 := (Tropic.X.D.small q8 true q26 true q24 q127 (Tropic.X.NF.atom q8 q24) q184 :);
                   have q191 := (Tropic.X.D.negate q8 true q26 q127 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q126) q190 q132 :); have q195 := (Tropic.X.D.doneNeg q8 true q26 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8)
                   (⟨0, 1, 0⟩) q172) q173 (Tropic.X.D.plus _ _ _ _ _ _ q191 q189 q193) (Tropic.X.NF.atom q8 q26) q194 :); have q196 := (Tropic.Step.sign_zero q8 q26 (Cash.NSARules.nat_nonneg q2) q195 :);
                   (Tropic.Step.cmp_z _ _ _ _ q183 q196 :) :); have q202 := (fun (q198 : Tropic.Cmp q8 q29 q24 q23) => have q199 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q27 q31 _ (@Tropic.Mag.ofPow q8 q27 q21 _
                   (Tropic.spot_intro q8 q27 9 q21 409 rfl rfl) q23 _ (Tropic.spot_intro q8 q27 11 q23 409 rfl rfl) 100 rfl q87)) _ (@Tropic.Mag.plus q8 q27 q31 _ (@Tropic.Mag.weak q8 q27 q31 q29 q26 _
                   (Tropic.spot_intro q8 q27 14 q26 409 rfl rfl) q24 _ (Tropic.spot_intro q8 q27 12 q24 409 rfl rfl) (Classical.byContradiction q197) (Tropic.Step.cmp_z _ _ _ _ q183) (Tropic.Mag.leftMark _ _ _ _ q32)) _
                   (@Tropic.Mag.weak q8 q27 q31 q29 q24 _ (Tropic.spot_intro q8 q27 12 q24 409 rfl rfl) q23 _ (Tropic.spot_intro q8 q27 11 q23 409 rfl rfl) q198 (@Tropic.Step.cmp_link q8 q29 q26 q24 (Classical.byContradiction q197)
                   (Tropic.Step.cmp_z _ _ _ _ q183)) (Tropic.Mag.leftMark _ _ _ _ q32))) :); have q200 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q27 1 q13 409 rfl rfl) _ _
                   (Tropic.spot_intro q8 q27 14 q26 409 rfl rfl) q183 q14 _ (Tropic.Mag.plus _ _ _ _ q93 _ q199) (@Tropic.checked q8 q27 _ 409 rfl rfl) :); have q201 := (Tropic.Mag.joinOut _ _ _ _
                   (Tropic.Mag.joinOut _ _ _ _ q41 q69) q200 :); (Tropic.Mag.finish _ _ q201 :) :); have q203 := (Tropic.X.D.small q8 true q24 true q23 q121 q122 q202 :); have q204 := (Tropic.X.D.plus _ _ _ _ _ _
                   (Tropic.X.D.negate _ _ _ _ _ q203 q124) q135 q137 :); have q205 := (Tropic.X.D.doneNeg _ _ _ _ _ q204 (Tropic.X.NF.atom q8 q24) q139 :); have q206 := (Tropic.Step.sign_zero q8 q24 (Cash.NSARules.nat_nonneg cols) q205 :);
                   (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q197) (Tropic.Step.cmp_z _ _ _ _ q183) q206 :)
                 have q209 := Tropic.Op.impApp _ _ (@Scale.res_approx G _) (Classical.byContradiction q208)
                 have q210 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q13 q25) (@Iff.refl _) q209
                 have q215 := Tropic.X.G.sub _ _ _ _ _ (XRTrop.val G q3) (XRTrop.val G q5) (Tropic.Op.subRow q8 q19 q17)
                 have q216 := Tropic.spot_intro q8 q27 1 q13 409 rfl rfl
                 have q217 := Tropic.spot_intro q8 q27 7 q20 409 rfl rfl
                 let q224 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q19 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                 have q225 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q224 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have q226 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q225 q174
                 have q227 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q26 q19) (Tropic.X.NF.atom q8 q26) (Tropic.X.NF.atom q8 q19) q226
                 let q228 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q224
                 have q230 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q153
                 let q231 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q17 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                 have q232 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q231 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have q233 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q232 q230
                 have q234 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q4 q17) (Tropic.X.NF.atom q8 q4) (Tropic.X.NF.atom q8 q17) q233
                 have q236 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q232 q158 q133
                 have q237 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) q228 q161
                 let q238 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q231
                 have q239 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) q173 q238
                 have q240 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q238 q173) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q161 q228)
                 have q241 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q239 q237 q240
                 have q243 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q228
                 have q244 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q8) q161 q228 q153 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q228 q158 q243
                 have q245 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q238 q228
                 have q246 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q238
                 have q247 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q8) q238 q173 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q172) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q238 q194 q246
                 have q248 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q247 q244 q245
                 have q249 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q224)
                 have q250 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q232 q249
                 have q251 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q19 q17) (Tropic.X.NF.atom q8 q19) (Tropic.X.NF.atom q8 q17) q250
                 have q252 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q231 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q253 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) q238 q228 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q231) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q224) (@Cash.Proof.z (Hy ℝ)
                   (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q252 q225 q133
                 have q260 := fun (q1 : ¬q3 ≤ q5) => have q213 := (fun (q211 : Tropic.Good q8 false false q20) => have q212 := (@Iff.mpr _ (Tropic.Good q8 true true q20) (Tropic.Op.leSub q8 q19 q17) (Tropic.Step.of_zero _ _ true q211) :);
                   (q1 (Iff.mpr (@RTrop.le G q3 q5) q212) :) :); have q218 := (Tropic.X.G.lower _ _ _ q215 rfl q213 :); have q219 := (Tropic.Mag.weak q8 q27 q31 (Scale.v G) q13 (Tropic.Pack.spot (Nat.pow 409 1)) q216 q20 (Tropic.Pack.spot
                   (Nat.pow 409 7)) q217 q218 q14 q63 :); have q223 := (fun (q182 : Tropic.Promo q8 false q20 q25) => have q214 := (Tropic.Step.cmp_link _ q29 _ _ (Tropic.Step.promo_cmp _ _ _ _ q182) q213 :);
                   have q220 := (Tropic.Mag.weak _ _ _ q29 _ _ q217 _ _ (Tropic.spot_intro q8 q27 13 q25 409 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q182) q213 (Tropic.Mag.leftMark _ _ _ _ q32) :);
                   have q221 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q27 13 q25 409 rfl rfl) _ _ (Tropic.spot_intro q8 q27 1 q13 409 rfl rfl) q210 q214 _ (Tropic.Mag.plus _ _ _ _ q219 _ q220)
                   (@Tropic.checked q8 q27 _ 409 rfl rfl) :); have q222 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q41 q69) q221 :); (Tropic.Mag.finish _ _ q222 :) :); have q229 := (Tropic.X.D.lack q8 q20 false q25
                   (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q173 q228) q227 q223 :); have q256 := (fun (q171 : ¬Tropic.Promo q8 true q20 q18) => have q235 := (Tropic.X.D.lack q8 q20 true q18 (@Cash.Proof.node (Hy ℝ)
                   (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q231) q153) q234 q171 :); have q242 := (Tropic.X.D.plus _ _ _ _ _ _ q229 (Tropic.X.D.negate _ _ _ _ _ q235 q236) q241 :);
                   have q254 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q181 q242 q248) q251 q253 :); have q255 := (@Iff.mpr _ (Tropic.Good q8 true true q20) (Tropic.Op.leSub q8 q19 q17) q254 :); (q1 (Iff.mpr
                   (@RTrop.le G q3 q5) q255) :) :); have q257 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q256) :); have q258 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q27 6 q18 409 rfl rfl) _ _
                   (Tropic.spot_intro q8 q27 1 q13 409 rfl rfl) q170 (Tropic.Step.cmp_link _ q29 _ _ q257 q213) _ (@Tropic.Mag.plus q8 q27 q31 _ q219 _ (@Tropic.Mag.weak q8 q27 q31 q29 q20 _ q217 q18 _
                   (Tropic.spot_intro q8 q27 6 q18 409 rfl rfl) q257 q213 (Tropic.Mag.leftMark _ _ _ _ q32))) (@Tropic.checked q8 q27 _ 409 rfl rfl) :); have q259 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q41 q69) q258 :);
                   (Tropic.Mag.finish _ _ q259 :)
                 exact Classical.byContradiction q260)
  linarith only [b l,b k]

set_option maxHeartbeats 4000000 in
theorem diam {t} (m : t ≤ rounds) (w S T) :
    d2 (Y t w S) (Y t w T) ≤ (G.res cols)^2 * r := by
  let D := HFinset.univ Col
  have e := h.pair_from m w S T ∅ (D := D)
    (fun _ _ => HFinset.mem_univ _) (fun _ _ => HFinset.mem_univ _)
  have emp (S : Mask) : S ∪ ∅ = S := by (suffices q0 : ∀ (capture : ℕ), ∀ (x19 : Finset (Fin capture)), @Eq (Finset (Fin capture)) (@Union.union (Finset (Fin capture)) (@Finset.instUnion (Fin capture) (fun a b => Classical.propDecidable
                                           (a = b))) x19 ∅) x19 from (by
                                            set_option backward.isDefEq.respectTransparency false in
                                            have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 cols q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ q2
                                              (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                              (GermKit.U.standard Type) _ Col _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q6 :); have q19 := (fun
                                              (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Finset (Fin (q2 (q8.run i)))) (q10 : Rep q8.stage S q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                              (GermKit.U.standard Type) _ Col _ (fun i => Fin (q2 (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                              (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q8.stage) (@Rep.reidx q1 _ _ _ q2 q3 q8))) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2)
                                              (HFinset Col) _ S _ q9 q11 q10 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instEmptyCollectionEl._proof_1 Col) _ q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ =>
                                              Finset ρ.1.2) (HFinset Col) _ ∅ _ (fun i => ∅) q12 q13 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instUnionEl._proof_1 Col S ∅) _ q14 :); have q17 := (fun
                                              (q16 : ShelfModel.Sample) => q0 (q2 (q8.run q16)) (q9 q16) :); have q18 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q15 q10) q17 :); (Transfer.doneBase q8.stage _ q18 :) :);
                                              (Transfer.discharge _ _ Mask _ _ q7 q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q20 :)
                                            exact Transfer.doneClose _ _ q22); clear S; intro capture S); simp
  rw [emp,emp] at e
  refine e.trans ?_
  unfold dust cap; (set_option backward.isDefEq.respectTransparency false in
                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 10)
                    let q3 : (Hy ℝ) := hnatCast cols
                    let q4 := Scale.res G q3
                    let q5 := r / q4 ^ 8
                    let q6 := 12 * q5
                    have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
                    let q8 : (Hy ℝ) := hnatCast (HFinset.card D)
                    have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    let q10 : (Scale.R G) := 2 ^ 80
                    let q11 := Scale.res G q8 * (q10 * r)
                    let q12 := 32 * q11
                    have q14 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q15 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q14 }
                    let q16 := Slack 700000000
                    let q17 := Tropic.Step.zero q15
                    have q19 := fun (q13 : Tropic.Good q15 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q15 true true q16) (Tropic.Op.ltNot q15 q17 q16) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q15 q16 true q13)
                    let q20 := Tropic.Step.one q15
                    have q21 := Tropic.Step.cmp_link q15 (Scale.v root) q16 q20 (@And.right _ _ (@SlackS_cmp _)) q19
                    let q22 := Tropic.Step.cost q15 (Scale.v root)
                    let q23 := Q 509999999
                    let q24 := Scale.R.val q4
                    let q25 := q3 - q24
                    let q26 : (Hy ℝ) := hnatCast Current.base
                    let q27 := Tropic.Step.cost q15 q26
                    let q28 := q26 ^ 100
                    let q29 := q24 ^ 8
                    let q30 := Tropic.Op.inv q15 q29
                    let q31 := Scale.R.val r / Scale.R.val (q4 ^ 8)
                    let q32 := Scale.R.val (q4 ^ 2) * Scale.R.val r
                    let q33 := @HPow.hPow (NSA.Obj.El (fixed ℝ)) ℕ (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) 80
                    let q34 := Scale.R.val q10 * Scale.R.val r
                    let q35 := Scale.R.val (Scale.res G q8)
                    let q36 := q35 * Scale.R.val (q10 * r)
                    let q37 := q8 - q35
                    have q38 := Tropic.spot_intro q15 (({ base := 4053, env := Tropic.fork q15 11 (Tropic.fork q15 5 (Tropic.fork q15 2 (Tropic.fork q15 0 (fun h => q22) (Tropic.fork q15 1 (fun h => q20) fun h => Scale.v root))
                                                            (Tropic.fork q15 3 (fun h => q23) (Tropic.fork q15 4 (fun h => Tropic.Step.cost q15 q23) fun h => q16))) (Tropic.fork q15 8 (Tropic.fork q15 6 (fun h => q25) (Tropic.fork q15 7
                                                            (fun h => q27) fun h => q26)) (Tropic.fork q15 9 (fun h => q28) (Tropic.fork q15 10 (fun h => q3) fun h => q24)))) (Tropic.fork q15 17 (Tropic.fork q15 14 (Tropic.fork q15 12
                      (fun h => q29) (Tropic.fork q15 13 (fun h => q30) fun h => Scale.R.val r)) (Tropic.fork q15 15 (fun h => q31) (Tropic.fork q15 16 (fun h => q24 ^ 2) fun h => q32))) (Tropic.fork q15 20 (Tropic.fork q15 18 (fun h => 2)
                      (Tropic.fork q15 19 (fun h => q33) fun h => q34)) (Tropic.fork q15 22 (Tropic.fork q15 21 (fun h => q35) fun h => q36) (Tropic.fork q15 23 (fun h => q37) fun h => q8)))) } : (Tropic.Basis q15)) :) 4
                      (Tropic.Step.cost q15 q23) 4053 rfl rfl
                    let q39 := Tropic.Step.two q15
                    let q40 := Tropic.Mag.join q15 q39 q23
                    let q41 := Tropic.Mag.join q15 q40 (Scale.v G)
                    have q42 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q15 q41)
                    have q43 := Tropic.Mag.marked _ _ _ _ _ q38 (Tropic.Mag.rightMark _ _ _ _ q42)
                    have q46 := fun (q44 : Tropic.Good q15 false false q23) => @Iff.mp (0 < q23) (¬Tropic.Good q15 true true q23) (Tropic.Op.ltNot q15 q17 q23) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q15 q23 true q44)
                    have q47 := Tropic.Mag.weak _ _ _ q39 _ _ (@Tropic.spot_intro q15 _ 3 q23 4053 rfl rfl) _ _ q38 (Tropic.Step.cost_lb q15 q23) q46 (Tropic.Mag.leftMark _ _ _ _ q42)
                    have q48 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 _ _ _ (@Tropic.Mag.ofOne q15 _ _ (@Tropic.spot_intro q15 _ 1 q20 4053 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q43 _ q47)
                    have q49 := Tropic.spot_intro q15 (({ base := 4053, env := Tropic.fork q15 11 (Tropic.fork q15 5 (Tropic.fork q15 2 (Tropic.fork q15 0 (fun h => q22) (Tropic.fork q15 1 (fun h => q20) fun h => Scale.v root))
                                                            (Tropic.fork q15 3 (fun h => q23) (Tropic.fork q15 4 (fun h => Tropic.Step.cost q15 q23) fun h => q16))) (Tropic.fork q15 8 (Tropic.fork q15 6 (fun h => q25) (Tropic.fork q15 7
                                                            (fun h => q27) fun h => q26)) (Tropic.fork q15 9 (fun h => q28) (Tropic.fork q15 10 (fun h => q3) fun h => q24)))) (Tropic.fork q15 17 (Tropic.fork q15 14 (Tropic.fork q15 12
                      (fun h => q29) (Tropic.fork q15 13 (fun h => q30) fun h => Scale.R.val r)) (Tropic.fork q15 15 (fun h => q31) (Tropic.fork q15 16 (fun h => q24 ^ 2) fun h => q32))) (Tropic.fork q15 20 (Tropic.fork q15 18 (fun h => 2)
                      (Tropic.fork q15 19 (fun h => q33) fun h => q34)) (Tropic.fork q15 22 (Tropic.fork q15 21 (fun h => q35) fun h => q36) (Tropic.fork q15 23 (fun h => q37) fun h => q8)))) } : (Tropic.Basis q15)) :) 1 q20 4053 rfl rfl
                    have q50 := Tropic.spot_intro q15 (({ base := 4053, env := Tropic.fork q15 11 (Tropic.fork q15 5 (Tropic.fork q15 2 (Tropic.fork q15 0 (fun h => q22) (Tropic.fork q15 1 (fun h => q20) fun h => Scale.v root))
                                                            (Tropic.fork q15 3 (fun h => q23) (Tropic.fork q15 4 (fun h => Tropic.Step.cost q15 q23) fun h => q16))) (Tropic.fork q15 8 (Tropic.fork q15 6 (fun h => q25) (Tropic.fork q15 7
                                                            (fun h => q27) fun h => q26)) (Tropic.fork q15 9 (fun h => q28) (Tropic.fork q15 10 (fun h => q3) fun h => q24)))) (Tropic.fork q15 17 (Tropic.fork q15 14 (Tropic.fork q15 12
                      (fun h => q29) (Tropic.fork q15 13 (fun h => q30) fun h => Scale.R.val r)) (Tropic.fork q15 15 (fun h => q31) (Tropic.fork q15 16 (fun h => q24 ^ 2) fun h => q32))) (Tropic.fork q15 20 (Tropic.fork q15 18 (fun h => 2)
                      (Tropic.fork q15 19 (fun h => q33) fun h => q34)) (Tropic.fork q15 22 (Tropic.fork q15 21 (fun h => q35) fun h => q36) (Tropic.fork q15 23 (fun h => q37) fun h => q8)))) } : (Tropic.Basis q15)) :) 3 q23 4053 rfl rfl
                    have q51 := @Iff.mp _ (¬Tropic.Cmp q15 q39 q23 q20) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                    have q52 := Tropic.checked q15 (({ base := 4053, env := Tropic.fork q15 11 (Tropic.fork q15 5 (Tropic.fork q15 2 (Tropic.fork q15 0 (fun h => q22) (Tropic.fork q15 1 (fun h => q20) fun h => Scale.v root))
                                                         (Tropic.fork q15 3 (fun h => q23) (Tropic.fork q15 4 (fun h => Tropic.Step.cost q15 q23) fun h => q16))) (Tropic.fork q15 8 (Tropic.fork q15 6 (fun h => q25) (Tropic.fork q15 7
                                                         (fun h => q27) fun h => q26)) (Tropic.fork q15 9 (fun h => q28) (Tropic.fork q15 10 (fun h => q3) fun h => q24)))) (Tropic.fork q15 17 (Tropic.fork q15 14 (Tropic.fork q15 12
                      (fun h => q29) (Tropic.fork q15 13 (fun h => q30) fun h => Scale.R.val r)) (Tropic.fork q15 15 (fun h => q31) (Tropic.fork q15 16 (fun h => q24 ^ 2) fun h => q32))) (Tropic.fork q15 20 (Tropic.fork q15 18 (fun h => 2)
                      (Tropic.fork q15 19 (fun h => q33) fun h => q34)) (Tropic.fork q15 22 (Tropic.fork q15 21 (fun h => q35) fun h => q36) (Tropic.fork q15 23 (fun h => q37) fun h => q8)))) } : (Tropic.Basis q15)) :) (Tropic.Pack.plus
                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4053 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4053 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4053 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 4053 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4053 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4053 3))))))) 4053 rfl rfl
                    have q53 := Tropic.Mag.forceOut _ _ _ _ _ _ q49 _ _ q50 q51 q21 _ q48 q52
                    have q54 := @Iff.mp _ (¬Tropic.Cmp q15 q23 q16 q20) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                    have q56 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q15 _ q40 q23 _ q38 (@Tropic.Mag.rightMark q15 q40 q39 q23 (@Tropic.Mag.rootMark q15 q40))) _ (@Tropic.Mag.weak q15 _ q40 q39 q23 _ q50 _ _ q38
                      (Tropic.Step.cost_lb q15 q23) q46 (@Tropic.Mag.leftMark q15 q40 q39 q23 (@Tropic.Mag.rootMark q15 q40)))
                    have q57 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 _ q40 _ (@Tropic.Mag.ofOne q15 _ _ q49)) _ q56
                    have q58 := Tropic.Mag.forceOut _ _ _ _ _ _ q49 _ _ q50 q51 q21 _ q57 q52
                    have q61 := fun (q59 : Tropic.Good q15 false false q22) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q59)
                    have q62 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q15 q40)
                    have q69 := fun (q55 : Tropic.Cmp q15 q39 q22 q20) => have q63 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q15 _ 0 q22 4053 rfl rfl) _ _ q49 q55 q61 q62 :); have q64 := (Tropic.Mag.plus _ _ _ _
                      (@Tropic.Mag.ofUnit q15 _ q40 _ (@Tropic.Mag.negUnit q15 _ _ (@Tropic.Mag.ofOne q15 _ _ q49))) _ q63 :); have q65 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q15 _ 0 q22 4053 rfl rfl) _ q64
                      (@Tropic.checked q15 _ _ 4053 rfl rfl) :); have q66 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q15 _ 5 q16 4053 rfl rfl) _ _ q49 (@And.right _ _ (@SlackS_cmp _)) q19 q65 :);
                      have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ q49 _ _ (@Tropic.spot_intro q15 _ 5 q16 4053 rfl rfl) q54 q21 _ q66 (@Tropic.checked q15 _ _ 4053 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q58 q67) :)
                    have q70 := Tropic.Step.cmp_link _ q39 _ _ (Tropic.Step.cost_ub _ _ q69) q61
                    have q71 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q15 q41)
                    have q72 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q15 _ 2 _ 4053 rfl rfl) _ _ q49 (root_le h) q70 q71
                    have q73 := Tropic.Mag.plus _ _ _ _ q72 _ (@Tropic.Mag.weak q15 _ q41 q39 q22 _ (@Tropic.spot_intro q15 _ 0 q22 4053 rfl rfl) _ _ (@Tropic.spot_intro q15 _ 2 _ 4053 rfl rfl) (Tropic.Step.cost_ub _ _ q69) q61
                      (Tropic.Mag.leftMark _ _ _ _ q42))
                    have q74 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 _ q41 _ (@Tropic.Mag.negUnit q15 _ _ (@Tropic.Mag.ofOne q15 _ _ q49))) _ q73
                    have q75 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q15 _ 0 q22 4053 rfl rfl) _ q74 (@Tropic.checked q15 _ _ 4053 rfl rfl)
                    have q76 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q15 _ 5 q16 4053 rfl rfl) _ _ q49 (@And.right _ _ (@SlackS_cmp _)) q19 q75
                    have q77 := Tropic.Mag.forceOut _ _ _ _ _ _ q49 _ _ (@Tropic.spot_intro q15 _ 5 q16 4053 rfl rfl) q54 q21 _ q76 (@Tropic.checked q15 _ _ 4053 rfl rfl)
                    have q81 := fun (q79 : Tropic.Good q15 false false (Scale.R.val r)) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val r)) (¬Tropic.Good q15 true true (Scale.R.val r)) (Tropic.Op.ltNot q15 q17
                      (Scale.R.val r)) (Iff.mp (@RTrop.lt G 0 r) (Charge.pos (charge h))) (Tropic.Step.of_zero q15 (Scale.R.val r) true q79)
                    have q84 := fun (q82 : ¬Tropic.Good q15 true false (Scale.R.val r)) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val r)) (¬Tropic.Good q15 true true (Scale.R.val r)) (Tropic.Op.ltNot q15 q17
                      (Scale.R.val r)) (Iff.mp (@RTrop.lt G 0 r) (Charge.pos (charge h))) (Tropic.Step.sign_cover _ _ q82)
                    let q85 := Tropic.Op.mul q15 (Scale.R.val r) q3
                    have q86 := Tropic.Step.prod_sign q15 (Scale.R.val r) q3 q85 (@Eq.refl (Hy ℝ) q85) false false (Classical.byContradiction q84) (Cash.NSARules.nat_nonneg cols)
                    have q87 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))
                    have q88 := @Cash.Proof.preB _ (Tropic.X.NF.setup q15) q26 _ _ _ 1 1 q87
                    have q89 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q88 rfl
                    let q90 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q26 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15)))
                    have q91 := Tropic.X.NF.powDouble _ q90 1 _ _ (@Tropic.X.NF.powFirst q15 _) q89
                    have q92 := @Cash.Proof.preB _ (Tropic.X.NF.setup q15) q26 _ _ _ 2 1 q87
                    have q93 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q92 rfl
                    have q94 := Tropic.X.NF.powStep q15 q90 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q26 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))))
                      (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q26 (nat_lit 3) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15)))) q91 q93
                    have q95 := @Cash.Proof.preB _ (Tropic.X.NF.setup q15) q26 _ _ _ 3 3 q87
                    have q96 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q95 rfl
                    have q97 := @Cash.Proof.preB _ (Tropic.X.NF.setup q15) q26 _ _ _ 6 6 q87
                    have q98 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q97 rfl
                    have q99 := Tropic.X.NF.powDouble _ q90 6 _ _ (Tropic.X.NF.powDouble _ q90 3 _ _ q94 q96) q98
                    have q100 := @Cash.Proof.preB _ (Tropic.X.NF.setup q15) q26 _ _ _ 12 12 q87
                    have q101 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q100 rfl
                    have q102 := @Cash.Proof.preB _ (Tropic.X.NF.setup q15) q26 _ _ _ 24 1 q87
                    have q103 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q102 rfl
                    let q104 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q26 (nat_lit 24) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15)))
                    let q105 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q26 (nat_lit 25) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15)))
                    have q106 := Tropic.X.NF.powStep q15 q90 24 q104 q105 (Tropic.X.NF.powDouble _ q90 12 _ _ q99 q101) q103
                    have q107 := @Cash.Proof.preB _ (Tropic.X.NF.setup q15) q26 _ _ _ 25 25 q87
                    have q108 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q107 rfl
                    have q109 := @Cash.Proof.preB _ (Tropic.X.NF.setup q15) q26 _ _ _ 50 50 q87
                    have q110 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q109 rfl
                    have q111 := Tropic.X.NF.powDouble _ q90 50 _ _ (Tropic.X.NF.powDouble _ q90 25 _ _ q106 q108) q110
                    let q112 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q26 (nat_lit 100) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))
                    let q113 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q112
                    have q114 := Tropic.X.NF.powEnd q15 q26 q28 100 q90 q113 rfl (Tropic.X.NF.atom q15 q26) q111
                    have q119 := fun (q117 : Tropic.Good q15 false false q27) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q117)
                    have q124 := Tropic.spot_intro q15 (({ base := 4053, env := Tropic.fork q15 11 (Tropic.fork q15 5 (Tropic.fork q15 2 (Tropic.fork q15 0 (fun h => q22) (Tropic.fork q15 1 (fun h => q20) fun h => Scale.v root))
                                                             (Tropic.fork q15 3 (fun h => q23) (Tropic.fork q15 4 (fun h => Tropic.Step.cost q15 q23) fun h => q16))) (Tropic.fork q15 8 (Tropic.fork q15 6 (fun h => q25) (Tropic.fork q15 7
                                                             (fun h => q27) fun h => q26)) (Tropic.fork q15 9 (fun h => q28) (Tropic.fork q15 10 (fun h => q3) fun h => q24)))) (Tropic.fork q15 17 (Tropic.fork q15 14 (Tropic.fork q15 12
                      (fun h => q29) (Tropic.fork q15 13 (fun h => q30) fun h => Scale.R.val r)) (Tropic.fork q15 15 (fun h => q31) (Tropic.fork q15 16 (fun h => q24 ^ 2) fun h => q32))) (Tropic.fork q15 20 (Tropic.fork q15 18 (fun h => 2)
                      (Tropic.fork q15 19 (fun h => q33) fun h => q34)) (Tropic.fork q15 22 (Tropic.fork q15 21 (fun h => q35) fun h => q36) (Tropic.fork q15 23 (fun h => q37) fun h => q8)))) } : (Tropic.Basis q15)) :) 0 q22 4053 rfl rfl
                    have q125 := Tropic.spot_intro q15 (({ base := 4053, env := Tropic.fork q15 11 (Tropic.fork q15 5 (Tropic.fork q15 2 (Tropic.fork q15 0 (fun h => q22) (Tropic.fork q15 1 (fun h => q20) fun h => Scale.v root))
                                                             (Tropic.fork q15 3 (fun h => q23) (Tropic.fork q15 4 (fun h => Tropic.Step.cost q15 q23) fun h => q16))) (Tropic.fork q15 8 (Tropic.fork q15 6 (fun h => q25) (Tropic.fork q15 7
                                                             (fun h => q27) fun h => q26)) (Tropic.fork q15 9 (fun h => q28) (Tropic.fork q15 10 (fun h => q3) fun h => q24)))) (Tropic.fork q15 17 (Tropic.fork q15 14 (Tropic.fork q15 12
                      (fun h => q29) (Tropic.fork q15 13 (fun h => q30) fun h => Scale.R.val r)) (Tropic.fork q15 15 (fun h => q31) (Tropic.fork q15 16 (fun h => q24 ^ 2) fun h => q32))) (Tropic.fork q15 20 (Tropic.fork q15 18 (fun h => 2)
                      (Tropic.fork q15 19 (fun h => q33) fun h => q34)) (Tropic.fork q15 22 (Tropic.fork q15 21 (fun h => q35) fun h => q36) (Tropic.fork q15 23 (fun h => q37) fun h => q8)))) } : (Tropic.Basis q15)) :) 2
                      (Scale.v root) 4053 rfl rfl
                    have q126 := Tropic.Mag.weak _ _ _ q39 _ _ q124 _ _ q125 (Tropic.Step.cost_ub _ _ q69) q61 q62
                    have q132 := fun (q116 : Tropic.Cmp q15 q39 q27 q20) => have q120 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q15 _ 7 q27 4053 rfl rfl) _ _ q49 q116 q119 q62 :); have q121 := (Tropic.Mag.plus _ _ _ _
                      (@Tropic.Mag.ofUnit q15 _ q40 _ (@Tropic.Mag.negUnit q15 _ _ (@Tropic.Mag.ofOne q15 _ _ q49))) _ q120 :); have q122 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q15 _ 7 q27 4053 rfl rfl) _ q121
                      (@Tropic.checked q15 _ _ 4053 rfl rfl) :); have q123 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q15 _ 2 _ 4053 rfl rfl) _ _ q49 (@And.left _ _ root_cmp) q70 q122 :); have q127 := (Tropic.Mag.plus _ _ _ _
                      (@Tropic.Mag.ofUnit q15 _ q40 _ (@Tropic.Mag.negUnit q15 _ _ (@Tropic.Mag.ofOne q15 _ _ q49))) _ (Tropic.Mag.plus _ _ _ _ q126 _ q123) :); have q128 := (Tropic.Mag.forceMark _ _ _ _ _
                      (@Tropic.spot_intro q15 _ 0 q22 4053 rfl rfl) _ q127 (@Tropic.checked q15 _ _ 4053 rfl rfl) :); have q129 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q15 _ 5 q16 4053 rfl rfl) _ _ q49 (@And.right _ _
                      (@SlackS_cmp _)) q19 q128 :); have q130 := (Tropic.Mag.forceOut _ _ _ _ _ _ q49 _ _ (@Tropic.spot_intro q15 _ 5 q16 4053 rfl rfl) q54 q21 _ q129 (@Tropic.checked q15 _ _ 4053 rfl rfl) :);
                      (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q58 q130) :)
                    have q133 := Tropic.spot_intro q15 (({ base := 4053, env := Tropic.fork q15 11 (Tropic.fork q15 5 (Tropic.fork q15 2 (Tropic.fork q15 0 (fun h => q22) (Tropic.fork q15 1 (fun h => q20) fun h => Scale.v root))
                                                             (Tropic.fork q15 3 (fun h => q23) (Tropic.fork q15 4 (fun h => Tropic.Step.cost q15 q23) fun h => q16))) (Tropic.fork q15 8 (Tropic.fork q15 6 (fun h => q25) (Tropic.fork q15 7
                                                             (fun h => q27) fun h => q26)) (Tropic.fork q15 9 (fun h => q28) (Tropic.fork q15 10 (fun h => q3) fun h => q24)))) (Tropic.fork q15 17 (Tropic.fork q15 14 (Tropic.fork q15 12
                      (fun h => q29) (Tropic.fork q15 13 (fun h => q30) fun h => Scale.R.val r)) (Tropic.fork q15 15 (fun h => q31) (Tropic.fork q15 16 (fun h => q24 ^ 2) fun h => q32))) (Tropic.fork q15 20 (Tropic.fork q15 18 (fun h => 2)
                      (Tropic.fork q15 19 (fun h => q33) fun h => q34)) (Tropic.fork q15 22 (Tropic.fork q15 21 (fun h => q35) fun h => q36) (Tropic.fork q15 23 (fun h => q37) fun h => q8)))) } : (Tropic.Basis q15)) :) 7 q27 4053 rfl rfl
                    have q134 := Tropic.spot_intro q15 (({ base := 4053, env := Tropic.fork q15 11 (Tropic.fork q15 5 (Tropic.fork q15 2 (Tropic.fork q15 0 (fun h => q22) (Tropic.fork q15 1 (fun h => q20) fun h => Scale.v root))
                                                             (Tropic.fork q15 3 (fun h => q23) (Tropic.fork q15 4 (fun h => Tropic.Step.cost q15 q23) fun h => q16))) (Tropic.fork q15 8 (Tropic.fork q15 6 (fun h => q25) (Tropic.fork q15 7
                                                             (fun h => q27) fun h => q26)) (Tropic.fork q15 9 (fun h => q28) (Tropic.fork q15 10 (fun h => q3) fun h => q24)))) (Tropic.fork q15 17 (Tropic.fork q15 14 (Tropic.fork q15 12
                      (fun h => q29) (Tropic.fork q15 13 (fun h => q30) fun h => Scale.R.val r)) (Tropic.fork q15 15 (fun h => q31) (Tropic.fork q15 16 (fun h => q24 ^ 2) fun h => q32))) (Tropic.fork q15 20 (Tropic.fork q15 18 (fun h => 2)
                      (Tropic.fork q15 19 (fun h => q33) fun h => q34)) (Tropic.fork q15 22 (Tropic.fork q15 21 (fun h => q35) fun h => q36) (Tropic.fork q15 23 (fun h => q37) fun h => q8)))) } : (Tropic.Basis q15)) :) 8 q26 4053 rfl rfl
                    have q135 := Tropic.Mag.weak _ _ _ q39 _ _ q133 _ _ q134 (Tropic.Step.cost_ub _ _ q132) q119 (Tropic.Mag.leftMark _ _ _ _ q42)
                    have q136 := Tropic.Mag.plus _ _ _ _ q135 _ (@Tropic.Mag.weak q15 _ q41 _ q26 _ q134 q20 _ q49 (@And.right _ _ root_cmp) (@Tropic.Step.cmp_link q15 q39 q27 q26 (Tropic.Step.cost_ub _ _ q132) q119) q75)
                    have q137 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 _ q41 _ (@Tropic.Mag.negUnit q15 _ _ (@Tropic.Mag.ofOne q15 _ _ q49))) _ q136
                    have q138 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q15 _ 7 q27 4053 rfl rfl) _ q137 (@Tropic.checked q15 _ _ 4053 rfl rfl)
                    have q139 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q133 q138) 100
                    have q140 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 _ q41 _ (@Tropic.Mag.ofOne q15 _ _ q49)) _ q139
                    have q147 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) q112 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q148 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) q112 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q149 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                      (Tropic.X.NF.setup q15))))
                    have q150 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q148 q149
                    have q151 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q3 q28) (Tropic.X.NF.atom q15 q3) q114 q150
                    have q152 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q15 q3 q28) cols_cast)
                    have q153 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q154 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q15))
                    have q155 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q148 q153 q154
                    have q156 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q3 _ _ _ q151 q152) q155
                    have q157 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                      (Tropic.X.NF.setup q15))))
                    have q158 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q148 q157
                    have q160 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q164 := fun (q78 : ¬Tropic.Cmp q15 (Scale.v G) q3 q20) => have q145 := (fun (q115 : Tropic.Cmp q15 q39 q3 q28) => have q141 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 _ q41 _
                      (@Tropic.Mag.ofPow q15 _ q26 _ q134 q28 _ (@Tropic.spot_intro q15 _ 9 q28 4053 rfl rfl) 100 rfl (@Tropic.Step.cmp_link q15 q39 q27 q26 (Tropic.Step.cost_ub _ _ q132) q119))) _ (@Tropic.Mag.weak q15 _ q41 q39 q3 _
                      (@Tropic.spot_intro q15 _ 10 q3 4053 rfl rfl) q28 _ (@Tropic.spot_intro q15 _ 9 q28 4053 rfl rfl) q115 (Tropic.Step.cmp_z _ _ _ _ q78) (Tropic.Mag.leftMark _ _ _ _ q42)) :); have q142 := (Tropic.Mag.plus _ _ _ _
                      (@Tropic.Mag.times q15 _ q41 _ (@Tropic.Mag.weak q15 _ q41 q39 q26 _ q134 q27 _ q133 (@Tropic.Step.cost_lb q15 q26) (@Tropic.Step.cmp_link q15 q39 q27 q26 (Tropic.Step.cost_ub _ _ q132) q119)
                      (Tropic.Mag.leftMark _ _ _ _ q42)) 100) _ q141 :); have q143 := (Tropic.Mag.forceOut _ _ _ _ _ _ q49 _ _ (@Tropic.spot_intro q15 _ 10 q3 4053 rfl rfl) q78 q21 _ (Tropic.Mag.plus _ _ _ _ q140 _ q142)
                      (@Tropic.checked q15 _ _ 4053 rfl rfl) :); have q144 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q53 q77) q143 :); (Tropic.Mag.finish _ _ q144 :) :);
                      have q146 := (Tropic.X.D.small q15 true q3 true q28 q113 q114 q145 :); have q159 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q146 q147) q156 q158 :); have q161 := (Tropic.X.D.doneNeg _ _ _ _ _ q159
                      (Tropic.X.NF.atom q15 q3) q160 :); have q162 := (Tropic.Step.prod_sign _ _ _ q85 rfl _ _ (Classical.byContradiction q84) q161 :);
                      (Tropic.Step.prod_nz q15 (Scale.R.val r) q3 q85 (@Eq.refl (Hy ℝ) q85) q81 (Tropic.Step.cmp_z _ _ _ _ q78) (Tropic.Step.sign_zero _ _ q86 q162) :)
                    have q165 := Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q164)
                    have q166 := @Iff.mp _ (¬Tropic.Cmp q15 (Scale.v G) q20 q25) (@Iff.refl _) q165
                    have q173 := Tropic.spot_intro q15 (({ base := 4053, env := Tropic.fork q15 11 (Tropic.fork q15 5 (Tropic.fork q15 2 (Tropic.fork q15 0 (fun h => q22) (Tropic.fork q15 1 (fun h => q20) fun h => Scale.v root))
                                                             (Tropic.fork q15 3 (fun h => q23) (Tropic.fork q15 4 (fun h => Tropic.Step.cost q15 q23) fun h => q16))) (Tropic.fork q15 8 (Tropic.fork q15 6 (fun h => q25) (Tropic.fork q15 7
                                                             (fun h => q27) fun h => q26)) (Tropic.fork q15 9 (fun h => q28) (Tropic.fork q15 10 (fun h => q3) fun h => q24)))) (Tropic.fork q15 17 (Tropic.fork q15 14 (Tropic.fork q15 12
                      (fun h => q29) (Tropic.fork q15 13 (fun h => q30) fun h => Scale.R.val r)) (Tropic.fork q15 15 (fun h => q31) (Tropic.fork q15 16 (fun h => q24 ^ 2) fun h => q32))) (Tropic.fork q15 20 (Tropic.fork q15 18 (fun h => 2)
                      (Tropic.fork q15 19 (fun h => q33) fun h => q34)) (Tropic.fork q15 22 (Tropic.fork q15 21 (fun h => q35) fun h => q36) (Tropic.fork q15 23 (fun h => q37) fun h => q8)))) } : (Tropic.Basis q15)) :) 11 q24 4053 rfl rfl
                    have q174 := Tropic.spot_intro q15 (({ base := 4053, env := Tropic.fork q15 11 (Tropic.fork q15 5 (Tropic.fork q15 2 (Tropic.fork q15 0 (fun h => q22) (Tropic.fork q15 1 (fun h => q20) fun h => Scale.v root))
                                                             (Tropic.fork q15 3 (fun h => q23) (Tropic.fork q15 4 (fun h => Tropic.Step.cost q15 q23) fun h => q16))) (Tropic.fork q15 8 (Tropic.fork q15 6 (fun h => q25) (Tropic.fork q15 7
                                                             (fun h => q27) fun h => q26)) (Tropic.fork q15 9 (fun h => q28) (Tropic.fork q15 10 (fun h => q3) fun h => q24)))) (Tropic.fork q15 17 (Tropic.fork q15 14 (Tropic.fork q15 12
                      (fun h => q29) (Tropic.fork q15 13 (fun h => q30) fun h => Scale.R.val r)) (Tropic.fork q15 15 (fun h => q31) (Tropic.fork q15 16 (fun h => q24 ^ 2) fun h => q32))) (Tropic.fork q15 20 (Tropic.fork q15 18 (fun h => 2)
                      (Tropic.fork q15 19 (fun h => q33) fun h => q34)) (Tropic.fork q15 22 (Tropic.fork q15 21 (fun h => q35) fun h => q36) (Tropic.fork q15 23 (fun h => q37) fun h => q8)))) } : (Tropic.Basis q15)) :) 12 q29 4053 rfl rfl
                    have q178 := Tropic.X.G.upper q15 (XRTrop.residue G) q29 (XRTrop.val G (q4 ^ 8 :)) (@Eq.refl Bool true)
                    let q188 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15)))
                    have q190 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    let q191 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                      (Tropic.X.NF.setup q15)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))))
                    have q192 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q193 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q192 q149
                    have q194 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q3 q24) (Tropic.X.NF.atom q15 q3) (Tropic.X.NF.atom q15 q24) q193
                    have q195 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q192 q153 q154
                    have q197 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                      (Tropic.X.NF.setup q15))))
                    have q198 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q160 q197
                    have q199 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q8 q3) (Tropic.X.NF.atom q15 q8) (Tropic.X.NF.atom q15 q3) q198
                    have q200 := @Iff.mp _ (Tropic.Good q15 true true (Tropic.Op.sub q15 q8 q3)) (Tropic.Op.leSub q15 q8 q3) (mask_cols D)
                    have q201 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q202 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q160 q201 q154
                    have q203 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q8 _ _ _ q199 q200) q202
                    have q204 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                      (Tropic.X.NF.setup q15))))
                    have q205 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q160 q204
                    have q206 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q15) q188 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                      (Tropic.X.NF.setup q15))))
                    have q207 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q205 q206
                    have q208 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q192 q204
                    have q210 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q213 := @Eq.refl (Hy ℝ) (Tropic.Op.mul q15 (Scale.R.val r) q8)
                    have q214 := Tropic.Step.prod_sign q15 (Scale.R.val r) q8 (Tropic.Op.mul q15 (Scale.R.val r) q8) q213 false false (Classical.byContradiction q84) (Cash.NSARules.nat_nonneg (HFinset.card D))
                    have q221 := fun (q169 : ¬Tropic.Cmp q15 (Scale.v G) q8 q20) => have q187 := (fun (q171 : Tropic.Promo q15 true q8 q24) => have q172 := (Tropic.Step.cmp_link _ q39 _ _ (Tropic.Step.promo_cmp _ _ _ _ q171)
                      (Tropic.Step.cmp_z _ _ _ _ q169) :); have q175 := (Tropic.Mag.ofPow _ _ _ _ q173 _ _ q174 _ (@Eq.refl (Hy ℝ) q29) q172 :); have q176 := (Tropic.Mag.ofUnit _ _ q41 _ (Tropic.Mag.negUnit _ _ _ q175) :);
                      have q177 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q15 _ q41 _ (@Tropic.Mag.ofUnit q15 _ q41 _ (@Tropic.Mag.ofOne q15 _ _ q49)) 7) _ q176 :); have q181 := (fun (q179 : Tropic.Good q15 false false q29) =>
                      Tropic.Step.cmp_link _ q39 _ _ (Tropic.Step.promo_cmp _ _ _ _ q171) (Tropic.Step.cmp_z _ _ _ _ q169) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q15 q24 q29 7 (@Eq.refl (Hy ℝ) q29)) q179) :);
                      have q182 := (Tropic.Mag.weak q15 (({ base := 4053, env := Tropic.fork q15 11 (Tropic.fork q15 5 (Tropic.fork q15 2 (Tropic.fork q15 0 (fun h => q22) (Tropic.fork q15 1 (fun h => q20) fun h => Scale.v root))
                                                              (Tropic.fork q15 3 (fun h => q23) (Tropic.fork q15 4 (fun h => Tropic.Step.cost q15 q23) fun h => q16))) (Tropic.fork q15 8 (Tropic.fork q15 6 (fun h => q25) (Tropic.fork q15 7
                                                              (fun h => q27) fun h => q26)) (Tropic.fork q15 9 (fun h => q28) (Tropic.fork q15 10 (fun h => q3) fun h => q24)))) (Tropic.fork q15 17 (Tropic.fork q15 14 (Tropic.fork q15 12
                      (fun h => q29) (Tropic.fork q15 13 (fun h => q30) fun h => Scale.R.val r)) (Tropic.fork q15 15 (fun h => q31) (Tropic.fork q15 16 (fun h => q24 ^ 2) fun h => q32))) (Tropic.fork q15 20 (Tropic.fork q15 18 (fun h => 2)
                      (Tropic.fork q15 19 (fun h => q33) fun h => q34)) (Tropic.fork q15 22 (Tropic.fork q15 21 (fun h => q35) fun h => q36) (Tropic.fork q15 23 (fun h => q37) fun h => q8)))) } : (Tropic.Basis q15)) :) q41 (Scale.v G) q29
                      (Tropic.Pack.spot (Nat.pow 4053 12)) q174 q20 (Tropic.Pack.spot (Nat.pow 4053 1)) q49 q178 q181 q71 :); have q183 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q15 _ q41 _
                      (@Tropic.Mag.strong q15 _ q41 _ q20 _ q49 q8 _ (@Tropic.spot_intro q15 _ 24 q8 4053 rfl rfl) q169 q21) 7) _ (@Tropic.Mag.times q15 _ q41 _ (@Tropic.Mag.weak q15 _ q41 q39 q8 _
                      (@Tropic.spot_intro q15 _ 24 q8 4053 rfl rfl) q24 _ q173 (Tropic.Step.promo_cmp _ _ _ _ q171) (Tropic.Step.cmp_z _ _ _ _ q169) (Tropic.Mag.leftMark _ _ _ _ q42)) 8) :); have q184 := (Tropic.Mag.plus _ _ _ _ q177 _
                      (Tropic.Mag.plus _ _ _ _ q182 _ q183) :); have q185 := (Tropic.Mag.forceOut _ _ _ _ _ _ q49 _ _ (@Tropic.spot_intro q15 _ 24 q8 4053 rfl rfl) q169 q21 _ q184 (@Tropic.checked q15 _ _ 4053 rfl (@Eq.refl Bool true)) :);
                      have q186 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q53 q77) q185 :); (Tropic.Mag.finish _ _ q186 :) :); have q189 := (Tropic.X.D.lack q15 q8 true q24 q188 (Tropic.X.NF.atom q15 q24) q187 :);
                      have q216 := (fun (q170 : ¬Tropic.Promo q15 true q8 q25) => have q196 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q15 q8 true q25 q191 q194 q170) q195 :); have q209 := (Tropic.X.D.plus _ _ _ _ _ _
                      (Tropic.X.D.negate _ _ _ _ _ q189 q190) (Tropic.X.D.plus _ _ _ _ _ _ q196 q203 q207) q208 :); have q211 := (Tropic.X.D.doneNeg _ _ _ _ _ q209 (Tropic.X.NF.atom q15 q8) q210 :); have q212 := (Tropic.Step.prod_sign _ _ _
                      (Tropic.Op.mul q15 (Scale.R.val r) q8) rfl _ _ (Classical.byContradiction q84) q211 :); (Tropic.Step.prod_nz q15 (Scale.R.val r) q8 (Tropic.Op.mul q15 (Scale.R.val r) q8) q213 q81 (Tropic.Step.cmp_z _ _ _ _ q169)
                      (Tropic.Step.sign_zero _ _ q214 q212) :) :); have q217 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q216) :); have q218 := (Tropic.Step.cmp_link _ q39 _ _ q217 (Tropic.Step.cmp_z _ _ _ _ q169) :);
                      have q219 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q15 _ 6 q25 4053 rfl rfl) _ _ q49 q166 q218 _ (@Tropic.Mag.plus q15 _ q41 _ (@Tropic.Mag.strong q15 _ q41 _ q20 _ q49 q8 _
                      (@Tropic.spot_intro q15 _ 24 q8 4053 rfl rfl) q169 q21) _ (@Tropic.Mag.weak q15 _ q41 q39 q8 _ (@Tropic.spot_intro q15 _ 24 q8 4053 rfl rfl) q25 _ (@Tropic.spot_intro q15 _ 6 q25 4053 rfl rfl) q217
                      (Tropic.Step.cmp_z _ _ _ _ q169) (Tropic.Mag.leftMark _ _ _ _ q42))) (@Tropic.checked q15 _ _ 4053 rfl (@Eq.refl Bool true)) :); have q220 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q53 q77) q219 :);
                      (Tropic.Mag.finish _ _ q220 :)
                    have q222 := Tropic.Op.impApp _ _ (@Scale.res_approx G q8) (Classical.byContradiction q221)
                    have q223 := @Iff.mp _ (¬Tropic.Cmp q15 (Scale.v G) q20 q37) (@Iff.refl _) q222
                    have q229 := fun (q227 : Tropic.Good q15 false false q28) => Tropic.Step.cmp_link _ q39 _ _ (Tropic.Step.cost_ub _ _ q132) q119 (@Iff.mp _ _ (Tropic.Step.pow_zero_link q15 q26 q28 99 rfl) q227)
                    let q232 := Tropic.Op.mul q15 q29 q32
                    have q233 := Tropic.Step.prod_sign q15 (q24 ^ 2 :) (Scale.R.val r) q32 rfl false false (@Tropic.Step.square q15 q24 _ (@Tropic.Op.powTwo q15 q24)) (Classical.byContradiction q84)
                    have q234 := Tropic.Step.prod_sign q15 q29 q32 q232 (@Eq.refl (Hy ℝ) q232) false false (Tropic.Step.pow_even q15 q24 q29 4 rfl) q233
                    have q235 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q30 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15)))
                    have q236 := @Cash.Proof.preL _ (Tropic.X.NF.setup q15) (Scale.R.val r) _ _ _ 1 q235
                    have q237 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q236 (@Eq.refl Bool true)
                    have q238 := Tropic.X.NF.mul _ (Scale.R.val r) _ q31 _ _ _ (Tropic.Op.divRow q15 (Scale.R.val r) q29) (Tropic.X.NF.atom q15 (Scale.R.val r)) (Tropic.X.NF.atom q15 q30) q237
                    have q246 := Tropic.spot_intro q15 (({ base := 4053, env := Tropic.fork q15 11 (Tropic.fork q15 5 (Tropic.fork q15 2 (Tropic.fork q15 0 (fun h => q22) (Tropic.fork q15 1 (fun h => q20) fun h => Scale.v root))
                                                             (Tropic.fork q15 3 (fun h => q23) (Tropic.fork q15 4 (fun h => Tropic.Step.cost q15 q23) fun h => q16))) (Tropic.fork q15 8 (Tropic.fork q15 6 (fun h => q25) (Tropic.fork q15 7
                                                             (fun h => q27) fun h => q26)) (Tropic.fork q15 9 (fun h => q28) (Tropic.fork q15 10 (fun h => q3) fun h => q24)))) (Tropic.fork q15 17 (Tropic.fork q15 14 (Tropic.fork q15 12
                      (fun h => q29) (Tropic.fork q15 13 (fun h => q30) fun h => Scale.R.val r)) (Tropic.fork q15 15 (fun h => q31) (Tropic.fork q15 16 (fun h => q24 ^ 2) fun h => q32))) (Tropic.fork q15 20 (Tropic.fork q15 18 (fun h => 2)
                      (Tropic.fork q15 19 (fun h => q33) fun h => q34)) (Tropic.fork q15 22 (Tropic.fork q15 21 (fun h => q35) fun h => q36) (Tropic.fork q15 23 (fun h => q37) fun h => q8)))) } : (Tropic.Basis q15)) :) 14
                      (Scale.R.val r) 4053 rfl rfl
                    have q247 := Tropic.spot_intro q15 (({ base := 4053, env := Tropic.fork q15 11 (Tropic.fork q15 5 (Tropic.fork q15 2 (Tropic.fork q15 0 (fun h => q22) (Tropic.fork q15 1 (fun h => q20) fun h => Scale.v root))
                                                             (Tropic.fork q15 3 (fun h => q23) (Tropic.fork q15 4 (fun h => Tropic.Step.cost q15 q23) fun h => q16))) (Tropic.fork q15 8 (Tropic.fork q15 6 (fun h => q25) (Tropic.fork q15 7
                                                             (fun h => q27) fun h => q26)) (Tropic.fork q15 9 (fun h => q28) (Tropic.fork q15 10 (fun h => q3) fun h => q24)))) (Tropic.fork q15 17 (Tropic.fork q15 14 (Tropic.fork q15 12
                      (fun h => q29) (Tropic.fork q15 13 (fun h => q30) fun h => Scale.R.val r)) (Tropic.fork q15 15 (fun h => q31) (Tropic.fork q15 16 (fun h => q24 ^ 2) fun h => q32))) (Tropic.fork q15 20 (Tropic.fork q15 18 (fun h => 2)
                      (Tropic.fork q15 19 (fun h => q33) fun h => q34)) (Tropic.fork q15 22 (Tropic.fork q15 21 (fun h => q35) fun h => q36) (Tropic.fork q15 23 (fun h => q37) fun h => q8)))) } : (Tropic.Basis q15)) :) 13 q30 4053 rfl rfl
                    have q248 := Tropic.spot_intro q15 (({ base := 4053, env := Tropic.fork q15 11 (Tropic.fork q15 5 (Tropic.fork q15 2 (Tropic.fork q15 0 (fun h => q22) (Tropic.fork q15 1 (fun h => q20) fun h => Scale.v root))
                                                             (Tropic.fork q15 3 (fun h => q23) (Tropic.fork q15 4 (fun h => Tropic.Step.cost q15 q23) fun h => q16))) (Tropic.fork q15 8 (Tropic.fork q15 6 (fun h => q25) (Tropic.fork q15 7
                                                             (fun h => q27) fun h => q26)) (Tropic.fork q15 9 (fun h => q28) (Tropic.fork q15 10 (fun h => q3) fun h => q24)))) (Tropic.fork q15 17 (Tropic.fork q15 14 (Tropic.fork q15 12
                      (fun h => q29) (Tropic.fork q15 13 (fun h => q30) fun h => Scale.R.val r)) (Tropic.fork q15 15 (fun h => q31) (Tropic.fork q15 16 (fun h => q24 ^ 2) fun h => q32))) (Tropic.fork q15 20 (Tropic.fork q15 18 (fun h => 2)
                      (Tropic.fork q15 19 (fun h => q33) fun h => q34)) (Tropic.fork q15 22 (Tropic.fork q15 21 (fun h => q35) fun h => q36) (Tropic.fork q15 23 (fun h => q37) fun h => q8)))) } : (Tropic.Basis q15)) :) 15 q31 4053 rfl rfl
                    have q256 := Tropic.Mag.ofUnit _ _ q40 _ (@Tropic.Mag.negUnit q15 _ _ (@Tropic.Mag.ofPow q15 _ q26 _ q134 q28 _ (@Tropic.spot_intro q15 _ 9 q28 4053 rfl rfl) 100 rfl (@Tropic.Step.cmp_link q15 q39 q27 q26
                      (Tropic.Step.cost_ub _ _ q132) q119)))
                    let q269 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) (Scale.R.val r) (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q30 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15)))
                    have q271 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q15) q269
                    have q272 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 12, 0⟩) (⟨1, 0, 0⟩) (⟨0, 12, 0⟩) q271 rfl
                    have q273 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q87 rfl
                    let q274 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))
                    have q275 := Tropic.X.NF.scale q15 q20 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))) q274 0 2 1 0 rfl (Tropic.Op.castRow q15 2)
                      (Tropic.X.NF.one q15) q273
                    have q276 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q87 rfl
                    have q277 := Tropic.X.NF.powDouble _ q274 1 _ _ (Tropic.X.NF.powFirst q15 q274) q276
                    have q278 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q87 rfl
                    have q279 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) q87 rfl
                    have q280 := Tropic.X.NF.powStep q15 q274 4 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨16, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨32, 0, 0⟩)
                      (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))) (Tropic.X.NF.powDouble _ q274 2 _ _ q277 q278) q279
                    have q281 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (⟨1024, 0, 0⟩) q87 rfl
                    have q282 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1048576, 0, 0⟩) q87 rfl
                    have q283 := Tropic.X.NF.powDouble _ q274 10 _ _ (Tropic.X.NF.powDouble _ q274 5 _ _ q280 q281) q282
                    have q284 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1048576, 0, 0⟩) (⟨1048576, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q87 rfl
                    have q285 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1099511627776, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨1208925819614629174706176, 0, 0⟩) q87 rfl
                    have q286 := Tropic.X.NF.powDouble _ q274 40 _ _ (Tropic.X.NF.powDouble _ q274 20 _ _ q283 q284) q285
                    let q287 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1208925819614629174706176, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))
                    have q288 := Tropic.X.NF.powEnd q15 2 q33 80 q274 q287 rfl q275 q286
                    let q289 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) (Scale.R.val r) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))
                    have q290 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q15) q289
                    have q291 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1208925819614629174706176, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1208925819614629174706176, 0, 0⟩) q290 rfl
                    let q292 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1208925819614629174706176, 0, 0⟩) q289
                    have q293 := Tropic.X.NF.mul q15 q33 (Scale.R.val r) q34 q287 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q289) q292 rfl q288 (Tropic.X.NF.atom q15 (Scale.R.val r)) q291
                    let q294 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q35 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))
                    let q295 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) (Scale.R.val r) (nat_lit 1) q294
                    let q296 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1208925819614629174706176, 0, 0⟩) q295
                    have q297 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q15) q294
                    have q298 := @Cash.Proof.preR _ (Tropic.X.NF.setup q15) (Scale.R.val r) _ _ _ 1 q297
                    have q299 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1208925819614629174706176, 0, 0⟩) (⟨1208925819614629174706176, 0, 0⟩) q298 rfl
                    have q300 := Tropic.X.NF.mul q15 q35 q34 q36 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q294) q292 q296 (@Eq.refl (Hy ℝ) q36) (Tropic.X.NF.atom q15 q35) q293 q299
                    have q301 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q15) q295
                    have q302 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 32, 0⟩) (⟨1208925819614629174706176, 0, 0⟩) (⟨0, 38685626227668133590597632, 0⟩) q301 rfl
                    let q304 := Scale.R.val q6 + Scale.R.val q12
                    let q305 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨12, 0, 0⟩) q269
                    let q306 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨38685626227668133590597632, 0, 0⟩) q295
                    have q307 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨12, 0, 0⟩) (⟨1, 0, 0⟩) (⟨12, 0, 0⟩) q271 rfl
                    have q308 := Tropic.X.NF.scale q15 q31 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 12) (Scale.R.val q5)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15)
                      (⟨1, 0, 0⟩) q269) q305 0 12 11 0 rfl (@Tropic.Op.scaleMul q15 _ q31 _ 1 12 rfl (@Tropic.Op.castRow q15 12)) q238 q307
                    have q309 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨32, 0, 0⟩) (⟨1208925819614629174706176, 0, 0⟩) (⟨38685626227668133590597632, 0, 0⟩) q301 rfl
                    have q310 := Tropic.X.NF.scale q15 q36 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 32) (Scale.R.val q11)) q296 q306 0 32 31 0 rfl
                      (@Tropic.Op.scaleMul q15 _ q36 _ 1 32 rfl (@Tropic.Op.castRow q15 32)) q300 q309
                    have q311 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q15) q305 q306
                    have q312 := Tropic.X.NF.add q15 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 12) (Scale.R.val q5)) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ))
                      (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 32) (Scale.R.val q11)) q304 q305 q306 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q15) q306 q305) (@Eq.refl (Hy ℝ) q304) q308 q310 q311
                    have q313 := @Cash.Proof.preB _ (Tropic.X.NF.setup q15) q24 _ _ _ 1 1 q87
                    have q314 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q313 rfl
                    have q315 := Tropic.X.NF.mul q15 q24 q24 (q24 ^ 2 :) q188 q188 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q24 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ)
                      (Tropic.X.NF.setup q15)))) (Tropic.Op.powTwo q15 q24) (Tropic.X.NF.atom q15 q24) (Tropic.X.NF.atom q15 q24) q314
                    have q316 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q24 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15)))
                    have q317 := @Cash.Proof.preR _ (Tropic.X.NF.setup q15) (Scale.R.val r) _ _ _ 1 q316
                    have q318 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q317 (@Eq.refl Bool true)
                    have q319 := Tropic.X.NF.mul q15 (q24 ^ 2 :) (Scale.R.val r) q32 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q24 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ)
                      (Tropic.X.NF.setup q15)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q289) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) (Scale.R.val r)
                      (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q24 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))))) (@Eq.refl (Hy ℝ) q32) q315 (Tropic.X.NF.atom q15 (Scale.R.val r)) q318
                    have q320 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) (Scale.R.val r) (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q24 (nat_lit 2) (@Cash.Proof.eps
                      (Hy ℝ) (Tropic.X.NF.setup q15)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q321 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q15) q306 q305)
                    have q322 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q320 q321
                    have q323 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q304 q32) q312 q319 q322
                    have q328 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) q295 (⟨0, 38685626227668133590597632, 0⟩) (⟨38685626227668133590597632, 0, 0⟩) rfl
                    have q329 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q15) q305
                    have q330 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q328 q329
                    have q331 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) (Scale.R.val r) (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
                      (Tropic.X.NF.setup q15) q24 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))))) q305
                    have q332 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q330 q331
                    have q333 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) q269 (⟨0, 12, 0⟩) (⟨12, 0, 0⟩) rfl
                    have q334 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) (Scale.R.val r) (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
                      (Tropic.X.NF.setup q15) q24 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15)))))
                    have q335 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q333 q334
                    have q342 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q15 _ q40 _ (@Tropic.Mag.negUnit q15 _ _ (@Tropic.Mag.ofOne q15 _ _ q49))) 80
                    have q344 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q87 rfl
                    have q348 := fun (q343 : ¬Tropic.Cmp q15 q39 q20 2) => have q345 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q275 q343) q344 :); have q346 := (Tropic.X.D.donePos _ _ _ _ q345
                      (Tropic.X.NF.one q15) :); (Tropic.Step.cmp_link q15 (Scale.v root) q16 q20 (@And.right _ _ (@SlackS_cmp _)) q19 q346 :)
                    have q349 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q348) q21
                    have q350 := Tropic.spot_intro q15 (({ base := 4053, env := Tropic.fork q15 11 (Tropic.fork q15 5 (Tropic.fork q15 2 (Tropic.fork q15 0 (fun h => q22) (Tropic.fork q15 1 (fun h => q20) fun h => Scale.v root))
                                                             (Tropic.fork q15 3 (fun h => q23) (Tropic.fork q15 4 (fun h => Tropic.Step.cost q15 q23) fun h => q16))) (Tropic.fork q15 8 (Tropic.fork q15 6 (fun h => q25) (Tropic.fork q15 7
                                                             (fun h => q27) fun h => q26)) (Tropic.fork q15 9 (fun h => q28) (Tropic.fork q15 10 (fun h => q3) fun h => q24)))) (Tropic.fork q15 17 (Tropic.fork q15 14 (Tropic.fork q15 12
                      (fun h => q29) (Tropic.fork q15 13 (fun h => q30) fun h => Scale.R.val r)) (Tropic.fork q15 15 (fun h => q31) (Tropic.fork q15 16 (fun h => q24 ^ 2) fun h => q32))) (Tropic.fork q15 20 (Tropic.fork q15 18 (fun h => 2)
                      (Tropic.fork q15 19 (fun h => q33) fun h => q34)) (Tropic.fork q15 22 (Tropic.fork q15 21 (fun h => q35) fun h => q36) (Tropic.fork q15 23 (fun h => q37) fun h => q8)))) } : (Tropic.Basis q15)) :) 18 2 4053 rfl rfl
                    have q351 := Tropic.spot_intro q15 (({ base := 4053, env := Tropic.fork q15 11 (Tropic.fork q15 5 (Tropic.fork q15 2 (Tropic.fork q15 0 (fun h => q22) (Tropic.fork q15 1 (fun h => q20) fun h => Scale.v root))
                                                             (Tropic.fork q15 3 (fun h => q23) (Tropic.fork q15 4 (fun h => Tropic.Step.cost q15 q23) fun h => q16))) (Tropic.fork q15 8 (Tropic.fork q15 6 (fun h => q25) (Tropic.fork q15 7
                                                             (fun h => q27) fun h => q26)) (Tropic.fork q15 9 (fun h => q28) (Tropic.fork q15 10 (fun h => q3) fun h => q24)))) (Tropic.fork q15 17 (Tropic.fork q15 14 (Tropic.fork q15 12
                      (fun h => q29) (Tropic.fork q15 13 (fun h => q30) fun h => Scale.R.val r)) (Tropic.fork q15 15 (fun h => q31) (Tropic.fork q15 16 (fun h => q24 ^ 2) fun h => q32))) (Tropic.fork q15 20 (Tropic.fork q15 18 (fun h => 2)
                      (Tropic.fork q15 19 (fun h => q33) fun h => q34)) (Tropic.fork q15 22 (Tropic.fork q15 21 (fun h => q35) fun h => q36) (Tropic.fork q15 23 (fun h => q37) fun h => q8)))) } : (Tropic.Basis q15)) :) 19 q33 4053 rfl rfl
                    have q352 := Tropic.Mag.ofPow _ _ _ _ q350 _ _ q351 _ (@Eq.refl (Hy ℝ) q33) q349
                    have q355 := fun (q353 : Tropic.Good q15 false false q33) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q348) q21 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q15 _ q33 79 (@Eq.refl (Hy ℝ) q33)) q353)
                    have q356 := Tropic.Step.prod_nz q15 q33 (Scale.R.val r) q34 rfl q355 q81
                    have q357 := Tropic.Mag.ofMul _ _ _ _ q351 _ _ q246 _ _ (@Tropic.spot_intro q15 _ 20 q34 4053 rfl rfl) rfl q356
                    have q358 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q40 _ q352) _ (Tropic.Mag.ofUnit _ _ q40 _ q357)
                    have q360 := Tropic.spot_intro q15 (({ base := 4053, env := Tropic.fork q15 11 (Tropic.fork q15 5 (Tropic.fork q15 2 (Tropic.fork q15 0 (fun h => q22) (Tropic.fork q15 1 (fun h => q20) fun h => Scale.v root))
                                                             (Tropic.fork q15 3 (fun h => q23) (Tropic.fork q15 4 (fun h => Tropic.Step.cost q15 q23) fun h => q16))) (Tropic.fork q15 8 (Tropic.fork q15 6 (fun h => q25) (Tropic.fork q15 7
                                                             (fun h => q27) fun h => q26)) (Tropic.fork q15 9 (fun h => q28) (Tropic.fork q15 10 (fun h => q3) fun h => q24)))) (Tropic.fork q15 17 (Tropic.fork q15 14 (Tropic.fork q15 12
                      (fun h => q29) (Tropic.fork q15 13 (fun h => q30) fun h => Scale.R.val r)) (Tropic.fork q15 15 (fun h => q31) (Tropic.fork q15 16 (fun h => q24 ^ 2) fun h => q32))) (Tropic.fork q15 20 (Tropic.fork q15 18 (fun h => 2)
                      (Tropic.fork q15 19 (fun h => q33) fun h => q34)) (Tropic.fork q15 22 (Tropic.fork q15 21 (fun h => q35) fun h => q36) (Tropic.fork q15 23 (fun h => q37) fun h => q8)))) } : (Tropic.Basis q15)) :) 21 q35 4053 rfl rfl
                    have q361 := Tropic.spot_intro q15 (({ base := 4053, env := Tropic.fork q15 11 (Tropic.fork q15 5 (Tropic.fork q15 2 (Tropic.fork q15 0 (fun h => q22) (Tropic.fork q15 1 (fun h => q20) fun h => Scale.v root))
                                                             (Tropic.fork q15 3 (fun h => q23) (Tropic.fork q15 4 (fun h => Tropic.Step.cost q15 q23) fun h => q16))) (Tropic.fork q15 8 (Tropic.fork q15 6 (fun h => q25) (Tropic.fork q15 7
                                                             (fun h => q27) fun h => q26)) (Tropic.fork q15 9 (fun h => q28) (Tropic.fork q15 10 (fun h => q3) fun h => q24)))) (Tropic.fork q15 17 (Tropic.fork q15 14 (Tropic.fork q15 12
                      (fun h => q29) (Tropic.fork q15 13 (fun h => q30) fun h => Scale.R.val r)) (Tropic.fork q15 15 (fun h => q31) (Tropic.fork q15 16 (fun h => q24 ^ 2) fun h => q32))) (Tropic.fork q15 20 (Tropic.fork q15 18 (fun h => 2)
                      (Tropic.fork q15 19 (fun h => q33) fun h => q34)) (Tropic.fork q15 22 (Tropic.fork q15 21 (fun h => q35) fun h => q36) (Tropic.fork q15 23 (fun h => q37) fun h => q8)))) } : (Tropic.Basis q15)) :) 20 q34 4053 rfl rfl
                    have q362 := Tropic.spot_intro q15 (({ base := 4053, env := Tropic.fork q15 11 (Tropic.fork q15 5 (Tropic.fork q15 2 (Tropic.fork q15 0 (fun h => q22) (Tropic.fork q15 1 (fun h => q20) fun h => Scale.v root))
                                                             (Tropic.fork q15 3 (fun h => q23) (Tropic.fork q15 4 (fun h => Tropic.Step.cost q15 q23) fun h => q16))) (Tropic.fork q15 8 (Tropic.fork q15 6 (fun h => q25) (Tropic.fork q15 7
                                                             (fun h => q27) fun h => q26)) (Tropic.fork q15 9 (fun h => q28) (Tropic.fork q15 10 (fun h => q3) fun h => q24)))) (Tropic.fork q15 17 (Tropic.fork q15 14 (Tropic.fork q15 12
                      (fun h => q29) (Tropic.fork q15 13 (fun h => q30) fun h => Scale.R.val r)) (Tropic.fork q15 15 (fun h => q31) (Tropic.fork q15 16 (fun h => q24 ^ 2) fun h => q32))) (Tropic.fork q15 20 (Tropic.fork q15 18 (fun h => 2)
                      (Tropic.fork q15 19 (fun h => q33) fun h => q34)) (Tropic.fork q15 22 (Tropic.fork q15 21 (fun h => q35) fun h => q36) (Tropic.fork q15 23 (fun h => q37) fun h => q8)))) } : (Tropic.Basis q15)) :) 22 q36 4053 rfl rfl
                    have q366 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q15 _ q40 _ (@Tropic.Mag.scaleLB q15 _ q40 q26 _ q133) 99) _ (@Tropic.Mag.plus q15 _ q40 _ (@Tropic.Mag.times q15 _ q40 _
                      (@Tropic.Mag.weak q15 _ q40 q39 q27 _ q133 q26 _ q134 (Tropic.Step.cost_ub _ _ q132) q119 q62) 100) _ q256)
                    have q371 := fun (q367 : ¬Tropic.Cmp q15 q39 2 q20) => have q368 := (Tropic.X.D.small _ false _ false q20 _ (Tropic.X.NF.one q15) q367 :); have q369 := (Tropic.X.D.donePos _ _ _ _
                      (Tropic.X.D.scale _ _ _ _ _ _ _ _ q368 q273) q275 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q348) q21 q369 :)
                    have q372 := Tropic.Mag.weak _ _ _ _ _ _ q350 _ _ q49 (Classical.byContradiction q371) q349 q62
                    have q391 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q15 _ q41 _ (@Tropic.Mag.negUnit q15 _ _ (@Tropic.Mag.ofOne q15 _ _ q49))) 81
                    have q392 := Tropic.Mag.plus _ _ _ _ q391 _ (@Tropic.Mag.plus q15 _ q41 _ (@Tropic.Mag.ofUnit q15 _ q41 _ q352) _ (@Tropic.Mag.ofUnit q15 _ q41 _ q357))
                    have q394 := Tropic.Mag.ofUnit _ _ q41 _ (@Tropic.Mag.negUnit q15 _ _ (@Tropic.Mag.ofPow q15 _ q26 _ q134 q28 _ (@Tropic.spot_intro q15 _ 9 q28 4053 rfl rfl) 100 rfl (@Tropic.Step.cmp_link q15 q39 q27 q26
                      (Tropic.Step.cost_ub _ _ q132) q119)))
                    have q395 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q15 _ q41 _ q135 200) _ (Tropic.Mag.times _ _ _ _ q394 2)
                    have q396 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q15 _ q41 _ (@Tropic.Mag.scaleLB q15 _ q41 q26 _ q133) 200) _ q395
                    have q404 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q192 q157
                    have q406 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) q294 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q407 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                      (Tropic.X.NF.setup q15))))
                    have q408 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q406 q407
                    have q409 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q8 q35) (Tropic.X.NF.atom q15 q8) (Tropic.X.NF.atom q15 q35) q408
                    have q411 := Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q15 _ q35 _ _ _ q199 q200) q202
                    have q412 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                      (Tropic.X.NF.setup q15))))
                    have q413 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q201 q412
                    have q414 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                      (Tropic.X.NF.setup q15)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q294)
                    have q415 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q413 q414
                    have q416 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q294)
                    have q417 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q160 q416
                    have q420 := Tropic.X.D.good q15 true q34 false (Scale.R.val r) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q289) (Tropic.X.NF.atom q15 (Scale.R.val r)) (Classical.byContradiction q84)
                    have q421 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q420 q291) q293
                    have q432 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q15 q3 q28) cols_cast)
                    have q434 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q15) q188 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q112)
                    have q435 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q15) q188 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q112))
                    have q436 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q434 q160 q435
                    have q438 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q112)
                    have q439 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q192 q438
                    have q446 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 _ q41 _ (@Tropic.Mag.negUnit q15 _ _ (@Tropic.Mag.ofOne q15 _ _ q49))) _ (@Tropic.Mag.times q15 _ q41 _ (@Tropic.Mag.scaleLB q15 _ q41 q26 _ q133) 100)
                    have q450 := fun (q1 : (¬q6 + q12 ≤ q4 ^ 2 * r :)) => have q326 := (fun (q324 : ¬Tropic.Good q15 true false (Tropic.Op.sub q15 q304 q32)) => q1 (@Iff.mpr _ _ (@RTrop.le G _ _) (@Iff.mpr _ _
                      (@Tropic.Op.leSub q15 q304 q32) (@Tropic.Step.sign_cover q15 _ q324))) :); have q327 := (Tropic.X.D.good _ _ q32 _ _ _ q323 (Classical.byContradiction q326) :); have q430 := (fun
                      (q168 : Tropic.Promo q15 true q28 q24) => have q231 := (fun (q226 : Tropic.Good q15 false false q29) => Tropic.Step.cmp_link _ q39 _ _ (Tropic.Step.promo_cmp _ _ _ _ q168) q229 (@Iff.mp _ _
                      (@Tropic.Step.pow_zero_link q15 q24 q29 7 (@Eq.refl (Hy ℝ) q29)) q226) :); have q240 := (Tropic.Mag.ofUnit _ _ q40 _ (@Tropic.Mag.negUnit q15 _ _ (@Tropic.Mag.ofPow q15 _ q24 _ q173 q29 _ q174 8 (@Eq.refl (Hy ℝ) q29)
                      (@Tropic.Step.cmp_link q15 q39 q28 q24 (Tropic.Step.promo_cmp _ _ _ _ q168) q229))) :); have q241 := (Tropic.Mag.ofUnit _ _ q40 _ (@Tropic.Mag.negUnit q15 _ _ (@Tropic.Mag.ofInv q15 _ q29 _ q174 q30 _
                      (@Tropic.spot_intro q15 _ 13 q30 4053 rfl rfl) rfl q231)) :); have q244 := (fun (q242 : Tropic.Good q15 false false q30) => Tropic.Step.cmp_link _ q39 _ _ (Tropic.Step.promo_cmp _ _ _ _ q168) q229 (@Iff.mp _ _
                      (@Tropic.Step.pow_zero_link q15 q24 q29 7 (@Eq.refl (Hy ℝ) q29)) (@Iff.mp _ _ (@Tropic.Step.inv_good q15 q29 q30 rfl _ _) q242)) :); have q245 := (Tropic.Step.prod_nz q15 (Scale.R.val r) q30 q31 (Tropic.Op.divRow q15
                      (Scale.R.val r) q29) q81 q244 :); have q249 := (Tropic.Mag.ofMul _ _ _ _ q246 _ _ q247 _ _ q248 (Tropic.Op.divRow q15 (Scale.R.val r) q29) q245 :); have q250 := (Tropic.Mag.negUnit _ _ _
                      (@Tropic.Mag.ofMul q15 _ q24 _ q173 q24 _ q173 _ _ (@Tropic.spot_intro q15 _ 16 _ 4053 rfl rfl) (@Tropic.Op.powTwo q15 q24) (@Tropic.Step.prod_nz q15 q24 q24 _ (@Tropic.Op.powTwo q15 q24)
                      (@Tropic.Step.cmp_link q15 q39 q28 q24 (Tropic.Step.promo_cmp _ _ _ _ q168) q229) (@Tropic.Step.cmp_link q15 q39 q28 q24 (Tropic.Step.promo_cmp _ _ _ _ q168) q229))) :); have q251 := (Tropic.Mag.ofMul _ _ _ _
                      (@Tropic.spot_intro q15 _ 16 _ 4053 rfl rfl) _ _ q246 _ _ (@Tropic.spot_intro q15 _ 17 q32 4053 rfl rfl) rfl (@Tropic.Step.prod_nz q15 _ _ q32 rfl (@Tropic.Step.prod_nz q15 q24 q24 _ (@Tropic.Op.powTwo q15 q24)
                      (@Tropic.Step.cmp_link q15 q39 q28 q24 (Tropic.Step.promo_cmp _ _ _ _ q168) q229) (@Tropic.Step.cmp_link q15 q39 q28 q24 (Tropic.Step.promo_cmp _ _ _ _ q168) q229)) q81) :); have q252 := (Tropic.Mag.ofUnit _ _ q40 _
                      (Tropic.Mag.negUnit _ _ _ q251) :); have q253 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q40 _ q250) _ q252 :); have q254 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q40 _ q249) _ q253 :);
                      have q255 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q240 _ q241) _ q254 :); have q268 := (fun (q239 : Tropic.Cmp q15 q39 q32 q31) => have q257 := (Tropic.Mag.weak _ _ _ _ _ _
                      (@Tropic.spot_intro q15 _ 17 q32 4053 rfl rfl) _ _ q248 q239 (@Tropic.Step.prod_nz q15 _ _ q32 rfl (@Tropic.Step.prod_nz q15 q24 q24 _ (@Tropic.Op.powTwo q15 q24) (@Tropic.Step.cmp_link q15 q39 q28 q24
                      (Tropic.Step.promo_cmp _ _ _ _ q168) q229) (@Tropic.Step.cmp_link q15 q39 q28 q24 (Tropic.Step.promo_cmp _ _ _ _ q168) q229)) q81) q62 :); have q258 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q15 _ q40 _
                      (@Tropic.Mag.weak q15 _ q40 q39 q28 _ (@Tropic.spot_intro q15 _ 9 q28 4053 rfl rfl) q24 _ q173 (Tropic.Step.promo_cmp _ _ _ _ q168) q229 q62) 10) _ q257 :); have q259 := (Tropic.Mag.plus _ _ _ _
                      (Tropic.Mag.times _ _ _ _ q256 10) _ q258 :); have q260 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q15 _ q40 _ (@Tropic.Mag.times q15 _ q40 _ (@Tropic.Mag.scaleLB q15 _ q40 q26 _ q133) 999) _
                      (@Tropic.Mag.times q15 _ q40 _ (@Tropic.Mag.weak q15 _ q40 q39 q27 _ q133 q26 _ q134 (Tropic.Step.cost_ub _ _ q132) q119 q62) 1000)) _ q259 :); have q261 := (Tropic.Mag.forceMark _ _ _ _ _ q133 _
                      (Tropic.Mag.plus _ _ _ _ q255 _ q260) (@Tropic.checked q15 _ _ 4053 rfl (@Eq.refl Bool true)) :); have q262 := (Tropic.Mag.weak _ _ _ _ _ _ q125 _ _ q49 (@And.left _ _ root_cmp) q70 q261 :);
                      have q263 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 _ q40 _ (@Tropic.Mag.negUnit q15 _ _ (@Tropic.Mag.ofOne q15 _ _ q49))) _ (Tropic.Mag.plus _ _ _ _ q126 _ q262) :);
                      have q264 := (Tropic.Mag.forceMark _ _ _ _ _ q124 _ q263 (@Tropic.checked q15 _ _ 4053 rfl (@Eq.refl Bool true)) :); have q265 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q15 _ 5 q16 4053 rfl rfl) _ _ q49
                      (@And.right _ _ (@SlackS_cmp _)) q19 q264 :); have q266 := (Tropic.Mag.forceOut _ _ _ _ _ _ q49 _ _ (@Tropic.spot_intro q15 _ 5 q16 4053 rfl rfl) q54 q21 _ q265 (@Tropic.checked q15 _ _ 4053 rfl
                      (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q58 q266) :) :); have q270 := (Tropic.X.D.small q15 true q32 true q31 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15)
                      (⟨1, 0, 0⟩) q269) q238 q268 :); have q338 := (Tropic.Step.prod_nz q15 (q24 ^ 2 :) (Scale.R.val r) q32 rfl (@Tropic.Step.prod_nz q15 q24 q24 _ (Tropic.Op.powTwo q15 q24) (@Tropic.Step.cmp_link q15 q39 q28 q24
                      (Tropic.Step.promo_cmp _ _ _ _ q168) q229) (@Tropic.Step.cmp_link q15 q39 q28 q24 (Tropic.Step.promo_cmp _ _ _ _ q168) q229)) q81 :); have q340 := (fun (q225 : ¬Tropic.Promo q15 true q32 q36) =>
                      have q303 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.lack q15 q32 true q36 q296 q300 q225) q302 :); have q336 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q270 q272)
                      (Tropic.X.D.plus _ _ _ _ _ _ q303 q327 q332) q335 :); have q337 := (Tropic.Step.prod_sign q15 q29 q32 q232 (@Eq.refl (Hy ℝ) q232) false true (Tropic.Step.pow_even q15 q24 q29 4 rfl)
                      (Tropic.X.D.doneNeg _ _ _ _ _ q336 q319 q320) :); (Tropic.Step.prod_nz q15 q29 q32 q232 (@Eq.refl (Hy ℝ) q232) q231 q338 (Tropic.Step.sign_zero _ _ q234 q337) :) :); have q359 := (Tropic.Step.promo_cmp _ _ _ _
                      (Classical.byContradiction q340) :); have q363 := (Tropic.Mag.ofMul _ _ _ _ q360 _ _ q361 _ _ q362 (@Eq.refl (Hy ℝ) q36) (Tropic.Step.cmp_link _ q39 _ _ q359 q338) :); have q364 := (Tropic.Mag.plus _ _ _ _
                      (Tropic.Mag.ofUnit _ _ q40 _ q363) _ q253 :); have q365 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q342 _ q358) _ q364 :); have q373 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q372 80) _
                      (@Tropic.Mag.weak q15 _ q40 q39 q28 _ (@Tropic.spot_intro q15 _ 9 q28 4053 rfl rfl) q24 _ q173 (Tropic.Step.promo_cmp _ _ _ _ q168) q229 q62) :); have q376 := (fun (q374 : Tropic.Good q15 false false q35) =>
                      Tropic.Step.cmp_link _ q39 _ _ q359 q338 (Tropic.Step.prod_left q15 q35 q34 q36 rfl q374) :); have q387 := (fun (q341 : Tropic.Cmp q15 q39 q35 q24) =>
                      have q377 := (Tropic.Mag.weak _ _ _ _ _ _ q360 _ _ q173 q341 q376 q62 :); have q378 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q15 _ q40 q39 q32 _ (@Tropic.spot_intro q15 _ 17 q32 4053 (@Eq.refl
                      (Hy ℝ) q32) rfl) q36 _ q362 q359 q338 q62) _ q377 :); have q379 := (Tropic.Mag.plus _ _ _ _ q366 _ (Tropic.Mag.plus _ _ _ _ q373 _ q378) :); have q380 := (Tropic.Mag.forceMark _ _ _ _ _ q133 _
                      (Tropic.Mag.plus _ _ _ _ q365 _ q379) (@Tropic.checked q15 _ _ 4053 rfl (@Eq.refl Bool true)) :); have q381 := (Tropic.Mag.weak _ _ _ _ _ _ q125 _ _ q49 (@And.left _ _ root_cmp) q70 q380 :);
                      have q382 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 _ q40 _ (@Tropic.Mag.negUnit q15 _ _ (@Tropic.Mag.ofOne q15 _ _ q49))) _ (Tropic.Mag.plus _ _ _ _ q126 _ q381) :);
                      have q383 := (Tropic.Mag.forceMark _ _ _ _ _ q124 _ q382 (@Tropic.checked q15 _ _ 4053 rfl (@Eq.refl Bool true)) :); have q384 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q15 _ 5 q16 4053 rfl rfl) _ _ q49
                      (@And.right _ _ (@SlackS_cmp _)) q19 q383 :); have q385 := (Tropic.Mag.forceOut _ _ _ _ _ _ q49 _ _ (@Tropic.spot_intro q15 _ 5 q16 4053 rfl rfl) q54 q21 _ q384 (@Tropic.checked q15 _ _ 4053 rfl
                      (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q58 q385) :) :); have q388 := (Tropic.X.D.small q15 true q35 true q24 q188 (Tropic.X.NF.atom q15 q24) q387 :);
                      have q393 := (Tropic.Mag.plus _ _ _ _ q392 _ (@Tropic.Mag.plus q15 _ q41 _ (@Tropic.Mag.ofUnit q15 _ q41 _ q363) _ (@Tropic.Mag.plus q15 _ q41 _ (@Tropic.Mag.ofUnit q15 _ q41 _ q250) _ (@Tropic.Mag.ofUnit q15 _ q41 _
                      (Tropic.Mag.negUnit _ _ _ q251)))) :); have q397 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q15 _ q41 _ (@Tropic.Mag.weak q15 _ q41 q39 _ _ q350 q20 _ q49 (Classical.byContradiction q371) q349
                      (Tropic.Mag.leftMark _ _ _ _ q42)) 80) _ (@Tropic.Mag.times q15 _ q41 _ (@Tropic.Mag.weak q15 _ q41 q39 q28 _ (@Tropic.spot_intro q15 _ 9 q28 4053 rfl rfl) q24 _ q173 (Tropic.Step.promo_cmp _ _ _ _ q168) q229
                      (Tropic.Mag.leftMark _ _ _ _ q42)) 2) :); have q402 := (fun (q389 : Tropic.Promo q15 true q35 q25) => have q390 := (Tropic.Step.cmp_link _ q39 _ _ (Tropic.Step.promo_cmp _ _ _ _ q389) q376 :);
                      have q398 := (Tropic.Mag.plus _ _ _ _ q397 _ (@Tropic.Mag.plus q15 _ q41 _ (@Tropic.Mag.weak q15 _ q41 q39 q32 _ (@Tropic.spot_intro q15 _ 17 q32 4053 (@Eq.refl (Hy ℝ) q32) rfl) q36 _ q362 q359 q338
                      (Tropic.Mag.leftMark _ _ _ _ q42)) _ (@Tropic.Mag.weak q15 _ q41 q39 q35 _ q360 q25 _ (@Tropic.spot_intro q15 _ 6 q25 4053 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q389) q376 (Tropic.Mag.leftMark _ _ _ _ q42))) :);
                      have q399 := (Tropic.Mag.plus _ _ _ _ q393 _ (Tropic.Mag.plus _ _ _ _ q396 _ q398) :); have q400 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q15 _ 6 q25 4053 rfl rfl) _ _ q49 q166 q390 _ q399
                      (@Tropic.checked q15 _ _ 4053 rfl (@Eq.refl Bool true)) :); have q401 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q53 q77) q400 :); (Tropic.Mag.finish _ _ q401 :) :);
                      have q403 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q194 q402) q195 :); have q405 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q388 q190) q403 q404 :); have q424 := (fun
                      (q224 : ¬Tropic.Promo q15 false q35 q37) => have q410 := (Tropic.X.D.lack q15 q35 false q37 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre
                      (Hy ℝ) (Tropic.X.NF.setup q15) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q294)) q409 q224 :);
                      have q418 := (Tropic.X.D.plus _ _ _ _ _ _ q405 (Tropic.X.D.plus _ _ _ _ _ _ q410 q411 q415) q417 :); have q419 := (Tropic.X.D.doneNeg _ _ _ _ _ q418 (Tropic.X.NF.atom q15 q35) q406 :);
                      have q422 := (Tropic.Step.prod_sign q15 q35 q34 q36 rfl true false q419 q421 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q340) q422 :) :); have q425 := (Tropic.Step.promo_cmp _ _ _ _
                      (Classical.byContradiction q424) :); have q426 := (Tropic.Mag.plus _ _ _ _ q397 _ (@Tropic.Mag.plus q15 _ q41 _ (@Tropic.Mag.weak q15 _ q41 q39 q32 _ (@Tropic.spot_intro q15 _ 17 q32 4053 (@Eq.refl
                      (Hy ℝ) q32) rfl) q36 _ q362 q359 q338 (Tropic.Mag.leftMark _ _ _ _ q42)) _ (@Tropic.Mag.weak q15 _ q41 q39 q35 _ q360 q37 _ (@Tropic.spot_intro q15 _ 23 q37 4053 rfl rfl) q425 q376
                      (Tropic.Mag.leftMark _ _ _ _ q42))) :); have q427 := (Tropic.Mag.plus _ _ _ _ q393 _ (Tropic.Mag.plus _ _ _ _ q396 _ q426) :); have q428 := (Tropic.Mag.forceOut _ _ _ _ _ _
                      (@Tropic.spot_intro q15 _ 23 q37 4053 rfl rfl) _ _ q49 q223 (Tropic.Step.cmp_link _ q39 _ _ q425 q376) _ q427 (@Tropic.checked q15 _ _ 4053 rfl (@Eq.refl Bool true)) :); have q429 := (Tropic.Mag.joinOut _ _ _ _
                      (Tropic.Mag.joinOut _ _ _ _ q53 q77) q428 :); (Tropic.Mag.finish _ _ q429 :) :); have q431 := (Tropic.X.D.lack q15 q28 true q24 q188 (Tropic.X.NF.atom q15 q24) q430 :); have q444 := (fun
                      (q167 : ¬Tropic.Promo q15 true q28 q25) => have q433 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q194 q167) q195 :); have q437 := (Tropic.X.D.plus _ _ _ _ _ _ q433
                      (Tropic.X.D.good _ _ q28 _ _ _ q151 q432) q436 :); have q440 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q431 q190) q437 q439 :); have q441 := (Tropic.Step.sign_zero _ _
                      (Tropic.Step.pow_even q15 q26 q28 50 rfl) (Tropic.X.D.doneNeg _ _ _ _ _ q440 q114 q148) :); have q442 := (@Iff.mp (Tropic.Good q15 false false q28) (Tropic.Good q15 false false q26)
                      (Tropic.Step.pow_zero_link q15 q26 q28 99 rfl) q441 :); (Tropic.Step.cmp_link _ q39 _ _ (Tropic.Step.cost_ub _ _ q132) q119 q442 :) :); have q445 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q444) :);
                      have q447 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q15 _ q41 _ q135 100) _ (@Tropic.Mag.plus q15 _ q41 _ q394 _ (@Tropic.Mag.weak q15 _ q41 q39 q28 _ (@Tropic.spot_intro q15 _ 9 q28 4053 rfl rfl) q25 _
                      (@Tropic.spot_intro q15 _ 6 q25 4053 rfl rfl) q445 q229 (Tropic.Mag.leftMark _ _ _ _ q42))) :); have q448 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q15 _ 6 q25 4053 rfl rfl) _ _ q49 q166
                      (Tropic.Step.cmp_link _ q39 _ _ q445 q229) _ (Tropic.Mag.plus _ _ _ _ q446 _ q447) (@Tropic.checked q15 _ _ 4053 rfl (@Eq.refl Bool true)) :); have q449 := (Tropic.Mag.joinOut _ _ _ _
                      (Tropic.Mag.joinOut _ _ _ _ q53 q77) q448 :); (Tropic.Mag.finish _ _ q449 :)
                    exact Classical.byContradiction q450)

def billAvg (Y : Run V) (i S T) :=
  ravg (fun w => ravg (fun b => ravg (toll Y i S T w b)))

omit h in
theorem legal_billAvg : Legal (@billAvg G κ C) := by unfold billAvg; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => Plot.app
                                                       (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_4) (legal_auto Stream J_4)) (plot_proof fun i => instTestableOfAir Stream)) (plot_proof fun i => instHFiniteArr)) (plot_proof
                                                       fun i => instNonemptyElArr)) (plot_fun fun J_5 r_4 x_5 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_5) (legal_auto Flip J_5)) (plot_proof fun i =>
  instTestableOfAir Flip)) (plot_proof fun i => instHFiniteArr)) (plot_proof fun i => packet_nonempty)) (plot_fun fun J_6 r_5 x_6 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_6) (legal_auto Pair J_6)) (plot_proof
  fun i => testable_prod Size Size)) (plot_proof fun i => instHFiniteProdObj)) (plot_proof fun i => instNonemptyElProdObj)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_toll J_6) (Plot.app
  (Plot.asLegal ‹Plot x› J_6) (Plot.app (legal_ieval_const r J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app
  (legal_ieval_const r_5 J_6) (plot_id J_6))))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app
  (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app
  (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app
  (legal_ieval_const r_5 J_6) (plot_id J_6)))))) (Plot.app (Plot.asLegal ‹Plot x_4› J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))) (Plot.app (Plot.asLegal ‹Plot x_5› J_6) (Plot.app
  (legal_ieval_const r_5 J_6) (plot_id J_6)))) ‹Plot x_6›)))

set_option maxHeartbeats 4000000 in
theorem drift_avg {S T} (s : S ⊆ deck) (t : T ⊆ deck) :
    ravg (fun i => billAvg Y i S T) ≤ r / G.res Current.base ^ 45 := by
  have ly : Legal Y := h.legal
  have u := h.root_le
  have : Breeze G := ⟨u⟩
  have := lift_small G Time
  let d t := weight Y t S T
  have ld : Legal d := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_weight J) (legal_auto V J)) (ly J)) ‹Plot x›) (legal_auto S J)) (legal_auto T J)
  have rp := h.charge.pos
  have start : d 0 ≤ G.res Current.base ^ 4 * r := by
    unfold d weight; (suffices q0 : ∀ (i : NSA.Obj.El Stream), @LE.le (Scale.R G) _ (@ravg G Flip weight._proof_3 weight._proof_4 (fun (b : NSA.Obj.El Flip) => @d2 G κ C V World bill._proof_1 bill._proof_2 (Y 0 i (S ∪ road 0 i b)) (Y 0 i
                        (T ∪ road 0 i b)))) (Scale.res G (hnatCast Current.base) ^ 4 * r) from (by
                         set_option backward.isDefEq.respectTransparency false in
                         have q6 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                         have q7 := @instAirArrOfSmallRoot _ _ instSmallRootTime (@instAirOfSmallRoot _ q6)
                         have q11 := @instHFiniteArr _ _ (instHFiniteHFin rounds) (@instHFiniteFixedOfFinite _ Bool.instFinite)
                         have q25 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                         have q26 := @instAirArrOfSmallRoot _ _ instSmallRootCol (@instAirOfSmallRoot _ q6)
                         have q27 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q25 q26)
                         have q31 := @instNonemptyElProdObj _ _ (@tape_nonempty Col Row) (@tape_nonempty Col Row)
                         have q40 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2)))
                         have q52 := @testable_prod _ _ q27 q27
                         have q54 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El Stream) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Flip q1 :); have q8 := (fun
                           (q5 : NSA.Obj.El q1.obj) => @instTestableOfAir _ q7 :); have q9 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q1) q4) q8 (plot_proof q8) :); have q12 := (plot_proof (fun (q10 : NSA.Obj.El q1.obj) =>
                           q11) :); have q13 := (@Plot.app _ _ _ _ _ _ _ _ q9 (fun (q10 : NSA.Obj.El q1.obj) => q11) q12 :); have q15 := (fun (q14 : NSA.Obj.El q1.obj) => @packet_nonempty (HFin rounds) :);
                           have q16 := (@Plot.app _ _ _ _ _ _ _ _ q13 q15 (plot_proof q15) :); have q51 := (fun (q17 : Probe) (q18 : NSA.Obj.El (Arr q17.obj q1.obj)) (q19 : NSA.Obj.El q17.obj → NSA.Obj.El Flip) (q20 : Plot q19) =>
                           have q21 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q17 :); have q22 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) World q17 :); have q23 := (Plot.app (Plot.app
                           (@legal_d2 G κ C q17) q21) q22 :); have q28 := (fun (q24 : NSA.Obj.El q17.obj) => @testable_prod _ _ q27 q27 :); have q29 := (@Plot.app _ _ _ _ _ _ _ _ q23 q28 (plot_proof q28) :); have q32 := (plot_proof (fun
                           (q30 : NSA.Obj.El q17.obj) => q31) :); have q33 := (@Plot.app _ _ _ _ _ _ _ _ q29 (fun (q30 : NSA.Obj.El q17.obj) => q31) q32 :); have q34 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 0 q17 :);
                           have q35 := (Plot.app (@legal_ieval_const q17.obj q1.obj q18 q17) (plot_id q17) :); have q36 := (Plot.app (Plot.app (ly q17) q34) (Plot.app (Plot.asLegal q3 q17) q35) :); have q39 := (fun
                           (q37 : NSA.Obj.El q17.obj) => @HFinset.instUnionEl._proof_1 Col S (road 0 (q2 (ieval q18 q37)) (q19 q37)) :); have q41 := (@legal_auto _ _ _ q40 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2)
                           (HFinset Col) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Col) S) q17 :); have q42 := (Plot.app (Plot.app (legal_road q17) q34) (Plot.app
                           (Plot.asLegal q3 q17) q35) :); have q43 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.1.2) q41 (Plot.app q42 q20) :); have q44 := (Plot.app q36 (@Transfer.Prog.plot_read _ _ _ _ _ _ q39 q43) :);
                           have q47 := (fun (q45 : NSA.Obj.El q17.obj) => @HFinset.instUnionEl._proof_1 Col T (road 0 (q2 (ieval q18 q45)) (q19 q45)) :); have q48 := (@legal_auto _ _ _ q40 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                           (fun ρ => Finset ρ.2) (HFinset Col) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Col) T) q17 :); have q49 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.1.2) q48
                           (Plot.app q42 q20) :); have q50 := (Plot.app q36 (@Transfer.Prog.plot_read _ _ _ _ _ _ q47 q49) :); (Plot.app (Plot.app q33 q44) q50 :) :); have q53 := (@plot_fun q1 (fun i => NSA.Obj.El Flip) (fun i x =>
                           Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn Flip) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i b => d2 (Y 0 (q2 i) (S ∪ road 0 (q2 i) b))
                           (Y 0 (q2 i) (T ∪ road 0 (q2 i) b))) q51 :); (Plot.app q16 q53 :)
                         have q55 := @packet_nonempty (HFin rounds)
                         have q56 := @legal_fun (NSA.Obj.El Stream) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn Stream) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
                           ravg fun b => d2 (Y 0 i (S ∪ road 0 i b)) (Y 0 i (T ∪ road 0 i b))) q54
                         have q57 := @instHFiniteProdObj _ _ (instHFiniteHFin (short + 1)) (instHFiniteHFin (short + 1))
                         have q58 := @instHFiniteArr _ _ (instHFiniteHFin rounds) q57
                         have q59 := @instNonemptyElProdObj _ _ instNonemptyElSize instNonemptyElSize
                         have q60 := @instNonemptyElArr (HFin rounds) _ q59
                         have q61 := @instAirProdObj _ _ (@instAirOfSmallRoot _ instSmallRootSize) (@instAirOfSmallRoot _ instSmallRootSize)
                         have q62 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ instSmallRootTime q61)
                         have q63 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif Stream)) q62
                         have q64 := @instModMassMeasure Stream G (HDist.unif Stream)
                         have q65 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Stream) ravg (instSummatorRElReval (HDist.measure (HDist.unif Stream))) (fun i => ravg fun b => d2 (Y 0 i (S ∪ road 0 i b)) (Y 0 i
                           (T ∪ road 0 i b))) q56
                         have q66 := @instSupportSupp Stream (HDist.measure (HDist.unif Stream))
                         have q67 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q63 q64 _ q66
                         have q68 := @Scale.instIsStrictOrderedRingR G
                         exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q65 (@Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q63) _ rfl) True.intro q0)); intro w; 
                                         (suffices q0 : ∀ (i : NSA.Obj.El Flip), @LE.le (Scale.R G) _ (@d2 G κ C V World bill._proof_1 bill._proof_2 (Y 0 w (S ∪ road 0 w i)) (Y 0 w (T ∪ road 0 w i))) (Scale.res G
                                            (hnatCast Current.base) ^ 4 * r) from (by
                                             set_option backward.isDefEq.respectTransparency false in
                                             have q7 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                                             have q8 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                                             have q9 := @instAirArrOfSmallRoot _ _ instSmallRootCol (@instAirOfSmallRoot _ q8)
                                             have q10 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q7 q9)
                                             have q14 := @instNonemptyElProdObj _ _ (@tape_nonempty Col Row) (@tape_nonempty Col Row)
                                             have q22 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2)))
                                             have q33 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El Flip) (q3 : Plot q2) => have q4 := (Plot.app (@legal_d2 G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :);
                                               have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) World q1 :); have q11 := (fun (q6 : NSA.Obj.El q1.obj) => @testable_prod _ _ q10 q10 :);
                                               have q12 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q4 q5) q11 (plot_proof q11) :); have q15 := (plot_proof (fun (q13 : NSA.Obj.El q1.obj) => q14) :); have q16 := (@Plot.app _ _ _ _ _ _ _ _ q12
                                               (fun (q13 : NSA.Obj.El q1.obj) => q14) q15 :); have q17 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 0 q1 :); have q18 := (@legal_auto _ _ _ (NSA.instAllLegalEl Stream) w q1 :);
                                               have q21 := (fun (q19 : NSA.Obj.El q1.obj) => @HFinset.instUnionEl._proof_1 Col S (road 0 w (q2 q19)) :); have q23 := (@legal_auto _ _ _ q22 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                                               (fun ρ => Finset ρ.2) (HFinset Col) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Col) S) q1 :); have q24 := (Plot.app (Plot.app (Plot.app
                                               (legal_road q1) q17) q18) q3 :); have q25 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.1.2) q23 q24 :); have q26 := (Plot.app (Plot.app (Plot.app (ly q1) q17) q18)
                                               (@Transfer.Prog.plot_read _ _ _ _ _ _ q21 q25) :); have q29 := (fun (q27 : NSA.Obj.El q1.obj) => @HFinset.instUnionEl._proof_1 Col T (road 0 w (q2 q27)) :); have q30 := (@legal_auto _ _ _ q22
                                               (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Col) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Col) T) q1 :);
                                               have q31 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.1.2) q30 q24 :); have q32 := (Plot.app (Plot.app (Plot.app (ly q1) q17) q18) (@Transfer.Prog.plot_read _ _ _ _ _ _ q29 q31) :);
                                               (Plot.app (Plot.app q16 q26) q32 :)
                                             have q34 := @testable_prod _ _ q10 q10
                                             have q35 := @legal_fun (NSA.Obj.El Flip) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn Flip) (fun x =>
                                               Scale.instLawRWitnessInternalSpaceDyn G) (fun i => d2 (Y 0 w (S ∪ road 0 w i)) (Y 0 w (T ∪ road 0 w i))) q33
                                             have q36 := @instHFiniteArr _ _ (instHFiniteHFin rounds) (@instHFiniteFixedOfFinite _ Bool.instFinite)
                                             have q37 := @packet_nonempty (HFin rounds)
                                             have q38 := @instAirArrOfSmallRoot _ _ instSmallRootTime (@instAirOfSmallRoot _ q8)
                                             have q39 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif Flip)) (@instTestableOfAir _ q38)
                                             have q40 := @instModMassMeasure Flip G (HDist.unif Flip)
                                             have q41 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Flip) ravg (instSummatorRElReval (HDist.measure (HDist.unif Flip))) (fun i => d2 (Y 0 w (S ∪ road 0 w i)) (Y 0 w
                                               (T ∪ road 0 w i))) q35
                                             have q42 := @instSupportSupp Flip (HDist.measure (HDist.unif Flip))
                                             have q43 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q39 q40 _ q42
                                             have q44 := @Scale.instIsStrictOrderedRingR G
                                             exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q41 (@Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q39) _ rfl) True.intro q0)); intro b
    apply (h.pair_from (by (suffices q0 : ∀ (capture : ℕ), 0 ≤ capture from (by
                               set_option backward.isDefEq.respectTransparency false in
                               have q11 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q9 := (fun
                                 (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 rounds q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ rounds _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                 ρ.1.2 ≤ ρ.2) _ _ q5 :); have q8 := (Transfer.finish _ _ q6 (fun (q7 : ShelfModel.Sample) => q0 (q2 q7)) :); (Transfer.doneBase q1 _ q8 :) :);
                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q9 :)
                               exact Transfer.doneClose _ _ q11); intro capture); omega) w _ _ _ s t).trans
    unfold dust cap; rw [deck_card]; (set_option backward.isDefEq.respectTransparency false in
                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 10)
                                      let q3 : (Hy ℝ) := hnatCast cols
                                      let q4 := Scale.res G q3
                                      let q5 := q4 ^ 8
                                      let q6 := 12 * (r / q5)
                                      have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
                                      let q8 : (Hy ℝ) := hnatCast short
                                      have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                      let q10 : (Scale.R G) := 2 ^ 80
                                      let q11 := Scale.res G q8 * (q10 * r)
                                      let q12 := 32 * q11
                                      let q13 := q6 + q12
                                      let q14 : (Hy ℝ) := hnatCast Current.base
                                      let q15 := Scale.res G q14
                                      have q17 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q18 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q17 }
                                      let q19 := Tropic.Step.one q18
                                      let q21 := Scale.R.val q4
                                      let q22 := q3 - q21
                                      let q27 := Scale.R.val q15
                                      let q28 := q14 - q27
                                      let q30 := Slack 700000000
                                      let q31 := Tropic.Step.cost q18 (Scale.v root)
                                      let q32 := Tropic.Step.cost q18 q14
                                      let q33 := q14 ^ 100
                                      let q34 := q14 ^ 3
                                      let q35 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 32) (Scale.R.val q11)
                                      let q36 := Scale.R.val (Scale.res G q8)
                                      let q37 := q36 * Scale.R.val (q10 * r)
                                      let q38 := Scale.R.val r / Scale.R.val q5
                                      let q39 := Scale.R.val q6 + Scale.R.val q12
                                      let q40 := Scale.R.val (q15 ^ 4) * Scale.R.val r
                                      let q41 := q21 ^ 8
                                      let q42 := Tropic.Op.inv q18 q41
                                      let q43 := q27 ^ 4
                                      let q44 := @HPow.hPow (NSA.Obj.El (fixed ℝ)) ℕ (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) 80
                                      let q45 := Scale.R.val q10 * Scale.R.val r
                                      let q46 := q8 - q36
                                      let q47 := @Scale.R.val G 0
                                      let q48 := q47 - Scale.R.val r
                                      let q49 := Tropic.Step.zero q18
                                      let q50 := @Tropic.Basis.mk q18 (nat_lit 4887) (@Tropic.fork q18 (nat_lit 17) (Tropic.fork q18 8 (Tropic.fork q18 3 (Tropic.fork q18 1 (Tropic.fork q18 0 (fun h => q31) fun h => q19) (Tropic.fork q18 2
                                        (fun h => Scale.v root) fun h => q32)) (Tropic.fork q18 5 (Tropic.fork q18 4 (fun h => q14) fun h => q3) (Tropic.fork q18 6 (fun h => q33) (Tropic.fork q18 7 (fun h => q30) fun h =>
                                        Tropic.Step.cost q18 q30)))) (Tropic.fork q18 12 (Tropic.fork q18 10 (Tropic.fork q18 9 (fun h => Tropic.Op.sub q18 q14 q30) fun h => q22) (Tropic.fork q18 11 (fun h => q21) fun h =>
                                        Tropic.Op.sub q18 q3 q33)) (Tropic.fork q18 14 (Tropic.fork q18 13 (fun h => Tropic.Op.sub q18 q8 q34) fun h => q34) (Tropic.fork q18 15 (fun h => q8) (Tropic.fork q18 16 (fun h => q35) fun h =>
                                        q37))))) (@Tropic.fork q18 (nat_lit 26) (@Tropic.fork q18 (nat_lit 21) (@Tropic.fork q18 (nat_lit 19) (@Tropic.fork q18 (nat_lit 18) (fun (x64 : ℕ) => @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
                                        (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 12) (Scale.R.val (r / q5))) (fun h => q38)) (Tropic.fork q18 20 (fun h => q39) fun h => Tropic.Op.sub q18 q39 q40)) (Tropic.fork q18 23
                                        (Tropic.fork q18 22 (fun h => q40) fun h => q41) (Tropic.fork q18 24 (fun h => q42) (Tropic.fork q18 25 (fun h => Scale.R.val r) fun h => q27)))) (Tropic.fork q18 30 (Tropic.fork q18 28
                                        (Tropic.fork q18 27 (fun h => q43) fun h => 2) (Tropic.fork q18 29 (fun h => q44) fun h => q45)) (Tropic.fork q18 32 (Tropic.fork q18 31 (fun h => q36) fun h => q46) (Tropic.fork q18 33 (fun h => q48)
                                        (Tropic.fork q18 34 (fun h => q49) fun h => q28))))))
                                      have q51 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q18 q50 35 q28 4887 rfl rfl) _ _ (Tropic.spot_intro q18 q50 26 q27 4887 rfl rfl) _ _ (Tropic.spot_intro q18 q50 4 q14 4887 rfl rfl)
                                        (Tropic.Op.subRow q18 q14 q27)
                                      have q52 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q18 q50 _ _ (@Tropic.spot_intro q18 q50 9 _ 4887 rfl rfl) q30 _ (@Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl) q14 _
                                        (Tropic.spot_intro q18 q50 4 q14 4887 rfl rfl) (@Tropic.Op.subRow q18 q14 q30))
                                      have q53 := Tropic.Lin.ofZero _ _ true q30 _ (Tropic.Lin.rzPlus _ _ _ q51 _ q52)
                                      have q62 := fun (q60 : Tropic.Good q18 false false q30) => @Iff.mp (0 < q30) (¬Tropic.Good q18 true true q30) (Tropic.Op.ltNot q18 q49 q30) (@And.left _ _ (@Slack_growth _))
                                        (Tropic.Step.of_zero q18 q30 true q60)
                                      have q63 := Tropic.Step.cmp_link q18 (Scale.v root) q30 q19 (@And.right _ _ (@SlackS_cmp _)) q62
                                      have q64 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q18 q50 1 q19 4887 rfl rfl)
                                      have q65 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q64) 83
                                      have q68 := fun (q66 : Tropic.Good q18 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q18 2) (Tropic.Step.of_zero _ _ true q66)
                                      have q69 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q18 q50 28 2 4887 rfl rfl) _ _ (Tropic.spot_intro q18 q50 29 q44 4887 rfl rfl) _ rfl q68
                                      have q70 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q69)
                                      have q71 := Tropic.spot_intro q18 q50 25 (Scale.R.val r) 4887 rfl rfl
                                      have q75 := fun (q72 : Tropic.Good q18 false false q44) => have q73 := (Tropic.Step.of_zero q18 2 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q18 _ q44 79 rfl) q72) :);
                                        (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q18 2) q73 :)
                                      have q78 := fun (q76 : Tropic.Good q18 false false (Scale.R.val r)) => @Iff.mp (q47 < Scale.R.val r) (¬Tropic.Good q18 true true (Scale.R.val r)) (Tropic.Op.ltNot q18 q49 (Scale.R.val r)) (Iff.mp
                                        (@RTrop.lt G 0 r) rp) (Tropic.Step.of_zero q18 (Scale.R.val r) true q76)
                                      have q79 := Tropic.Step.prod_nz q18 q44 (Scale.R.val r) q45 rfl q75 q78
                                      have q80 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q18 q50 29 q44 4887 rfl rfl) _ _ q71 _ _ (Tropic.spot_intro q18 q50 30 q45 4887 rfl rfl) rfl q79
                                      have q81 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q80)
                                      have q82 := Tropic.Mag.plus _ _ _ _ q65 _ (Tropic.Mag.plus _ _ _ _ q70 _ q81)
                                      let q84 := Tropic.Step.two q18
                                      have q85 := Tropic.Lin.ofZero _ _ true q34 _ (@Tropic.Lin.rzNeg q18 q50 _ (@Tropic.Lin.radd q18 q50 _ _ (@Tropic.spot_intro q18 q50 13 _ 4887 rfl rfl) q34 _
                                        (Tropic.spot_intro q18 q50 14 q34 4887 rfl rfl) q8 _ (Tropic.spot_intro q18 q50 15 q8 4887 rfl rfl) (@Tropic.Op.subRow q18 q8 q34)))
                                      have q87 := Tropic.spot_intro q18 q50 13 (Tropic.Op.sub q18 q8 q34) 4887 rfl rfl
                                      have q88 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q18 q8 q34) short_cast)
                                      have q93 := Tropic.spot_intro q18 q50 9 (Tropic.Op.sub q18 q14 q30) 4887 rfl rfl
                                      have q94 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q18 q14 q30) base_cast)
                                      have q98 := fun (q91 : ¬Tropic.Cmp q18 q84 q30 q14) => have q92 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q18 q50 4 q14 4887 rfl rfl) q91 :); have q95 := (Tropic.Lin.plus _ _ _ _
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 4))) q92 (Tropic.Pack.spot (Nat.pow 4887 9)) (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q93 q94) :); have q96 := (Tropic.Lin.plus _ _ _ _ _
                                        (@Tropic.Lin.ofZero q18 q50 _ q30 _ q52) _ q95 :); (Tropic.Lin.finish q18 q50 true q30 true (Tropic.Pack.spot (Nat.pow 4887 7)) (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl) (Tropic.Pack.plus
                                                                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4887 9)) (Tropic.Pack.spot (Nat.pow 4887 7))) (Tropic.Pack.swap
                                                                                              (Tropic.Pack.spot (Nat.pow 4887 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 4))) (Tropic.Pack.spot
                                                                                              (Nat.pow 4887 9)))) q96 0 (@Tropic.checked q18 q50 _ 4887 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q18 q49 q30) (@And.left _ _
                                        (@Slack_growth _))) :)
                                      have q99 := Iff.mpr (Tropic.Step.pow_odd q18 q14 q34 1 rfl false) (trop_hnatCast (SlackN 700000000))
                                      have q102 := fun (q90 : Tropic.Good q18 true true q34) => have q100 := (@Iff.mp (Tropic.Good q18 false false q34) (Tropic.Good q18 false false q14) (Tropic.Step.pow_zero_link q18 q14 q34 2 rfl)
                                        (Tropic.Step.sign_zero _ _ q99 q90) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q98) q62 q100 :)
                                      have q104 := fun (q83 : ¬Tropic.Cmp q18 q84 q34 q8) => have q86 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q18 q50 15 q8 4887 rfl rfl) q83 :); have q89 := (Tropic.Lin.plus _ _ _ _
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 15))) q86 (Tropic.Pack.spot (Nat.pow 4887 13)) (Tropic.Lin.ofGood _ _ _ q34 _ _ _ q87 q88) :);
                                        (Tropic.Lin.finish q18 q50 true q34 true (Tropic.Pack.spot (Nat.pow 4887 14)) (Tropic.spot_intro q18 q50 14 q34 4887 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 4887 13)) (Tropic.Pack.spot (Nat.pow 4887 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 4887 15))) (Tropic.Pack.spot (Nat.pow 4887 13)))) (Tropic.Lin.plus _ _ _ _ _ q85 _ q89) 0 (@Tropic.checked q18 q50 _ 4887 rfl rfl) q102 :)
                                      have q107 := fun (q105 : Tropic.Good q18 false false q34) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q98) q62 (@Iff.mp _ _ (Tropic.Step.pow_zero_link q18 q14 q34 2 rfl) q105)
                                      have q108 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q104) q107
                                      have q116 := fun (q113 : q47 = Scale.R.val r) => have q114 := (Tropic.Step.of_zero q18 (Scale.R.val r) true (@Iff.mp _ _ (@Tropic.Op.eqZero q18 _) q113) :);
                                        (@Iff.mp (q47 < Scale.R.val r) (¬Tropic.Good q18 true true (Scale.R.val r)) (Tropic.Op.ltNot q18 q49 (Scale.R.val r)) (Iff.mp (@RTrop.lt G 0 r) rp) q114 :)
                                      have q117 := Tropic.Op.impApp _ _ (@Scale.R.gap G 0 r) (Iff.mpr (Iff.refl (¬q47 = Scale.R.val r)) q116)
                                      have q119 := fun (q112 : ¬Tropic.Cmp q18 (Scale.v G) q19 q48) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q48) (Iff.refl (¬Scale.Tiny G q48)) q117 (@Iff.mpr _ _ (@Iff.refl _) q112)
                                      have q120 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q18 q50 1 q19 4887 rfl rfl) _ _ (Tropic.spot_intro q18 q50 33 q48 4887 rfl rfl) (Classical.byContradiction q119) q63 (Tropic.Mag.rootMark q18
                                        (Scale.v G))
                                      have q122 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q18 q50 _ _ (@Tropic.spot_intro q18 q50 18 _ 4887 rfl rfl) q38 _ (@Tropic.spot_intro q18 q50 19 q38 4887 rfl rfl) 1 12
                                        (@Tropic.Op.scaleMul q18 _ q38 _ 1 12 rfl (@Tropic.Op.castRow q18 12))) _ (@Tropic.Lin.rzNeg q18 q50 _ (@Tropic.Lin.radd q18 q50 _ _ (@Tropic.spot_intro q18 q50 18 _ 4887 rfl rfl) q35 _
                                        (Tropic.spot_intro q18 q50 16 q35 4887 rfl rfl) q39 _ (Tropic.spot_intro q18 q50 20 q39 4887 rfl rfl) rfl))
                                      have q125 := fun (q123 : ¬Tropic.Good q18 true false (Scale.R.val r)) => @Iff.mp (q47 < Scale.R.val r) (¬Tropic.Good q18 true true (Scale.R.val r)) (Tropic.Op.ltNot q18 q49 (Scale.R.val r)) (Iff.mp
                                        (@RTrop.lt G 0 r) rp) (Tropic.Step.sign_cover _ _ q123)
                                      have q126 := Tropic.Step.prod_sign q18 (Scale.R.val r) q42 q38 (Tropic.Op.divRow q18 (Scale.R.val r) q41) false false (Classical.byContradiction q125) (@Iff.mpr _ _
                                        (@Tropic.Step.inv_good q18 q41 q42 rfl _ _) (@Tropic.Step.pow_even q18 q21 q41 4 rfl))
                                      have q127 := Tropic.Lin.ofGood _ _ _ q35 false _ _ (Tropic.spot_intro q18 q50 19 q38 4887 rfl rfl) q126
                                      have q128 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 4887 19)) q127 12
                                      have q133 := Tropic.Op.scaleMul q18 32 q37 q35 1 32 rfl (Tropic.Op.castRow q18 32)
                                      have q134 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q18 q50 16 q35 4887 rfl rfl) _ _ (Tropic.spot_intro q18 q50 17 q37 4887 rfl rfl) _ _ q133
                                      have q141 := Tropic.Step.prod_sign q18 q44 (Scale.R.val r) q45 rfl false false (Tropic.Step.pow_even q18 2 q44 40 rfl) (Classical.byContradiction q125)
                                      have q156 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q18 q50 _ (@Tropic.Mag.ofPow q18 q50 q14 _ (Tropic.spot_intro q18 q50 4 q14 4887 rfl rfl) q34 _
                                        (Tropic.spot_intro q18 q50 14 q34 4887 rfl rfl) 3 rfl (@Tropic.Step.cmp_link q18 q84 q30 q14 (Classical.byContradiction q98) q62)))
                                      have q159 := Tropic.Lin.ofZero _ _ false q48 _ (@Tropic.Lin.rzNeg q18 q50 _ (@Tropic.Lin.radd q18 q50 q48 _ (Tropic.spot_intro q18 q50 33 q48 4887 rfl rfl) _ _ q71 q49 _
                                        (@Tropic.spot_intro q18 q50 34 q49 4887 rfl rfl) (@Tropic.Op.subRow q18 q49 _)))
                                      have q160 := Tropic.Lin.ofGood _ _ false q48 true _ _ (Tropic.spot_intro q18 q50 34 q49 4887 rfl rfl) rfl
                                      have q163 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q119) q63
                                      have q165 := fun (q158 : ¬Tropic.Cmp q18 q84 q48 (Scale.R.val r)) => have q161 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q71 q158 :); have q162 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 4887 34))) q160 (Tropic.Pack.spot (Nat.pow 4887 25)) q161 :);
                                        (Tropic.Lin.finish q18 q50 false q48 true (Tropic.Pack.spot (Nat.pow 4887 33)) (Tropic.spot_intro q18 q50 33 q48 4887 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 4887 33)) (Tropic.Pack.spot (Nat.pow 4887 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 34))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 4887 34))) (Tropic.Pack.spot (Nat.pow 4887 25)))) (Tropic.Lin.plus _ _ _ _ _ q159 _ q162) 0 (@Tropic.checked q18 q50 _ 4887 rfl rfl) q163 :)
                                      have q166 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q18 q50 33 q48 4887 rfl rfl) _ _ q71 (Classical.byContradiction q165) q163 (Tropic.Mag.twoMark q18 (Scale.v G))
                                      have q170 := Tropic.checked q18 q50 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4887 28)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                        (Tropic.Pack.spot (Nat.pow 4887 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 28)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 4887 1))) 2))) 4887 rfl rfl
                                      have q172 := fun (q167 : ¬Tropic.Cmp q18 q84 q19 2) => have q168 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q18 q50 28 2 4887 rfl rfl) q167 :); have q169 := (Tropic.Lin.plus _ _ _ _ _
                                        (@Tropic.Lin.ofZero q18 q50 _ q19 _ (@Tropic.Lin.rscale q18 q50 _ _ (Tropic.spot_intro q18 q50 28 2 4887 rfl rfl) q19 _ (Tropic.spot_intro q18 q50 1 q19 4887 rfl rfl) 1 2 (Tropic.Op.castRow q18 2)))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 28))) q168 :); (Tropic.Lin.finish q18 q50 true q19 true (Tropic.Pack.spot (Nat.pow 4887 1)) (Tropic.spot_intro q18 q50 1 q19 4887 rfl rfl)
                                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4887 28)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                            (Tropic.Pack.spot (Nat.pow 4887 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 28)))) q169 1 q170
                                                                                                            (Tropic.Step.pos_one q18) :)
                                      have q173 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q18 q50 1 q19 4887 rfl rfl) _ _ (Tropic.spot_intro q18 q50 28 2 4887 rfl rfl) (Classical.byContradiction q172) q63 (Tropic.Mag.twoMark q18
                                        (Scale.v G))
                                      have q174 := Tropic.Mag.plus _ _ _ _ q166 _ (Tropic.Mag.times _ _ _ _ q173 80)
                                      have q184 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q64) 4
                                      have q198 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q98) q62
                                      have q199 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q18 q50 4 q14 4887 rfl rfl) _ _ (Tropic.spot_intro q18 q50 14 q34 4887 rfl rfl) _ rfl q198
                                      have q200 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q199) 4
                                      have q204 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q18 q14 q30) base_cast)
                                      have q211 := fun (q207 : Tropic.Good q18 true true q14) => have q208 := (Iff.mpr (Tropic.Step.pow_odd q18 q14 q34 1 rfl true) q207 :); have q209 := (@Iff.mp (Tropic.Good q18 false false q34)
                                        (Tropic.Good q18 false false q14) (Tropic.Step.pow_zero_link q18 q14 q34 2 rfl) (Tropic.Step.sign_zero _ _ q99 q208) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q98) q62 q209 :)
                                      have q213 := fun (q202 : ¬Tropic.Cmp q18 q84 q14 q30) => have q203 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl) q202 :);
                                        have q205 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 7))) q203 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 9)))
                                        (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q93 q204) :); have q206 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q18 q50 _ q14 _ (@Tropic.Lin.radd q18 q50 _ _ q93 q30 _
                                        (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl) q14 _ (Tropic.spot_intro q18 q50 4 q14 4887 rfl rfl) (@Tropic.Op.subRow q18 q14 q30))) _ q205 :);
                                        (Tropic.Lin.finish q18 q50 true q14 true (Tropic.Pack.spot (Nat.pow 4887 4)) (Tropic.spot_intro q18 q50 4 q14 4887 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 4887 9)) (Tropic.Pack.spot (Nat.pow 4887 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 7)))
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 9))))) q206 0 (@Tropic.checked q18 q50 _ 4887 rfl rfl) q211 :)
                                      have q214 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q18 q50 4 q14 4887 rfl rfl) _ _ (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl) (Classical.byContradiction q213) q198 (Tropic.Mag.twoMark q18
                                        (Scale.v G))
                                      have q217 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q18 q8 q34) short_cast)
                                      have q223 := fun (q220 : Tropic.Good q18 true true q8) => have q221 := (Tropic.Step.sign_zero q18 q8 (trop_hnatCast short) q220 :);
                                        (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q104) q107 q221 :)
                                      have q225 := fun (q215 : ¬Tropic.Cmp q18 q84 q8 q34) => have q216 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q18 q50 14 q34 4887 rfl rfl) q215 :);
                                        have q218 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 14))) q216 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 13)))
                                        (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q87 q217) :); have q219 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q18 q50 _ q8 _ (@Tropic.Lin.radd q18 q50 _ _ q87 q34 _
                                        (Tropic.spot_intro q18 q50 14 q34 4887 rfl rfl) q8 _ (Tropic.spot_intro q18 q50 15 q8 4887 rfl rfl) (@Tropic.Op.subRow q18 q8 q34))) _ q218 :);
                                        (Tropic.Lin.finish q18 q50 true q8 true (Tropic.Pack.spot (Nat.pow 4887 15)) (Tropic.spot_intro q18 q50 15 q8 4887 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 4887 13)) (Tropic.Pack.spot (Nat.pow 4887 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 14)))
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 13))))) q219 0 (@Tropic.checked q18 q50 _ 4887 rfl rfl) q223 :)
                                      have q226 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q18 q50 15 q8 4887 rfl rfl) _ _ (Tropic.spot_intro q18 q50 14 q34 4887 rfl rfl) (Classical.byContradiction q225) q108 (Tropic.Mag.twoMark q18
                                        (Scale.v G))
                                      have q227 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q214 12) _ (Tropic.Mag.times _ _ _ _ q226 4)
                                      have q229 := Tropic.Lin.ofZero _ _ true q40 _ (@Tropic.Lin.rzNeg q18 q50 _ (@Tropic.Lin.radd q18 q50 _ _ (@Tropic.spot_intro q18 q50 21 _ 4887 rfl rfl) q40 _
                                        (Tropic.spot_intro q18 q50 22 q40 4887 rfl rfl) q39 _ (Tropic.spot_intro q18 q50 20 q39 4887 rfl rfl) (@Tropic.Op.subRow q18 q39 q40)))
                                      have q237 := Tropic.Step.prod_sign q18 q43 (Scale.R.val r) q40 rfl false false (Tropic.Step.pow_even q18 q27 q43 2 rfl) (Classical.byContradiction q125)
                                      have q245 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q18 q50 _ _ (@Tropic.spot_intro q18 q50 18 _ 4887 rfl rfl) q38 _ (Tropic.spot_intro q18 q50 19 q38 4887 rfl rfl) 1 12
                                        (@Tropic.Op.scaleMul q18 _ q38 _ 1 12 rfl (@Tropic.Op.castRow q18 12)))
                                      have q246 := Tropic.Lin.rzPlus _ _ _ q245 _ (@Tropic.Lin.rzPlus q18 q50 _ (@Tropic.Lin.rzNeg q18 q50 _ q134) _ (@Tropic.Lin.radd q18 q50 _ _ (@Tropic.spot_intro q18 q50 18 _ 4887 rfl rfl) q35 _
                                        (Tropic.spot_intro q18 q50 16 q35 4887 rfl rfl) q39 _ (Tropic.spot_intro q18 q50 20 q39 4887 rfl rfl) rfl))
                                      let q248 := Q 509999999
                                      have q249 := @Iff.mp _ (¬Tropic.Cmp q18 q248 q30 q19) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                      have q251 := Tropic.Lin.ofZero _ _ true q33 _ (@Tropic.Lin.rzNeg q18 q50 _ (@Tropic.Lin.radd q18 q50 _ _ (@Tropic.spot_intro q18 q50 12 _ 4887 rfl rfl) q33 _
                                        (Tropic.spot_intro q18 q50 6 q33 4887 rfl rfl) q3 _ (@Tropic.spot_intro q18 q50 5 q3 4887 rfl rfl) (@Tropic.Op.subRow q18 q3 q33)))
                                      have q253 := Tropic.spot_intro q18 q50 12 (Tropic.Op.sub q18 q3 q33) 4887 rfl rfl
                                      have q254 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q18 q3 q33) cols_cast)
                                      have q258 := fun (q256 : Tropic.Good q18 true true q33) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q98) q62 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q18 q14 q33 99 rfl)
                                        (@Tropic.Step.sign_zero q18 q33 (@Tropic.Step.pow_even q18 q14 q33 50 rfl) q256))
                                      have q260 := fun (q250 : ¬Tropic.Cmp q18 q84 q33 q3) => have q252 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q18 q50 5 q3 4887 rfl rfl) q250 :); have q255 := (Tropic.Lin.plus _ _ _ _
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 5))) q252 (Tropic.Pack.spot (Nat.pow 4887 12)) (Tropic.Lin.ofGood _ _ _ q33 _ _ _ q253 q254) :);
                                        (Tropic.Lin.finish q18 q50 true q33 true (Tropic.Pack.spot (Nat.pow 4887 6)) (Tropic.spot_intro q18 q50 6 q33 4887 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 4887 12)) (Tropic.Pack.spot (Nat.pow 4887 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 4887 5))) (Tropic.Pack.spot (Nat.pow 4887 12)))) (Tropic.Lin.plus _ _ _ _ _ q251 _ q255) 0 (@Tropic.checked q18 q50 _ 4887 rfl rfl) q258 :)
                                      have q263 := fun (q261 : Tropic.Good q18 false false q33) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q98) q62 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q18 q14 q33 99 rfl) q261)
                                      have q264 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q260) q263
                                      have q280 := Tropic.Mag.scaleLB _ _ q248 _ _ (@Tropic.spot_intro q18 q50 8 _ 4887 rfl rfl)
                                      have q282 := Tropic.Mag.ofUnit _ _ q248 _ (Tropic.Mag.negUnit _ _ _ q64)
                                      have q287 := Tropic.Mag.ofUnit _ _ q248 _ q64
                                      have q289 := fun (q281 : Tropic.Cmp q18 q84 (Tropic.Step.cost q18 q30) q19) => have q283 := (Tropic.Mag.plus _ _ _ _ q282 _ (@Tropic.Mag.weak q18 q50 q248 q84 _ _
                                        (@Tropic.spot_intro q18 q50 8 _ 4887 rfl rfl) q19 _ (Tropic.spot_intro q18 q50 1 q19 4887 rfl rfl) q281 (@Tropic.Step.cmp_link q18 q84 q30 _ (@Tropic.Step.cost_lb q18 q30) q62)
                                        (@Tropic.Mag.twoMark q18 q248)) :); have q284 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q18 q50 8 _ 4887 rfl rfl) _ q283 (@Tropic.checked q18 q50 _ 4887 rfl rfl) :);
                                        have q285 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q18 q50 8 _ 4887 rfl rfl) q284 :); have q286 := (Tropic.Mag.plus _ _ _ _ q285 _ (@Tropic.Mag.weak q18 q50 q248 q84 q30 _
                                        (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl) _ _ (@Tropic.spot_intro q18 q50 8 _ 4887 rfl rfl) (@Tropic.Step.cost_lb q18 q30) q62 (@Tropic.Mag.twoMark q18 q248)) :);
                                        have q288 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q18 q50 1 q19 4887 rfl rfl) _ _ (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl) q249 q63 _ (Tropic.Mag.plus _ _ _ _ q287 _ q286)
                                        (@Tropic.checked q18 q50 _ 4887 rfl rfl) :); (Tropic.Mag.finish _ _ q288 :)
                                      have q290 := Tropic.Mag.weak _ _ _ q84 _ _ (@Tropic.spot_intro q18 q50 8 _ 4887 rfl rfl) _ _ (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl) (Tropic.Step.cost_ub _ _ q289)
                                        (@Tropic.Step.cmp_link q18 q84 q30 _ (@Tropic.Step.cost_lb q18 q30) q62) (Tropic.Mag.twoMark q18 q248)
                                      have q291 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q280 803) _ (Tropic.Mag.times _ _ _ _ q290 804)
                                      have q293 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q18 q50 q248 _ (@Tropic.Mag.negUnit q18 q50 _ (@Tropic.Mag.ofPow q18 q50 q14 _ (Tropic.spot_intro q18 q50 4 q14 4887 rfl rfl) q33 _
                                        (Tropic.spot_intro q18 q50 6 q33 4887 rfl rfl) 100 rfl q198))) 8
                                      have q318 := Tropic.Lin.ofZero _ _ false q36 _ (@Tropic.Lin.rzNeg q18 q50 _ (@Tropic.Lin.radd q18 q50 q46 _ (Tropic.spot_intro q18 q50 32 q46 4887 rfl rfl) q36 _
                                        (Tropic.spot_intro q18 q50 31 q36 4887 rfl rfl) q8 _ (Tropic.spot_intro q18 q50 15 q8 4887 rfl rfl) (@Tropic.Op.subRow q18 q8 q36)))
                                      have q325 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q18 2)
                                      have q327 := fun (q321 : ¬Tropic.Cmp q18 q84 2 q19) => have q322 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q18 q50 1 q19 4887 rfl rfl) q321 :); have q323 := (Tropic.Lin.times _ _ _ _
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 1))) q322 2 :); have q324 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q18 q50 _ _ _ (@Tropic.Lin.rzNeg q18 q50 _ (@Tropic.Lin.rscale q18 q50 _ _
                                        (Tropic.spot_intro q18 q50 28 2 4887 rfl rfl) q19 _ (Tropic.spot_intro q18 q50 1 q19 4887 rfl rfl) 1 2 (Tropic.Op.castRow q18 2)))) _ q323 :);
                                        (Tropic.Lin.finish q18 q50 true 2 true (Tropic.Pack.spot (Nat.pow 4887 28)) (Tropic.spot_intro q18 q50 28 2 4887 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                           (Tropic.Pack.spot (Nat.pow 4887 28)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4887 1)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 4887 1))) 2)) q324 0 (@Tropic.checked q18 q50 _ 4887 rfl rfl) q325 :)
                                      have q328 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q18 q50 28 2 4887 rfl rfl) _ _ (Tropic.spot_intro q18 q50 1 q19 4887 rfl rfl) (Classical.byContradiction q327) q68
                                        (Tropic.Mag.twoMark q18 q248)
                                      have q332 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q18 q50 _ _ (@Tropic.spot_intro q18 q50 18 _ 4887 rfl rfl) q35 _ (Tropic.spot_intro q18 q50 16 q35 4887 rfl rfl) q39 _
                                        (Tropic.spot_intro q18 q50 20 q39 4887 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg q18 q50 _ (@Tropic.Lin.radd q18 q50 _ _ (@Tropic.spot_intro q18 q50 21 _ 4887 rfl rfl) q40 _
                                        (Tropic.spot_intro q18 q50 22 q40 4887 rfl rfl) q39 _ (Tropic.spot_intro q18 q50 20 q39 4887 rfl rfl) (@Tropic.Op.subRow q18 q39 q40)))
                                      have q333 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q18 q50 _ q245 _ (@Tropic.Lin.rzNeg q18 q50 _ q134)) _ q332
                                      have q362 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (@Tropic.spot_intro q18 q50 8 _ 4887 rfl rfl)
                                      have q363 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.weak q18 q50 _ q84 _ _ (@Tropic.spot_intro q18 q50 8 _ 4887 rfl rfl) q30 _ (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl)
                                        (Tropic.Step.cost_ub _ _ q289) (@Tropic.Step.cmp_link q18 q84 q30 _ (@Tropic.Step.cost_lb q18 q30) q62) (Tropic.Mag.twoMark q18 (Scale.v G))) 4
                                      have q377 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q64)
                                      have q497 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q64) 799
                                      have q500 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q18 q50 _ (@Tropic.Mag.ofPow q18 q50 q14 _ (Tropic.spot_intro q18 q50 4 q14 4887 rfl rfl) q33 _
                                        (Tropic.spot_intro q18 q50 6 q33 4887 rfl rfl) 100 rfl q198))
                                      have q513 := fun (q510 : Tropic.Good q18 true true q3) => have q511 := (Tropic.Step.sign_zero q18 q3 (trop_hnatCast cols) q510 :);
                                        (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q260) q263 q511 :)
                                      have q517 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q18 q50 3 q32 4887 rfl rfl)
                                      have q519 := Tropic.Mag.ofUnit _ _ q84 _ (Tropic.Mag.negUnit _ _ _ q64)
                                      have q522 := fun (q520 : Tropic.Good q18 false false q32) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q520)
                                      have q532 := fun (q518 : Tropic.Cmp q18 q84 q32 q19) => have q523 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q18 q50 3 q32 4887 rfl rfl) _ _
                                        (Tropic.spot_intro q18 q50 1 q19 4887 rfl rfl) q518 q522 (Tropic.Mag.rootMark q18 q84) :); have q524 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q18 q50 3 q32 4887 rfl rfl) _
                                        (Tropic.Mag.plus _ _ _ _ q519 _ q523) (@Tropic.checked q18 q50 _ 4887 rfl rfl) :); have q525 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q18 q50 3 q32 4887 rfl rfl) q524 :);
                                        have q526 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q18 q50 q84 q84 _ _ (@Tropic.spot_intro q18 q50 8 _ 4887 rfl rfl) q30 _ (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl)
                                        (Tropic.Step.cost_ub _ _ q289) (@Tropic.Step.cmp_link q18 q84 q30 _ (@Tropic.Step.cost_lb q18 q30) q62) (@Tropic.Mag.rootMark q18 q84)) _ q525 :); have q527 := (Tropic.Mag.plus _ _ _ _ q526 _
                                        (@Tropic.Mag.plus q18 q50 q84 _ (@Tropic.Mag.weak q18 q50 q84 q84 q14 _ (Tropic.spot_intro q18 q50 4 q14 4887 rfl rfl) q32 _ (Tropic.spot_intro q18 q50 3 q32 4887 rfl rfl)
                                        (@Tropic.Step.cost_lb q18 q14) q198 (Tropic.Mag.rootMark q18 q84)) _ (@Tropic.Mag.weak q18 q50 q84 q84 q30 _ (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl) q14 _
                                        (Tropic.spot_intro q18 q50 4 q14 4887 rfl rfl) (Classical.byContradiction q98) q62 (Tropic.Mag.rootMark q18 q84))) :); have q528 := (Tropic.Mag.forceMark _ _ _ _ _
                                        (@Tropic.spot_intro q18 q50 8 _ 4887 rfl rfl) _ q527 (@Tropic.checked q18 q50 _ 4887 rfl rfl) :); have q529 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q18 q50 8 _ 4887 rfl rfl) q528 :);
                                        have q530 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q84 _ q64) _ q529 :); have q531 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q18 q50 1 q19 4887 rfl rfl) _ _
                                        (@Tropic.spot_intro q18 q50 8 _ 4887 rfl rfl) q289 q63 _ q530 (@Tropic.checked q18 q50 _ 4887 rfl rfl) :); (Tropic.Mag.finish _ _ q531 :)
                                      have q533 := Tropic.Mag.weak _ _ _ q84 _ _ (Tropic.spot_intro q18 q50 3 q32 4887 rfl rfl) _ _ (Tropic.spot_intro q18 q50 4 q14 4887 rfl rfl) (Tropic.Step.cost_ub _ _ q532) q522 (Tropic.Mag.twoMark q18
                                        (Scale.v G))
                                      have q534 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q517 100) _ (Tropic.Mag.times _ _ _ _ q533 100)
                                      have q540 := Tropic.spot_intro q18 q50 2 (Scale.v root) 4887 rfl rfl
                                      have q544 := fun (q542 : Tropic.Good q18 false false q31) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q542)
                                      have q549 := fun (q541 : Tropic.Cmp q18 q84 q31 q19) => have q545 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q18 q50 0 q31 4887 rfl rfl) _ _
                                        (Tropic.spot_intro q18 q50 1 q19 4887 rfl rfl) q541 q544 (Tropic.Mag.twoMark q18 q248) :); have q546 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q18 q50 0 q31 4887 rfl rfl) _
                                        (Tropic.Mag.plus _ _ _ _ q282 _ q545) (@Tropic.checked q18 q50 _ 4887 rfl rfl) :); have q547 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl) _ _
                                        (Tropic.spot_intro q18 q50 1 q19 4887 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q62 q546 :); have q548 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q18 q50 1 q19 4887 rfl rfl) _ _
                                        (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl) q249 q63 _ q547 (@Tropic.checked q18 q50 _ 4887 rfl rfl) :); (Tropic.Mag.finish _ _ q548 :)
                                      have q550 := Tropic.Step.cmp_link _ q84 _ _ (Tropic.Step.cost_ub _ _ q549) q544
                                      have q551 := Tropic.Mag.weak _ _ _ _ _ _ q540 _ _ (Tropic.spot_intro q18 q50 1 q19 4887 rfl rfl) u q550 (Tropic.Mag.rootMark q18 (Scale.v G))
                                      have q552 := Tropic.Mag.weak _ _ _ q84 _ _ (Tropic.spot_intro q18 q50 0 q31 4887 rfl rfl) _ _ q540 (Tropic.Step.cost_ub _ _ q549) q544 (Tropic.Mag.twoMark q18 (Scale.v G))
                                      have q553 := Tropic.Mag.plus _ _ _ _ q377 _ (Tropic.Mag.plus _ _ _ _ q551 _ q552)
                                      have q554 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q18 q50 0 q31 4887 rfl rfl) _ q553 (@Tropic.checked q18 q50 _ 4887 rfl rfl)
                                      have q555 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q18 q50 4 q14 4887 rfl rfl) _ _ (Tropic.spot_intro q18 q50 1 q19 4887 rfl rfl) (@And.right _ _ root_cmp) q198 q554
                                      have q556 := Tropic.Mag.plus _ _ _ _ q377 _ (Tropic.Mag.plus _ _ _ _ q533 _ q555)
                                      have q557 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q18 q50 3 q32 4887 rfl rfl) _ q556 (@Tropic.checked q18 q50 _ 4887 rfl rfl)
                                      have q558 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q18 q50 3 q32 4887 rfl rfl) q557
                                      have q559 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q64
                                      have q560 := Tropic.Mag.times _ _ _ _ q558 100
                                      have q563 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q18 q3 q33) cols_cast)
                                      have q567 := fun (q561 : ¬Tropic.Cmp q18 q84 q3 q33) => have q562 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q18 q50 6 q33 4887 rfl rfl) q561 :); have q564 := (Tropic.Lin.plus _ _ _ _
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 6))) q562 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 12))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q253 q563) :);
                                        have q565 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q18 q50 _ q3 _ (@Tropic.Lin.radd q18 q50 _ _ q253 q33 _ (Tropic.spot_intro q18 q50 6 q33 4887 rfl rfl) q3 _
                                        (Tropic.spot_intro q18 q50 5 q3 4887 rfl rfl) (@Tropic.Op.subRow q18 q3 q33))) _ q564 :);
                                        (Tropic.Lin.finish q18 q50 true q3 true (Tropic.Pack.spot (Nat.pow 4887 5)) (Tropic.spot_intro q18 q50 5 q3 4887 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 4887 12)) (Tropic.Pack.spot (Nat.pow 4887 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 6)))
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 12))))) q565 0 (@Tropic.checked q18 q50 _ 4887 rfl rfl) q513 :)
                                      have q568 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q18 q50 5 q3 4887 rfl rfl) _ _ (Tropic.spot_intro q18 q50 6 q33 4887 rfl rfl) (Classical.byContradiction q567) q264 (Tropic.Mag.twoMark q18
                                        (Scale.v G))
                                      have q569 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q18 q50 _ _ (@Tropic.Mag.ofPow q18 q50 q14 _ (Tropic.spot_intro q18 q50 4 q14 4887 rfl rfl) q33 _
                                        (Tropic.spot_intro q18 q50 6 q33 4887 rfl rfl) 100 rfl q198)) _ q568
                                      have q570 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q18 q50 _ _ (@Tropic.Mag.weak q18 q50 _ q84 q14 _ (Tropic.spot_intro q18 q50 4 q14 4887 rfl rfl) q32 _
                                        (Tropic.spot_intro q18 q50 3 q32 4887 rfl rfl) (@Tropic.Step.cost_lb q18 q14) q198 (Tropic.Mag.twoMark q18 (Scale.v G))) 100) _ q569
                                      have q571 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q559 _ q560) _ q570
                                      have q573 := fun (q1 : (¬q13 ≤ q15 ^ 4 * r :)) => have q233 := (fun (q231 : ¬Tropic.Good q18 true false (Tropic.Op.sub q18 q39 q40)) => q1 (@Iff.mpr _ _ (@RTrop.le G q13 _) (@Iff.mpr _ _
                                        (@Tropic.Op.leSub q18 q39 q40) (@Tropic.Step.sign_cover q18 _ q231))) :); have q234 := (Tropic.Lin.ofGood _ _ _ q40 _ _ _ (@Tropic.spot_intro q18 q50 21 _ 4887 rfl rfl)
                                        (Classical.byContradiction q233) :); have q505 := (fun (q24 : Tropic.Promo q18 true q3 q21) => have q265 := (Tropic.Step.cmp_link _ q84 _ _ (Tropic.Step.promo_cmp _ _ _ _ q24) q264 :);
                                        have q266 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q18 q50 11 q21 4887 rfl rfl) _ _ (Tropic.spot_intro q18 q50 23 q41 4887 rfl rfl) _ rfl q265 :); have q267 := (Tropic.Mag.ofUnit _ _ q248 _
                                        (Tropic.Mag.negUnit _ _ _ q266) :); have q270 := (fun (q268 : Tropic.Good q18 false false q41) => Tropic.Step.cmp_link _ q84 _ _ (Tropic.Step.promo_cmp _ _ _ _ q24) q264 (@Iff.mp _ _
                                        (@Tropic.Step.pow_zero_link q18 q21 q41 7 rfl) q268) :); have q271 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q18 q50 23 q41 4887 rfl rfl) _ _
                                        (Tropic.spot_intro q18 q50 24 q42 4887 rfl rfl) rfl q270 :); have q272 := (Tropic.Mag.ofUnit _ _ q248 _ (Tropic.Mag.negUnit _ _ _ q271) :); have q275 := (fun
                                        (q273 : Tropic.Good q18 false false q42) => Tropic.Step.cmp_link _ q84 _ _ (Tropic.Step.promo_cmp _ _ _ _ q24) q264 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q18 q21 q41 7 rfl) (@Iff.mp _ _
                                        (@Tropic.Step.inv_good q18 q41 q42 rfl _ _) q273)) :); have q276 := (Tropic.Step.prod_nz q18 (Scale.R.val r) q42 q38 (Tropic.Op.divRow q18 (Scale.R.val r) q41) q78 q275 :);
                                        have q277 := (Tropic.Mag.ofMul _ _ _ _ q71 _ _ (Tropic.spot_intro q18 q50 24 q42 4887 rfl rfl) _ _ (Tropic.spot_intro q18 q50 19 q38 4887 rfl rfl) (Tropic.Op.divRow q18 (Scale.R.val r) q41) q276 :);
                                        have q278 := (Tropic.Mag.ofUnit _ _ q248 _ q277 :); have q279 := (Tropic.Mag.plus _ _ _ _ q267 _ (Tropic.Mag.plus _ _ _ _ q272 _ q278) :); have q382 := (fun (q58 : Tropic.Promo q18 true q8 q36) =>
                                        have q109 := (Tropic.Step.cmp_link _ q84 _ _ (Tropic.Step.promo_cmp _ _ _ _ q58) q108 :); have q110 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q18 q50 31 q36 4887 rfl rfl) _ _
                                        (Tropic.spot_intro q18 q50 30 q45 4887 rfl rfl) _ _ (Tropic.spot_intro q18 q50 17 q37 4887 rfl rfl) rfl (Tropic.Step.prod_nz q18 q36 q45 q37 rfl q109 q79) :); have q111 := (Tropic.Mag.ofUnit _ _
                                        (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q110) :); have q140 := (fun (q138 : ¬Tropic.Good q18 true false q36) => Tropic.Step.promo_sign _ _ _ _ q58 (Tropic.Step.sign_cover _ _ q138) :);
                                        have q142 := (Tropic.Step.prod_sign q18 q36 q45 q37 rfl false false (Classical.byContradiction q140) q141 :); have q144 := (fun (q137 : Tropic.Good q18 true true q37) =>
                                        Tropic.Step.prod_nz q18 q36 q45 q37 rfl q109 q79 (Tropic.Step.sign_zero _ _ q142 q137) :); have q146 := (fun (q132 : ¬Tropic.Promo q18 true q37 q35) => have q135 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                        (Tropic.spot_intro q18 q50 16 q35 4887 rfl rfl) q132 :); have q136 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q37 _ q134) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 4887 16))) q135 :); (Tropic.Lin.finish q18 q50 true q37 true (Tropic.Pack.spot (Nat.pow 4887 17)) (Tropic.spot_intro q18 q50 17 q37 4887 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4887 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4887 17)) 32))) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 4887 16)))) q136 31 (@Tropic.checked q18 q50 _ 4887 rfl rfl) q144 :) :); have q147 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q146) :); have q149 := (fun
                                        (q121 : ¬Tropic.Promo q18 true q35 q39) => have q129 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q18 q50 20 q39 4887 rfl rfl) q121 :); have q130 := (Tropic.Lin.plus _ _ _ _ _ q128
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 20))) q129 :); have q131 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q35 _ q122) _ q130 :); (Tropic.Lin.finish q18 q50 true q35 true
                                        (Tropic.Pack.spot (Nat.pow 4887 16)) (Tropic.spot_intro q18 q50 16 q35 4887 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4887 18)) 1)
                                        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4887 19)) 12))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4887 18)) (Tropic.Pack.spot
                                        (Nat.pow 4887 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 20)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4887 19)) 12) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 4887 20))))) q131 0 (@Tropic.checked q18 q50 _ 4887 rfl rfl) q147 :) :); have q150 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q149) :);
                                        have q151 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q146) :); have q152 := (Tropic.Step.cmp_link _ q84 _ _ q151 (Tropic.Step.prod_nz q18 q36 q45 q37 rfl q109 q79) :);
                                        have q153 := (Tropic.Mag.weak q18 q50 (Scale.v G) (Scale.v G) q39 (Tropic.Pack.spot (Nat.pow 4887 20)) (Tropic.spot_intro q18 q50 20 q39 4887 rfl rfl) q19 (Tropic.Pack.spot (Nat.pow 4887 1))
                                        (Tropic.spot_intro q18 q50 1 q19 4887 rfl rfl) (@Scale.R.mod G q13) (Tropic.Step.cmp_link _ q84 _ _ q150 q152) (Tropic.Mag.rootMark q18 (Scale.v G)) :); have q157 := (Tropic.Mag.plus _ _ _ _ q156 _
                                        (@Tropic.Mag.plus q18 q50 _ _ (@Tropic.Mag.weak q18 q50 _ q84 q34 _ (Tropic.spot_intro q18 q50 14 q34 4887 rfl rfl) q8 _ (Tropic.spot_intro q18 q50 15 q8 4887 rfl rfl)
                                        (Classical.byContradiction q104) q107 (@Tropic.Mag.twoMark q18 _)) _ (@Tropic.Mag.weak q18 q50 _ q84 q35 _ (Tropic.spot_intro q18 q50 16 q35 4887 rfl rfl) q39 _
                                        (Tropic.spot_intro q18 q50 20 q39 4887 rfl rfl) q150 q152 (@Tropic.Mag.twoMark q18 _))) :); have q175 := (Tropic.Mag.plus _ _ _ _ q174 _ (@Tropic.Mag.plus q18 q50 _ _
                                        (@Tropic.Mag.weak q18 q50 _ q84 q37 _ (Tropic.spot_intro q18 q50 17 q37 4887 rfl rfl) q35 _ (Tropic.spot_intro q18 q50 16 q35 4887 rfl rfl) q151 (Tropic.Step.prod_nz q18 q36 q45 q37 rfl q109 q79)
                                        (Tropic.Mag.twoMark q18 (Scale.v G))) _ (@Tropic.Mag.weak q18 q50 _ q84 q8 _ (Tropic.spot_intro q18 q50 15 q8 4887 rfl rfl) q36 _ (Tropic.spot_intro q18 q50 31 q36 4887 rfl rfl)
                                        (Tropic.Step.promo_cmp _ _ _ _ q58) q108 (Tropic.Mag.twoMark q18 (Scale.v G)))) :); have q178 := (fun (q59 : ¬Tropic.Cmp q18 (Scale.v G) q14 q19) => have q154 := (Tropic.Mag.plus _ _ _ _ q153 _
                                        (@Tropic.Mag.times q18 q50 _ _ (@Tropic.Mag.strong q18 q50 _ _ q19 _ (Tropic.spot_intro q18 q50 1 q19 4887 rfl rfl) q14 _ (Tropic.spot_intro q18 q50 4 q14 4887 rfl rfl) q59 q63) 2) :);
                                        have q155 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q111 _ q120) _ q154 :); have q176 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q82 _ q155) _
                                        (Tropic.Mag.plus _ _ _ _ q157 _ q175) :); have q177 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q18 q50 1 q19 4887 rfl rfl) _ _ (Tropic.spot_intro q18 q50 4 q14 4887 rfl rfl) q59 q63 _ q176
                                        (@Tropic.checked q18 q50 _ 4887 rfl rfl) :); (Tropic.Mag.finish _ _ q177 :) :); have q179 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q14) (Classical.byContradiction q178) :);
                                        have q180 := (@Iff.mp _ (¬Tropic.Cmp q18 (Scale.v G) q19 q28) (@Iff.refl _) q179 :); have q307 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q149) :); have q369 := (fun
                                        (q182 : Tropic.Promo q18 true q30 q27) => have q185 := (Tropic.Step.cmp_link _ q84 _ _ (Tropic.Step.promo_cmp _ _ _ _ q182) q62 :); have q186 := (Tropic.Mag.ofPow _ _ _ _
                                        (Tropic.spot_intro q18 q50 26 q27 4887 rfl rfl) _ _ (Tropic.spot_intro q18 q50 27 q43 4887 rfl rfl) _ rfl q185 :); have q187 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q186) :);
                                        have q190 := (fun (q188 : Tropic.Good q18 false false q43) => Tropic.Step.cmp_link _ q84 _ _ (Tropic.Step.promo_cmp _ _ _ _ q182) q62 (@Iff.mp _ _
                                        (@Tropic.Step.pow_zero_link q18 q27 q43 3 rfl) q188) :); have q191 := (Tropic.Step.prod_nz q18 q43 (Scale.R.val r) q40 rfl q190 q78 :); have q192 := (Tropic.Mag.ofMul _ _ _ _
                                        (Tropic.spot_intro q18 q50 27 q43 4887 rfl rfl) _ _ q71 _ _ (Tropic.spot_intro q18 q50 22 q40 4887 rfl rfl) rfl q191 :); have q193 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _
                                        (Tropic.Mag.negUnit _ _ _ q192) :); have q194 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q187 3) _ (Tropic.Mag.times _ _ _ _ q193 3) :); have q201 := (Tropic.Mag.plus _ _ _ _ q200 _
                                        (@Tropic.Mag.plus q18 q50 _ _ (@Tropic.Mag.times q18 q50 _ _ (@Tropic.Mag.weak q18 q50 _ q84 q30 _ (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl) q27 _ (Tropic.spot_intro q18 q50 26 q27 4887 rfl rfl)
                                        (Tropic.Step.promo_cmp _ _ _ _ q182) q62 (Tropic.Mag.twoMark q18 (Scale.v G))) 12) _ (@Tropic.Mag.times q18 q50 _ _ q166 3)) :); have q239 := (fun (q236 : Tropic.Good q18 true true q40) =>
                                        Tropic.Step.prod_nz q18 q43 (Scale.R.val r) q40 rfl q190 q78 (Tropic.Step.sign_zero _ _ q237 q236) :); have q241 := (fun (q228 : ¬Tropic.Promo q18 true q40 q39) =>
                                        have q230 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q18 q50 20 q39 4887 rfl rfl) q228 :); have q235 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 4887 20))) q230 (Tropic.Pack.spot (Nat.pow 4887 21)) q234 :); (Tropic.Lin.finish q18 q50 true q40 true (Tropic.Pack.spot (Nat.pow 4887 22)) (Tropic.spot_intro q18 q50 22 q40 4887 rfl rfl)
                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4887 21)) (Tropic.Pack.spot (Nat.pow 4887 22))) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 4887 20))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 20))) (Tropic.Pack.spot (Nat.pow 4887 21)))) (Tropic.Lin.plus _ _ _ _ _ q229 _ q235) 0
                                        (@Tropic.checked q18 q50 _ 4887 rfl rfl) q239 :) :); have q242 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q241) :); have q243 := (Tropic.Mag.weak _ _ _ q84 _ _
                                        (Tropic.spot_intro q18 q50 22 q40 4887 rfl rfl) _ _ (Tropic.spot_intro q18 q50 20 q39 4887 rfl rfl) q242 q191 (Tropic.Mag.twoMark q18 (Scale.v G)) :); have q292 := (Tropic.Mag.plus _ _ _ _
                                        (@Tropic.Mag.plus q18 q50 q248 _ (@Tropic.Mag.ofUnit q18 q50 q248 _ (Tropic.Mag.negUnit _ _ _ q186)) _ (@Tropic.Mag.ofUnit q18 q50 q248 _ (Tropic.Mag.negUnit _ _ _ q192))) _ q291 :);
                                        have q294 := (Tropic.Mag.plus _ _ _ _ q293 _ (@Tropic.Mag.plus q18 q50 q248 _ (@Tropic.Mag.times q18 q50 q248 _ (@Tropic.Mag.weak q18 q50 q248 q84 q30 _
                                        (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl) q27 _ (Tropic.spot_intro q18 q50 26 q27 4887 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q182) q62 (Tropic.Mag.twoMark q18 q248)) 4) _
                                        (@Tropic.Mag.times q18 q50 q248 _ (@Tropic.Mag.weak q18 q50 q248 q84 q33 _ (Tropic.spot_intro q18 q50 6 q33 4887 rfl rfl) q3 _ (Tropic.spot_intro q18 q50 5 q3 4887 rfl rfl)
                                        (Classical.byContradiction q260) q263 (Tropic.Mag.twoMark q18 q248)) 8)) :); have q301 := (fun (q247 : Tropic.Cmp q18 q84 q39 q38) => have q295 := (Tropic.Mag.plus _ _ _ _
                                        (@Tropic.Mag.plus q18 q50 q248 _ (@Tropic.Mag.times q18 q50 q248 _ (@Tropic.Mag.weak q18 q50 q248 q84 q30 _ (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl) q14 _
                                        (Tropic.spot_intro q18 q50 4 q14 4887 rfl rfl) (Classical.byContradiction q98) q62 (Tropic.Mag.twoMark q18 q248)) 800) _ (@Tropic.Mag.weak q18 q50 q248 q84 q40 _
                                        (Tropic.spot_intro q18 q50 22 q40 4887 rfl rfl) q39 _ (Tropic.spot_intro q18 q50 20 q39 4887 rfl rfl) q242 q191 (Tropic.Mag.twoMark q18 q248))) _ (@Tropic.Mag.plus q18 q50 q248 _
                                        (@Tropic.Mag.times q18 q50 q248 _ (@Tropic.Mag.weak q18 q50 q248 q84 q3 _ (Tropic.spot_intro q18 q50 5 q3 4887 rfl rfl) q21 _ (Tropic.spot_intro q18 q50 11 q21 4887 rfl rfl)
                                        (Tropic.Step.promo_cmp _ _ _ _ q24) q264 (Tropic.Mag.twoMark q18 q248)) 8) _ (@Tropic.Mag.weak q18 q50 q248 q84 q39 _ (Tropic.spot_intro q18 q50 20 q39 4887 rfl rfl) q38 _
                                        (Tropic.spot_intro q18 q50 19 q38 4887 rfl rfl) q247 (Tropic.Step.cmp_link _ q84 _ _ q150 q152) (Tropic.Mag.twoMark q18 q248))) :); have q296 := (Tropic.Mag.plus _ _ _ _
                                        (Tropic.Mag.plus _ _ _ _ q279 _ q292) _ (Tropic.Mag.plus _ _ _ _ q294 _ q295) :); have q297 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q18 q50 8 _ 4887 rfl rfl) _ q296
                                        (@Tropic.checked q18 q50 _ 4887 rfl rfl) :); have q298 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q18 q50 8 _ 4887 rfl rfl) q297 :); have q299 := (Tropic.Mag.plus _ _ _ _ q298 _
                                        (@Tropic.Mag.weak q18 q50 q248 q84 q30 _ (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl) _ _ (@Tropic.spot_intro q18 q50 8 _ 4887 rfl rfl) (@Tropic.Step.cost_lb q18 q30) q62
                                        (Tropic.Mag.twoMark q18 q248)) :); have q300 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q18 q50 1 q19 4887 rfl rfl) _ _ (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl) q249 q63 _
                                        (Tropic.Mag.plus _ _ _ _ q287 _ q299) (@Tropic.checked q18 q50 _ 4887 rfl rfl) :); (Tropic.Mag.finish _ _ q300 :) :); have q302 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                        (Tropic.spot_intro q18 q50 19 q38 4887 rfl rfl) q301 :); have q303 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 19))) q302 12 :); have q309 := (fun
                                        (q244 : ¬Tropic.Cmp q18 q84 q39 q37) => have q304 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q18 q50 17 q37 4887 rfl rfl) q244 :); have q305 := (Tropic.Lin.times _ _ _ _
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 17))) q304 32 :); have q306 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q39 _ q246) _ (Tropic.Lin.plus _ _ _ _ _ q303 _ q305) :);
                                        (Tropic.Lin.finish q18 q50 true q39 true (Tropic.Pack.spot (Nat.pow 4887 20)) (Tropic.spot_intro q18 q50 20 q39 4887 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4887 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4887 19)) 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4887 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4887 17)) 32)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                        (Nat.pow 4887 18)) (Tropic.Pack.spot (Nat.pow 4887 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 20)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 4887 19))) 12) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 17))) 32))) q306 0 (@Tropic.checked q18 q50 _ 4887 rfl rfl) q307 :) :);
                                        have q310 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q18 q50 20 q39 4887 rfl rfl) _ _ (Tropic.spot_intro q18 q50 17 q37 4887 rfl rfl) (Classical.byContradiction q309)
                                        (Tropic.Step.cmp_link _ q84 _ _ q150 q152) (Tropic.Mag.twoMark q18 (Scale.v G)) :); have q311 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q243 3) _ (Tropic.Mag.times _ _ _ _ q310 3) :);
                                        have q312 := (Tropic.Mag.plus _ _ _ _ q201 _ (Tropic.Mag.plus _ _ _ _ q227 _ q311) :); have q314 := (fun (q183 : ¬Tropic.Cmp q18 (Scale.v G) q8 q19) => have q195 := (Tropic.Mag.plus _ _ _ _
                                        (@Tropic.Mag.times q18 q50 _ _ (@Tropic.Mag.weak q18 q50 _ _ q37 _ (Tropic.spot_intro q18 q50 17 q37 4887 rfl rfl) q19 _ (Tropic.spot_intro q18 q50 1 q19 4887 rfl rfl) (@Scale.R.mod G q11)
                                        (Tropic.Step.prod_nz q18 q36 q45 q37 rfl q109 q79) (Tropic.Mag.rootMark q18 (Scale.v G))) 3) _ (@Tropic.Mag.times q18 q50 _ _ (@Tropic.Mag.strong q18 q50 _ _ q19 _
                                        (Tropic.spot_intro q18 q50 1 q19 4887 rfl rfl) q8 _ (Tropic.spot_intro q18 q50 15 q8 4887 rfl rfl) q183 q63) 3) :); have q196 := (Tropic.Mag.plus _ _ _ _
                                        (@Tropic.Mag.times q18 q50 _ _ q120 3) _ q195 :); have q197 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q184 _ q194) _ q196 :); have q313 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                        (Tropic.spot_intro q18 q50 1 q19 4887 rfl rfl) _ _ (Tropic.spot_intro q18 q50 15 q8 4887 rfl rfl) q183 q63 _ (Tropic.Mag.plus _ _ _ _ q197 _ q312) (@Tropic.checked q18 q50 _ 4887 rfl rfl) :);
                                        (Tropic.Mag.finish _ _ q313 :) :); have q315 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q8) (Classical.byContradiction q314) :); have q316 := (@Iff.mp _ (¬Tropic.Cmp q18 (Scale.v G) q19 q46)
                                        (@Iff.refl _) q315 :); have q320 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q18 q50 q248 _ (@Tropic.Mag.times q18 q50 q248 _ q282 79) _ (@Tropic.Mag.plus q18 q50 q248 _
                                        (@Tropic.Mag.ofUnit q18 q50 q248 _ q69) _ (@Tropic.Mag.ofUnit q18 q50 q248 _ q80))) _ (@Tropic.Mag.plus q18 q50 q248 _ (@Tropic.Mag.ofUnit q18 q50 q248 _ q110) _ (@Tropic.Mag.plus q18 q50 q248 _
                                        (@Tropic.Mag.ofUnit q18 q50 q248 _ (Tropic.Mag.negUnit _ _ _ q186)) _ (@Tropic.Mag.ofUnit q18 q50 q248 _ (Tropic.Mag.negUnit _ _ _ q192)))) :); have q329 := (Tropic.Mag.plus _ _ _ _
                                        (@Tropic.Mag.times q18 q50 q248 _ (@Tropic.Mag.weak q18 q50 q248 q84 q30 _ (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl) q27 _ (Tropic.spot_intro q18 q50 26 q27 4887 rfl rfl)
                                        (Tropic.Step.promo_cmp _ _ _ _ q182) q62 (Tropic.Mag.twoMark q18 q248)) 4) _ (Tropic.Mag.times _ _ _ _ q328 80) :); have q330 := (Tropic.Mag.plus _ _ _ _
                                        (@Tropic.Mag.ofUnit q18 q50 q248 _ q199) _ q329 :); have q335 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q18 q50 q248 _ (@Tropic.Mag.times q18 q50 q248 _ q287 804) _
                                        (@Tropic.Mag.plus q18 q50 q248 _ q267 _ q272)) _ (@Tropic.Mag.plus q18 q50 q248 _ q278 _ (@Tropic.Mag.plus q18 q50 q248 _ (@Tropic.Mag.ofUnit q18 q50 q248 _ (Tropic.Mag.negUnit _ _ _ q186)) _
                                        (@Tropic.Mag.ofUnit q18 q50 q248 _ (Tropic.Mag.negUnit _ _ _ q192)))) :); have q336 := (Tropic.Mag.plus _ _ _ _ q293 _ (@Tropic.Mag.plus q18 q50 q248 _ (@Tropic.Mag.times q18 q50 q248 _
                                        (@Tropic.Mag.strong q18 q50 q248 q248 q19 _ (Tropic.spot_intro q18 q50 1 q19 4887 rfl rfl) q30 _ (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl) q249 q63) 803) _ (@Tropic.Mag.times q18 q50 q248 _
                                        (@Tropic.Mag.weak q18 q50 q248 q84 q30 _ (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl) q27 _ (Tropic.spot_intro q18 q50 26 q27 4887 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q182) q62
                                        (Tropic.Mag.twoMark q18 q248)) 4)) :); have q340 := (fun (q334 : Tropic.Cmp q18 q84 q40 q38) => have q337 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q18 q50 q248 _ (@Tropic.Mag.times q18 q50 q248 _
                                        (@Tropic.Mag.weak q18 q50 q248 q84 q33 _ (Tropic.spot_intro q18 q50 6 q33 4887 rfl rfl) q3 _ (Tropic.spot_intro q18 q50 5 q3 4887 rfl rfl) (Classical.byContradiction q260) q263
                                        (Tropic.Mag.twoMark q18 q248)) 8) _ (@Tropic.Mag.weak q18 q50 q248 q84 q40 _ (Tropic.spot_intro q18 q50 22 q40 4887 rfl rfl) q38 _ (Tropic.spot_intro q18 q50 19 q38 4887 rfl rfl) q334 q191
                                        (Tropic.Mag.twoMark q18 q248))) _ (@Tropic.Mag.plus q18 q50 q248 _ (@Tropic.Mag.times q18 q50 q248 _ (@Tropic.Mag.weak q18 q50 q248 q84 q30 _ (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl) q14 _
                                        (Tropic.spot_intro q18 q50 4 q14 4887 rfl rfl) (Classical.byContradiction q98) q62 (Tropic.Mag.twoMark q18 q248)) 800) _ (@Tropic.Mag.times q18 q50 q248 _ (@Tropic.Mag.weak q18 q50 q248 q84 q3 _
                                        (Tropic.spot_intro q18 q50 5 q3 4887 rfl rfl) q21 _ (Tropic.spot_intro q18 q50 11 q21 4887 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q24) q264 (Tropic.Mag.twoMark q18 q248)) 8)) :);
                                        have q338 := (Tropic.Mag.plus _ _ _ _ q335 _ (Tropic.Mag.plus _ _ _ _ q336 _ q337) :); have q339 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q18 q50 1 q19 4887 rfl rfl) _ _
                                        (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl) q249 q63 _ q338 (@Tropic.checked q18 q50 _ 4887 rfl rfl) :); (Tropic.Mag.finish _ _ q339 :) :); have q341 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                        (Tropic.spot_intro q18 q50 19 q38 4887 rfl rfl) q340 :); have q342 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 19))) q341 12 :);
                                        have q343 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q40 _ q333) _ q342 :); have q348 := (fun (q331 : ¬Tropic.Cmp q18 q84 q40 q37) =>
                                        have q344 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q18 q50 17 q37 4887 rfl rfl) q331 :); have q345 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 4887 17))) q344 32 :); have q346 := (Tropic.Lin.plus _ _ _ _ _ q345 (Tropic.Pack.spot (Nat.pow 4887 21)) q234 :); (Tropic.Lin.finish q18 q50 true q40 true (Tropic.Pack.spot (Nat.pow 4887 22))
                                        (Tropic.spot_intro q18 q50 22 q40 4887 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                        (Nat.pow 4887 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4887 19)) 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4887 16)) 1)
                                        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4887 17)) 32))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4887 18)) (Tropic.Pack.spot
                                        (Nat.pow 4887 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 20)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4887 21)) (Tropic.Pack.spot
                                        (Nat.pow 4887 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 20))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 19))) 12)) (Tropic.Pack.plus (Tropic.Pack.times
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 17))) 32) (Tropic.Pack.spot (Nat.pow 4887 21)))) (Tropic.Lin.plus _ _ _ _ _ q343 _ q346) 0 (@Tropic.checked q18 q50 _ 4887 rfl rfl) q239 :) :);
                                        have q349 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q18 q50 22 q40 4887 rfl rfl) _ _ (Tropic.spot_intro q18 q50 17 q37 4887 rfl rfl) (Classical.byContradiction q348) q191
                                        (Tropic.Mag.twoMark q18 q248) :); have q354 := (fun (q319 : Tropic.Cmp q18 q84 q36 q8) => have q350 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q18 q50 31 q36 4887 rfl rfl) _ _
                                        (Tropic.spot_intro q18 q50 15 q8 4887 rfl rfl) q319 q109 (Tropic.Mag.twoMark q18 q248) :); have q351 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q349 _ q350) _
                                        (@Tropic.Mag.plus q18 q50 q248 _ (@Tropic.Mag.times q18 q50 q248 _ (@Tropic.Mag.weak q18 q50 q248 q84 q14 _ (Tropic.spot_intro q18 q50 4 q14 4887 rfl rfl) q30 _
                                        (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl) (Classical.byContradiction q213) q198 (Tropic.Mag.twoMark q18 q248)) 3) _ (@Tropic.Mag.weak q18 q50 q248 q84 q8 _
                                        (Tropic.spot_intro q18 q50 15 q8 4887 rfl rfl) q34 _ (Tropic.spot_intro q18 q50 14 q34 4887 rfl rfl) (Classical.byContradiction q225) q108 (Tropic.Mag.twoMark q18 q248))) :);
                                        have q352 := (Tropic.Mag.plus _ _ _ _ q320 _ (Tropic.Mag.plus _ _ _ _ q330 _ q351) :); have q353 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q18 q50 1 q19 4887 rfl rfl) _ _
                                        (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl) q249 q63 _ q352 (@Tropic.checked q18 q50 _ 4887 rfl rfl) :); (Tropic.Mag.finish _ _ q353 :) :); have q355 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                        (Tropic.spot_intro q18 q50 15 q8 4887 rfl rfl) q354 :); have q359 := (fun (q317 : ¬Tropic.Cmp q18 q84 q36 q46) => have q356 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                        (Tropic.spot_intro q18 q50 32 q46 4887 rfl rfl) q317 :); have q357 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 15))) q355 (Tropic.Pack.spot
                                        (Nat.pow 4887 32)) q356 :); (Tropic.Lin.finish q18 q50 false q36 true (Tropic.Pack.spot (Nat.pow 4887 31)) (Tropic.spot_intro q18 q50 31 q36 4887 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4887 32)) (Tropic.Pack.spot (Nat.pow 4887 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 15))))) (Tropic.Pack.plus
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 15))) (Tropic.Pack.spot (Nat.pow 4887 32)))) (Tropic.Lin.plus _ _ _ _ _ q318 _ q357) 0 (@Tropic.checked q18 q50 _ 4887 rfl rfl) q109 :) :);
                                        have q360 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q359) q109 :); have q361 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q18 q50 _ _ (@Tropic.Mag.times q18 q50 _ _
                                        (@Tropic.Mag.ofUnit q18 q50 _ _ (Tropic.Mag.negUnit _ _ _ q64)) 81) _ (@Tropic.Mag.plus q18 q50 _ _ (@Tropic.Mag.ofUnit q18 q50 _ _ q69) _ (@Tropic.Mag.ofUnit q18 q50 _ _ q80))) _
                                        (@Tropic.Mag.plus q18 q50 _ _ (@Tropic.Mag.ofUnit q18 q50 _ _ q110) _ (@Tropic.Mag.plus q18 q50 _ _ q187 _ q193)) :); have q364 := (Tropic.Mag.plus _ _ _ _ q363 _ (@Tropic.Mag.times q18 q50 _ _
                                        (@Tropic.Mag.weak q18 q50 _ q84 q30 _ (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl) q27 _ (Tropic.spot_intro q18 q50 26 q27 4887 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q182) q62
                                        (Tropic.Mag.twoMark q18 (Scale.v G))) 4) :); have q365 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q362 4) _ q364 :); have q366 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q18 q50 _ _
                                        (@Tropic.Mag.times q18 q50 _ _ (@Tropic.Mag.weak q18 q50 _ q84 _ _ (Tropic.spot_intro q18 q50 28 2 4887 rfl rfl) q19 _ (Tropic.spot_intro q18 q50 1 q19 4887 rfl rfl)
                                        (Classical.byContradiction q327) q68 (Tropic.Mag.twoMark q18 (Scale.v G))) 80) _ (@Tropic.Mag.weak q18 q50 _ q84 q36 _ (Tropic.spot_intro q18 q50 31 q36 4887 rfl rfl) q46 _
                                        (Tropic.spot_intro q18 q50 32 q46 4887 rfl rfl) (Classical.byContradiction q359) q109 (Tropic.Mag.twoMark q18 (Scale.v G)))) _ (@Tropic.Mag.plus q18 q50 _ _ q243 _ q310) :);
                                        have q367 := (Tropic.Mag.plus _ _ _ _ q361 _ (Tropic.Mag.plus _ _ _ _ q365 _ q366) :); have q368 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q18 q50 32 q46 4887 rfl rfl) _ _
                                        (Tropic.spot_intro q18 q50 1 q19 4887 rfl rfl) q316 q360 _ q367 (@Tropic.checked q18 q50 _ 4887 rfl rfl) :); (Tropic.Mag.finish _ _ q368 :) :); have q370 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                        (Tropic.spot_intro q18 q50 26 q27 4887 rfl rfl) q369 :); have q371 := (Tropic.Lin.plus _ _ _ _ _ q53 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 26))) q370 :); have q375 := (fun
                                        (q181 : ¬Tropic.Promo q18 true q30 q28) => have q372 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q18 q50 35 q28 4887 rfl rfl) q181 :); have q373 := (Tropic.Lin.plus _ _ _ _
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 35))) q372 (Tropic.Pack.spot (Nat.pow 4887 9)) (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q93 q94) :); (Tropic.Lin.finish q18 q50 true q30 true
                                        (Tropic.Pack.spot (Nat.pow 4887 7)) (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                        (Nat.pow 4887 35)) (Tropic.Pack.spot (Nat.pow 4887 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                        (Nat.pow 4887 9)) (Tropic.Pack.spot (Nat.pow 4887 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 26)))) (Tropic.Pack.plus
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 35))) (Tropic.Pack.spot (Nat.pow 4887 9)))) (Tropic.Lin.plus _ _ _ _ _ q371 _ q373) 0 (@Tropic.checked q18 q50 _ 4887 rfl rfl) (@Iff.mp _ _
                                        (Tropic.Op.ltNot q18 q49 q30) (@And.left _ _ (@Slack_growth _))) :) :); have q376 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q375) :); have q378 := (Tropic.Mag.weak _ _ _ q84 _ _
                                        (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl) _ _ (Tropic.spot_intro q18 q50 35 q28 4887 rfl rfl) q376 q62 (Tropic.Mag.twoMark q18 (Scale.v G)) :); have q379 := (Tropic.Mag.plus _ _ _ _
                                        (@Tropic.Mag.weak q18 q50 _ q84 _ _ (@Tropic.spot_intro q18 q50 8 _ 4887 rfl rfl) q30 _ (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl) (Tropic.Step.cost_ub _ _ q289)
                                        (@Tropic.Step.cmp_link q18 q84 q30 _ (@Tropic.Step.cost_lb q18 q30) q62) (Tropic.Mag.twoMark q18 (Scale.v G))) _ q378 :); have q380 := (Tropic.Mag.plus _ _ _ _
                                        (Tropic.Mag.plus _ _ _ _ q377 _ q362) _ q379 :); have q381 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q18 q50 35 q28 4887 rfl rfl) _ _ (Tropic.spot_intro q18 q50 1 q19 4887 rfl rfl) q180
                                        (Tropic.Step.cmp_link _ q84 _ _ q376 q62) _ q380 (@Tropic.checked q18 q50 _ 4887 rfl rfl) :); (Tropic.Mag.finish _ _ q381 :) :); have q383 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                        (Tropic.spot_intro q18 q50 31 q36 4887 rfl rfl) q382 :); have q388 := (fun (q57 : ¬Tropic.Promo q18 true q8 q46) => have q384 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                        (Tropic.spot_intro q18 q50 32 q46 4887 rfl rfl) q57 :); have q385 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 31))) q383 (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 4887 32))) q384 :); have q386 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q18 q50 _ q8 _ (@Tropic.Lin.radd q18 q50 q46 _ (Tropic.spot_intro q18 q50 32 q46 4887 rfl rfl) q36 _
                                        (@Tropic.spot_intro q18 q50 31 q36 4887 rfl rfl) q8 _ (Tropic.spot_intro q18 q50 15 q8 4887 rfl rfl) (@Tropic.Op.subRow q18 q8 q36))) _ q385 :); (Tropic.Lin.finish q18 q50 true q8 true
                                        (Tropic.Pack.spot (Nat.pow 4887 15)) (Tropic.spot_intro q18 q50 15 q8 4887 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4887 32)) (Tropic.Pack.spot
                                        (Nat.pow 4887 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 31))) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 4887 32))))) q386 0 (@Tropic.checked q18 q50 _ 4887 rfl rfl) q223 :) :); have q389 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q388) :); have q482 := (fun
                                        (q54 : Tropic.Promo q18 true q30 q27) => have q392 := (Tropic.Step.cmp_link _ q84 _ _ (Tropic.Step.promo_cmp _ _ _ _ q54) q62 :); have q393 := (Tropic.Mag.ofPow _ _ _ _
                                        (Tropic.spot_intro q18 q50 26 q27 4887 rfl rfl) _ _ (Tropic.spot_intro q18 q50 27 q43 4887 rfl rfl) _ rfl q392 :); have q394 := (Tropic.Mag.ofUnit _ _ q248 _ (Tropic.Mag.negUnit _ _ _ q393) :);
                                        have q397 := (fun (q395 : Tropic.Good q18 false false q43) => Tropic.Step.cmp_link _ q84 _ _ (Tropic.Step.promo_cmp _ _ _ _ q54) q62 (@Iff.mp _ _
                                        (@Tropic.Step.pow_zero_link q18 q27 q43 3 rfl) q395) :); have q398 := (Tropic.Step.prod_nz q18 q43 (Scale.R.val r) q40 rfl q397 q78 :); have q399 := (Tropic.Mag.ofMul _ _ _ _
                                        (Tropic.spot_intro q18 q50 27 q43 4887 rfl rfl) _ _ q71 _ _ (Tropic.spot_intro q18 q50 22 q40 4887 rfl rfl) rfl q398 :); have q400 := (Tropic.Mag.ofUnit _ _ q248 _ (Tropic.Mag.negUnit _ _ _ q399) :);
                                        have q401 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q394 _ q400) _ q291 :); have q402 := (Tropic.Mag.plus _ _ _ _ q293 _ (@Tropic.Mag.plus q18 q50 q248 _ (@Tropic.Mag.times q18 q50 q248 _
                                        (@Tropic.Mag.weak q18 q50 q248 q84 q30 _ (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl) q27 _ (Tropic.spot_intro q18 q50 26 q27 4887 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q54) q62
                                        (Tropic.Mag.twoMark q18 q248)) 4) _ (@Tropic.Mag.times q18 q50 q248 _ (@Tropic.Mag.weak q18 q50 q248 q84 q33 _ (Tropic.spot_intro q18 q50 6 q33 4887 rfl rfl) q3 _
                                        (Tropic.spot_intro q18 q50 5 q3 4887 rfl rfl) (Classical.byContradiction q260) q263 (Tropic.Mag.twoMark q18 q248)) 8)) :); have q406 := (fun (q404 : Tropic.Good q18 true true q40) =>
                                        Tropic.Step.prod_nz q18 q43 (Scale.R.val r) q40 rfl q397 q78 (Tropic.Step.sign_zero _ _ q237 q404) :); have q408 := (fun (q403 : ¬Tropic.Promo q18 true q40 q39) =>
                                        Tropic.Lin.finish q18 q50 true q40 true (Tropic.Pack.spot (Nat.pow 4887 22)) (Tropic.spot_intro q18 q50 22 q40 4887 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 4887 21)) (Tropic.Pack.spot (Nat.pow 4887 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 20))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 4887 20))) (Tropic.Pack.spot (Nat.pow 4887 21)))) (@Tropic.Lin.plus q18 q50 _ q40 _ q229 _ (@Tropic.Lin.plus q18 q50 _ q40 _ (@Tropic.Lin.ofNotPromo q18 q50 q40 _ q39 _
                                        (Tropic.spot_intro q18 q50 20 q39 4887 rfl rfl) q403) _ q234)) 0 (@Tropic.checked q18 q50 _ 4887 rfl rfl) q406 :); have q409 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q408) :);
                                        have q410 := (Tropic.Mag.weak _ _ _ q84 _ _ (Tropic.spot_intro q18 q50 22 q40 4887 rfl rfl) _ _ (Tropic.spot_intro q18 q50 20 q39 4887 rfl rfl) q409 q398 (Tropic.Mag.twoMark q18 q248) :);
                                        have q411 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q18 q50 q248 _ (@Tropic.Mag.weak q18 q50 q248 q84 q30 _ (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl) q14 _
                                        (Tropic.spot_intro q18 q50 4 q14 4887 rfl rfl) (Classical.byContradiction q98) q62 (Tropic.Mag.twoMark q18 q248)) 800) _ q410 :); have q418 := (fun (q391 : Tropic.Cmp q18 q84 q39 q38) =>
                                        have q412 := (Tropic.Mag.plus _ _ _ _ q411 _ (@Tropic.Mag.plus q18 q50 q248 _ (@Tropic.Mag.times q18 q50 q248 _ (@Tropic.Mag.weak q18 q50 q248 q84 q3 _
                                        (Tropic.spot_intro q18 q50 5 q3 4887 rfl rfl) q21 _ (Tropic.spot_intro q18 q50 11 q21 4887 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q24) q264 (Tropic.Mag.twoMark q18 q248)) 8) _
                                        (@Tropic.Mag.weak q18 q50 q248 q84 q39 _ (Tropic.spot_intro q18 q50 20 q39 4887 rfl rfl) q38 _ (Tropic.spot_intro q18 q50 19 q38 4887 rfl rfl) q391 (@Tropic.Step.cmp_link q18 q84 q40 q39 q409 q398)
                                        (Tropic.Mag.twoMark q18 q248))) :); have q413 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q279 _ q401) _ (Tropic.Mag.plus _ _ _ _ q402 _ q412) :); have q414 := (Tropic.Mag.forceMark _ _ _ _ _
                                        (@Tropic.spot_intro q18 q50 8 _ 4887 rfl rfl) _ q413 (@Tropic.checked q18 q50 _ 4887 rfl rfl) :); have q415 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q18 q50 8 _ 4887 rfl rfl) q414 :);
                                        have q416 := (Tropic.Mag.plus _ _ _ _ q415 _ (@Tropic.Mag.weak q18 q50 q248 q84 q30 _ (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl) _ _ (@Tropic.spot_intro q18 q50 8 _ 4887 rfl rfl)
                                        (@Tropic.Step.cost_lb q18 q30) q62 (Tropic.Mag.twoMark q18 q248)) :); have q417 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q18 q50 1 q19 4887 rfl rfl) _ _
                                        (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl) q249 q63 _ (Tropic.Mag.plus _ _ _ _ q287 _ q416) (@Tropic.checked q18 q50 _ 4887 rfl rfl) :); (Tropic.Mag.finish _ _ q417 :) :);
                                        have q419 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q18 q50 19 q38 4887 rfl rfl) q418 :); have q420 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 4887 19))) q419 12 :); have q424 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q408) :); have q426 := (fun (q390 : ¬Tropic.Cmp q18 q84 q39 q37) =>
                                        have q421 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q18 q50 17 q37 4887 rfl rfl) q390 :); have q422 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 4887 17))) q421 32 :); have q423 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q39 _ q246) _ (Tropic.Lin.plus _ _ _ _ _ q420 _ q422) :); (Tropic.Lin.finish q18 q50 true q39 true
                                        (Tropic.Pack.spot (Nat.pow 4887 20)) (Tropic.spot_intro q18 q50 20 q39 4887 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                        (Nat.pow 4887 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4887 19)) 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                        (Nat.pow 4887 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4887 17)) 32)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4887 18)) (Tropic.Pack.spot
                                        (Nat.pow 4887 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 20)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 19))) 12) (Tropic.Pack.times
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 17))) 32))) q423 0 (@Tropic.checked q18 q50 _ 4887 rfl rfl) q424 :) :); have q427 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q426)
                                        (Tropic.Step.cmp_link _ q84 _ _ q409 q398) :); have q428 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q18 q50 31 q36 4887 rfl rfl) _ _ (Tropic.spot_intro q18 q50 30 q45 4887 rfl rfl) _ _
                                        (Tropic.spot_intro q18 q50 17 q37 4887 rfl rfl) rfl q427 :); have q429 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q428) _ (@Tropic.Mag.plus q18 q50 _ _
                                        (@Tropic.Mag.ofUnit q18 q50 _ _ (Tropic.Mag.negUnit _ _ _ q393)) _ (@Tropic.Mag.ofUnit q18 q50 _ _ (Tropic.Mag.negUnit _ _ _ q399))) :); have q430 := (Tropic.Mag.plus _ _ _ _
                                        (@Tropic.Mag.plus q18 q50 _ _ (@Tropic.Mag.times q18 q50 _ _ q377 81) _ (@Tropic.Mag.plus q18 q50 _ _ (@Tropic.Mag.ofUnit q18 q50 _ _ q69) _ (@Tropic.Mag.ofUnit q18 q50 _ _ q80))) _ q429 :);
                                        have q431 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q362 4) _ (@Tropic.Mag.plus q18 q50 _ _ q363 _ (@Tropic.Mag.times q18 q50 _ _ (@Tropic.Mag.weak q18 q50 _ q84 q30 _
                                        (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl) q27 _ (Tropic.spot_intro q18 q50 26 q27 4887 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q54) q62 (Tropic.Mag.twoMark q18 (Scale.v G))) 4)) :);
                                        have q434 := (Tropic.Mag.plus _ _ _ _ q293 _ (@Tropic.Mag.plus q18 q50 q248 _ (@Tropic.Mag.times q18 q50 q248 _ (@Tropic.Mag.strong q18 q50 q248 q248 q19 _
                                        (Tropic.spot_intro q18 q50 1 q19 4887 rfl rfl) q30 _ (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl) q249 q63) 803) _ (@Tropic.Mag.times q18 q50 q248 _ (@Tropic.Mag.weak q18 q50 q248 q84 q30 _
                                        (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl) q27 _ (Tropic.spot_intro q18 q50 26 q27 4887 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q54) q62 (Tropic.Mag.twoMark q18 q248)) 4)) :);
                                        have q437 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q18 q50 q248 _ (@Tropic.Mag.times q18 q50 q248 _ q282 79) _ (@Tropic.Mag.plus q18 q50 q248 _ (@Tropic.Mag.ofUnit q18 q50 q248 _ q69) _
                                        (@Tropic.Mag.ofUnit q18 q50 q248 _ q80))) _ (@Tropic.Mag.plus q18 q50 q248 _ (@Tropic.Mag.ofUnit q18 q50 q248 _ q428) _ (Tropic.Mag.plus _ _ _ _ q394 _ q400)) :); have q438 := (Tropic.Mag.plus _ _ _ _
                                        (@Tropic.Mag.ofUnit q18 q50 q248 _ q199) _ (@Tropic.Mag.plus q18 q50 q248 _ (@Tropic.Mag.times q18 q50 q248 _ (@Tropic.Mag.weak q18 q50 q248 q84 q30 _
                                        (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl) q27 _ (Tropic.spot_intro q18 q50 26 q27 4887 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q54) q62 (Tropic.Mag.twoMark q18 q248)) 4) _
                                        (Tropic.Mag.times _ _ _ _ q328 80)) :); have q442 := (fun (q440 : Tropic.Good q18 false false q36) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q426)
                                        (Tropic.Step.cmp_link _ q84 _ _ q409 q398) (Tropic.Step.prod_left q18 q36 q45 q37 rfl q440) :); have q461 := (fun (q433 : Tropic.Cmp q18 q84 q36 q8) => have q443 := (Tropic.Mag.weak _ _ _ _ _ _
                                        (Tropic.spot_intro q18 q50 31 q36 4887 rfl rfl) _ _ (Tropic.spot_intro q18 q50 15 q8 4887 rfl rfl) q433 q442 (Tropic.Mag.twoMark q18 q248) :); have q447 := (fun (q436 : Tropic.Cmp q18 q84 q40 q37) =>
                                        have q439 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q18 q50 22 q40 4887 rfl rfl) _ _ (Tropic.spot_intro q18 q50 17 q37 4887 rfl rfl) q436 q398 (Tropic.Mag.twoMark q18 q248) :);
                                        have q444 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q439 _ q443) _ (@Tropic.Mag.plus q18 q50 q248 _ (@Tropic.Mag.times q18 q50 q248 _ (@Tropic.Mag.weak q18 q50 q248 q84 q14 _
                                        (Tropic.spot_intro q18 q50 4 q14 4887 rfl rfl) q30 _ (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl) (Classical.byContradiction q213) q198 (Tropic.Mag.twoMark q18 q248)) 3) _
                                        (@Tropic.Mag.weak q18 q50 q248 q84 q8 _ (Tropic.spot_intro q18 q50 15 q8 4887 rfl rfl) q34 _ (Tropic.spot_intro q18 q50 14 q34 4887 rfl rfl) (Classical.byContradiction q225) q108
                                        (Tropic.Mag.twoMark q18 q248))) :); have q445 := (Tropic.Mag.plus _ _ _ _ q437 _ (Tropic.Mag.plus _ _ _ _ q438 _ q444) :); have q446 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                        (Tropic.spot_intro q18 q50 1 q19 4887 rfl rfl) _ _ (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl) q249 q63 _ q445 (@Tropic.checked q18 q50 _ 4887 rfl rfl) :); (Tropic.Mag.finish _ _ q446 :) :);
                                        have q448 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q18 q50 17 q37 4887 rfl rfl) q447 :); have q449 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 4887 17))) q448 32 :); have q450 := (Tropic.Lin.plus _ _ _ _ _ q449 (Tropic.Pack.spot (Nat.pow 4887 21)) q234 :); have q455 := (fun (q435 : ¬Tropic.Cmp q18 q84 q40 q38) =>
                                        have q451 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q18 q50 19 q38 4887 rfl rfl) q435 :); have q452 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 4887 19))) q451 12 :); have q453 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q40 _ q333) _ q452 :); (Tropic.Lin.finish q18 q50 true q40 true (Tropic.Pack.spot (Nat.pow 4887 22))
                                        (Tropic.spot_intro q18 q50 22 q40 4887 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                        (Nat.pow 4887 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4887 19)) 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4887 16)) 1)
                                        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4887 17)) 32))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4887 18)) (Tropic.Pack.spot
                                        (Nat.pow 4887 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 20)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4887 21)) (Tropic.Pack.spot
                                        (Nat.pow 4887 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 20))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 19))) 12)) (Tropic.Pack.plus (Tropic.Pack.times
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 17))) 32) (Tropic.Pack.spot (Nat.pow 4887 21)))) (Tropic.Lin.plus _ _ _ _ _ q453 _ q450) 0 (@Tropic.checked q18 q50 _ 4887 rfl rfl) q406 :) :);
                                        have q456 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q18 q50 22 q40 4887 rfl rfl) _ _ (Tropic.spot_intro q18 q50 19 q38 4887 rfl rfl) (Classical.byContradiction q455) q398
                                        (Tropic.Mag.twoMark q18 q248) :); have q457 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q18 q50 q248 _ (@Tropic.Mag.weak q18 q50 q248 q84 q33 _ (Tropic.spot_intro q18 q50 6 q33 4887 rfl rfl) q3 _
                                        (Tropic.spot_intro q18 q50 5 q3 4887 rfl rfl) (Classical.byContradiction q260) q263 (Tropic.Mag.twoMark q18 q248)) 8) _ q456 :); have q458 := (Tropic.Mag.plus _ _ _ _ q457 _
                                        (@Tropic.Mag.plus q18 q50 q248 _ (@Tropic.Mag.times q18 q50 q248 _ (@Tropic.Mag.weak q18 q50 q248 q84 q30 _ (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl) q14 _
                                        (Tropic.spot_intro q18 q50 4 q14 4887 rfl rfl) (Classical.byContradiction q98) q62 (Tropic.Mag.twoMark q18 q248)) 800) _ (@Tropic.Mag.times q18 q50 q248 _ (@Tropic.Mag.weak q18 q50 q248 q84 q3 _
                                        (Tropic.spot_intro q18 q50 5 q3 4887 rfl rfl) q21 _ (Tropic.spot_intro q18 q50 11 q21 4887 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q24) q264 (Tropic.Mag.twoMark q18 q248)) 8)) :);
                                        have q459 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q18 q50 q248 _ (@Tropic.Mag.plus q18 q50 q248 _ (@Tropic.Mag.times q18 q50 q248 _ q287 804) _ (@Tropic.Mag.plus q18 q50 q248 _ q267 _ q272)) _
                                        (@Tropic.Mag.plus q18 q50 q248 _ q278 _ (Tropic.Mag.plus _ _ _ _ q394 _ q400))) _ (Tropic.Mag.plus _ _ _ _ q434 _ q458) :); have q460 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                        (Tropic.spot_intro q18 q50 1 q19 4887 rfl rfl) _ _ (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl) q249 q63 _ q459 (@Tropic.checked q18 q50 _ 4887 rfl rfl) :); (Tropic.Mag.finish _ _ q460 :) :);
                                        have q462 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q18 q50 15 q8 4887 rfl rfl) q461 :); have q466 := (fun (q432 : ¬Tropic.Cmp q18 q84 q36 q46) =>
                                        have q463 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q18 q50 32 q46 4887 rfl rfl) q432 :); have q464 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 4887 15))) q462 (Tropic.Pack.spot (Nat.pow 4887 32)) q463 :); (Tropic.Lin.finish q18 q50 false q36 true (Tropic.Pack.spot (Nat.pow 4887 31)) (Tropic.spot_intro q18 q50 31 q36 4887 rfl rfl)
                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4887 32)) (Tropic.Pack.spot (Nat.pow 4887 31))) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 4887 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 15))) (Tropic.Pack.spot (Nat.pow 4887 32)))) (Tropic.Lin.plus _ _ _ _ _ q318 _ q464) 0
                                        (@Tropic.checked q18 q50 _ 4887 rfl rfl) q442 :) :); have q467 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q18 q50 31 q36 4887 rfl rfl) _ _ (Tropic.spot_intro q18 q50 32 q46 4887 rfl rfl)
                                        (Classical.byContradiction q466) q442 (Tropic.Mag.twoMark q18 (Scale.v G)) :); have q468 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q18 q50 _ _ (@Tropic.Mag.weak q18 q50 _ q84 _ _
                                        (Tropic.spot_intro q18 q50 28 2 4887 rfl rfl) q19 _ (Tropic.spot_intro q18 q50 1 q19 4887 rfl rfl) (Classical.byContradiction q327) q68 (Tropic.Mag.twoMark q18 (Scale.v G))) 80) _ q467 :);
                                        have q469 := (Tropic.Mag.plus _ _ _ _ q468 _ (@Tropic.Mag.plus q18 q50 _ _ (@Tropic.Mag.weak q18 q50 _ q84 q40 _ (Tropic.spot_intro q18 q50 22 q40 4887 rfl rfl) q39 _
                                        (Tropic.spot_intro q18 q50 20 q39 4887 rfl rfl) q409 q398 (Tropic.Mag.twoMark q18 (Scale.v G))) _ (@Tropic.Mag.weak q18 q50 _ q84 q39 _ (Tropic.spot_intro q18 q50 20 q39 4887 rfl rfl) q37 _
                                        (Tropic.spot_intro q18 q50 17 q37 4887 rfl rfl) (Classical.byContradiction q426) (Tropic.Step.cmp_link _ q84 _ _ q409 q398) (Tropic.Mag.twoMark q18 (Scale.v G)))) :);
                                        have q470 := (Tropic.Mag.plus _ _ _ _ q430 _ (Tropic.Mag.plus _ _ _ _ q431 _ q469) :); have q472 := (fun (q56 : ¬Tropic.Cmp q18 (Scale.v G) q19 q46) => have q471 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                        (Tropic.spot_intro q18 q50 32 q46 4887 rfl rfl) _ _ (Tropic.spot_intro q18 q50 1 q19 4887 rfl rfl) q56 (Tropic.Step.cmp_link _ q84 _ _ q389 q108) _ q470 (@Tropic.checked q18 q50 _ 4887 rfl rfl) :);
                                        (Tropic.Mag.finish _ _ q471 :) :); have q474 := (fun (q55 : Tropic.Cmp q18 (Scale.v G) q8 q19) => @Iff.mp _ (¬Tropic.Cmp q18 (Scale.v G) q19 q46) (@Iff.refl _) (@Tropic.Op.impApp _ _
                                        (@Scale.res_approx G q8) q55) (Classical.byContradiction q472) :); have q475 := (Tropic.Mag.plus _ _ _ _ q184 _ (@Tropic.Mag.plus q18 q50 _ _ (@Tropic.Mag.times q18 q50 _ _
                                        (@Tropic.Mag.ofUnit q18 q50 _ _ (Tropic.Mag.negUnit _ _ _ q393)) 3) _ (@Tropic.Mag.times q18 q50 _ _ (@Tropic.Mag.ofUnit q18 q50 _ _ (Tropic.Mag.negUnit _ _ _ q399)) 3)) :);
                                        have q476 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q18 q50 _ _ (@Tropic.Mag.weak q18 q50 _ _ q37 _ (Tropic.spot_intro q18 q50 17 q37 4887 rfl rfl) q19 _
                                        (Tropic.spot_intro q18 q50 1 q19 4887 rfl rfl) (@Scale.R.mod G q11) q427 (Tropic.Mag.rootMark q18 (Scale.v G))) 3) _ (@Tropic.Mag.times q18 q50 _ _ (@Tropic.Mag.strong q18 q50 _ _ q19 _
                                        (Tropic.spot_intro q18 q50 1 q19 4887 rfl rfl) q8 _ (Tropic.spot_intro q18 q50 15 q8 4887 rfl rfl) q474 q63) 3) :); have q477 := (Tropic.Mag.plus _ _ _ _
                                        (@Tropic.Mag.times q18 q50 _ _ q120 3) _ q476 :); have q478 := (Tropic.Mag.plus _ _ _ _ q200 _ (@Tropic.Mag.plus q18 q50 _ _ (@Tropic.Mag.times q18 q50 _ _ (@Tropic.Mag.weak q18 q50 _ q84 q30 _
                                        (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl) q27 _ (Tropic.spot_intro q18 q50 26 q27 4887 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q54) q62 (Tropic.Mag.twoMark q18 (Scale.v G))) 12) _
                                        (@Tropic.Mag.times q18 q50 _ _ q166 3)) :); have q479 := (Tropic.Mag.plus _ _ _ _ q227 _ (@Tropic.Mag.plus q18 q50 _ _ (@Tropic.Mag.times q18 q50 _ _ (@Tropic.Mag.weak q18 q50 _ q84 q40 _
                                        (Tropic.spot_intro q18 q50 22 q40 4887 rfl rfl) q39 _ (Tropic.spot_intro q18 q50 20 q39 4887 rfl rfl) q409 q398 (Tropic.Mag.twoMark q18 (Scale.v G))) 3) _ (@Tropic.Mag.times q18 q50 _ _
                                        (@Tropic.Mag.weak q18 q50 _ q84 q39 _ (Tropic.spot_intro q18 q50 20 q39 4887 rfl rfl) q37 _ (Tropic.spot_intro q18 q50 17 q37 4887 rfl rfl) (Classical.byContradiction q426)
                                        (Tropic.Step.cmp_link _ q84 _ _ q409 q398) (Tropic.Mag.twoMark q18 (Scale.v G))) 3)) :); have q480 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q475 _ q477) _
                                        (Tropic.Mag.plus _ _ _ _ q478 _ q479) :); have q481 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q18 q50 1 q19 4887 rfl rfl) _ _
                                        (Tropic.spot_intro q18 q50 15 q8 4887 rfl rfl) q474 q63 _ q480 (@Tropic.checked q18 q50 _ 4887 rfl rfl) :); (Tropic.Mag.finish _ _ q481 :) :); have q483 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                        (Tropic.spot_intro q18 q50 26 q27 4887 rfl rfl) q482 :); have q484 := (Tropic.Lin.plus _ _ _ _ _ q53 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 26))) q483 :); have q488 := (fun
                                        (q29 : ¬Tropic.Promo q18 true q30 q28) => have q485 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q18 q50 35 q28 4887 rfl rfl) q29 :); have q486 := (Tropic.Lin.plus _ _ _ _
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 35))) q485 (Tropic.Pack.spot (Nat.pow 4887 9)) (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q93 q94) :); (Tropic.Lin.finish q18 q50 true q30 true
                                        (Tropic.Pack.spot (Nat.pow 4887 7)) (@Tropic.spot_intro q18 _ 7 q30 4887 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                        (Nat.pow 4887 35)) (Tropic.Pack.spot (Nat.pow 4887 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                        (Nat.pow 4887 9)) (Tropic.Pack.spot (Nat.pow 4887 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 26)))) (Tropic.Pack.plus
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 35))) (Tropic.Pack.spot (Nat.pow 4887 9)))) (Tropic.Lin.plus _ _ _ _ _ q484 _ q486) 0 (@Tropic.checked q18 q50 _ 4887 rfl rfl) (@Iff.mp _ _
                                        (Tropic.Op.ltNot q18 q49 q30) (@And.left _ _ (@Slack_growth _))) :) :); have q489 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q488) :); have q490 := (Tropic.Mag.weak _ _ _ q84 _ _
                                        (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl) _ _ (Tropic.spot_intro q18 q50 35 q28 4887 rfl rfl) q489 q62 (Tropic.Mag.twoMark q18 (Scale.v G)) :); have q491 := (Tropic.Mag.plus _ _ _ _
                                        (@Tropic.Mag.weak q18 q50 _ q84 _ _ (@Tropic.spot_intro q18 q50 8 _ 4887 rfl rfl) q30 _ (Tropic.spot_intro q18 q50 7 q30 4887 rfl rfl) (Tropic.Step.cost_ub _ _ q289)
                                        (@Tropic.Step.cmp_link q18 q84 q30 _ (@Tropic.Step.cost_lb q18 q30) q62) (Tropic.Mag.twoMark q18 (Scale.v G))) _ q490 :); have q492 := (Tropic.Mag.plus _ _ _ _
                                        (Tropic.Mag.plus _ _ _ _ q377 _ q362) _ q491 :); have q494 := (fun (q26 : ¬Tropic.Cmp q18 (Scale.v G) q19 q28) => have q493 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                        (@Tropic.spot_intro q18 _ 35 q28 4887 rfl rfl) _ _ (@Tropic.spot_intro q18 _ 1 q19 4887 rfl rfl) q26 (Tropic.Step.cmp_link _ q84 _ _ q489 q62) _ q492 (@Tropic.checked q18 q50 _ 4887 rfl rfl) :);
                                        (Tropic.Mag.finish _ _ q493 :) :); have q496 := (fun (q25 : Tropic.Cmp q18 (Scale.v G) q14 q19) => @Iff.mp _ (¬Tropic.Cmp q18 (Scale.v G) q19 q28) (@Iff.refl _) (@Tropic.Op.impApp _ _
                                        (@Scale.res_approx G q14) q25) (Classical.byContradiction q494) :); have q498 := (Tropic.Mag.weak q18 q50 (Scale.v G) (Scale.v G) q41 (Tropic.Pack.spot (Nat.pow 4887 23))
                                        (Tropic.spot_intro q18 q50 23 q41 4887 rfl rfl) q19 (Tropic.Pack.spot (Nat.pow 4887 1)) (Tropic.spot_intro q18 q50 1 q19 4887 rfl rfl) (@Scale.R.mod G q5) q270 (Tropic.Mag.rootMark q18
                                        (Scale.v G)) :); have q499 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q18 q50 _ _ (Tropic.Mag.negUnit _ _ _ q266)) _ q498 :); have q501 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q18 q50 _ _
                                        (@Tropic.Mag.strong q18 q50 _ _ q19 _ (Tropic.spot_intro q18 q50 1 q19 4887 rfl rfl) q14 _ (Tropic.spot_intro q18 q50 4 q14 4887 rfl rfl) q496 q63) 799) _ (Tropic.Mag.times _ _ _ _ q500 8) :);
                                        have q502 := (Tropic.Mag.plus _ _ _ _ q501 _ (@Tropic.Mag.plus q18 q50 _ _ (@Tropic.Mag.times q18 q50 _ _ (@Tropic.Mag.weak q18 q50 _ q84 q33 _ (Tropic.spot_intro q18 q50 6 q33 4887 rfl rfl) q3 _
                                        (Tropic.spot_intro q18 q50 5 q3 4887 rfl rfl) (Classical.byContradiction q260) q263 (Tropic.Mag.twoMark q18 (Scale.v G))) 8) _ (@Tropic.Mag.times q18 q50 _ _ (@Tropic.Mag.weak q18 q50 _ q84 q3 _
                                        (Tropic.spot_intro q18 q50 5 q3 4887 rfl rfl) q21 _ (Tropic.spot_intro q18 q50 11 q21 4887 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q24) q264 (Tropic.Mag.twoMark q18 (Scale.v G))) 8)) :);
                                        have q503 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q497 _ q499) _ q502 :); have q504 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q18 _ 1 q19 4887 rfl rfl) _ _
                                        (@Tropic.spot_intro q18 _ 4 q14 4887 rfl rfl) q496 q63 _ q503 (@Tropic.checked q18 q50 _ 4887 rfl rfl) :); (Tropic.Mag.finish _ _ q504 :) :); have q506 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                        (Tropic.spot_intro q18 q50 11 q21 4887 rfl rfl) q505 :); have q515 := (fun (q23 : ¬Tropic.Promo q18 true q3 q22) => have q507 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                        (Tropic.spot_intro q18 q50 10 q22 4887 rfl rfl) q23 :); have q508 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 11))) q506 (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 4887 10))) q507 :); have q509 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q18 _ _ q3 _ (@Tropic.Lin.radd q18 _ q22 _ (@Tropic.spot_intro q18 _ 10 q22 4887 rfl rfl) q21 _
                                        (@Tropic.spot_intro q18 _ 11 q21 4887 rfl rfl) q3 _ (@Tropic.spot_intro q18 _ 5 q3 4887 rfl rfl) (@Tropic.Op.subRow q18 q3 q21))) _ q508 :); (Tropic.Lin.finish q18 q50 true q3 true (Tropic.Pack.spot
                                        (Nat.pow 4887 5)) (@Tropic.spot_intro q18 _ 5 q3 4887 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4887 10)) (Tropic.Pack.spot (Nat.pow 4887 11)))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4887 10))))) q509 0
                                        (@Tropic.checked q18 q50 _ 4887 rfl rfl) q513 :) :); have q516 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q515) :); have q535 := (Tropic.Mag.plus _ _ _ _
                                        (Tropic.Mag.plus _ _ _ _ q377 _ q534) _ (@Tropic.Mag.plus q18 q50 _ _ q500 _ (@Tropic.Mag.plus q18 q50 _ _ (@Tropic.Mag.weak q18 q50 _ q84 q33 _ (Tropic.spot_intro q18 q50 6 q33 4887 rfl rfl) q3 _
                                        (Tropic.spot_intro q18 q50 5 q3 4887 rfl rfl) (Classical.byContradiction q260) q263 (Tropic.Mag.twoMark q18 (Scale.v G))) _ (@Tropic.Mag.weak q18 q50 _ q84 q3 _
                                        (Tropic.spot_intro q18 q50 5 q3 4887 rfl rfl) q22 _ (Tropic.spot_intro q18 q50 10 q22 4887 rfl rfl) q516 q264 (Tropic.Mag.twoMark q18 (Scale.v G))))) :); have q537 := (fun (q20 : ¬Tropic.Cmp q18
                                        (Scale.v G) q19 q22) => have q536 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q18 _ 10 q22 4887 rfl rfl) _ _ (@Tropic.spot_intro q18 _ 1 q19 4887 rfl rfl) q20
                                        (Tropic.Step.cmp_link _ q84 _ _ q516 q264) _ q535 (@Tropic.checked q18 q50 _ 4887 rfl rfl) :); (Tropic.Mag.finish _ _ q536 :) :); have q539 := (fun (q16 : Tropic.Cmp q18 (Scale.v G) q3 q19) =>
                                        @Iff.mp _ (¬Tropic.Cmp q18 (Scale.v G) q19 q22) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q3) q16) (Classical.byContradiction q537) :); have q572 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                        (@Tropic.spot_intro _ _ 1 _ 4887 rfl rfl) _ _ (@Tropic.spot_intro _ _ 5 q3 4887 rfl rfl) q539 q63 _ q571 (@Tropic.checked q18 q50 _ 4887 rfl rfl) :); (Tropic.Mag.finish _ _ q572 :)
                                      exact Classical.byContradiction q573)
  have last : 0 ≤ d rounds := by
    unfold d weight; (suffices q0 : ∀ (i : NSA.Obj.El Stream), @LE.le (Scale.R G) _ 0 (@ravg G Flip weight._proof_3 weight._proof_4 (fun (b : NSA.Obj.El Flip) => @d2 G κ C V World bill._proof_1 bill._proof_2 (Y rounds i
                        (S ∪ road rounds i b)) (Y rounds i (T ∪ road rounds i b)))) from (by
                         set_option backward.isDefEq.respectTransparency false in
                         have q1 := @instAirProdObj _ _ (@instAirOfSmallRoot _ instSmallRootSize) (@instAirOfSmallRoot _ instSmallRootSize)
                         have q2 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ instSmallRootTime q1)
                         have q3 := @instHFiniteProdObj _ _ (instHFiniteHFin (short + 1)) (instHFiniteHFin (short + 1))
                         have q4 := @instHFiniteArr _ _ (instHFiniteHFin rounds) q3
                         have q5 := @instNonemptyElProdObj _ _ instNonemptyElSize instNonemptyElSize
                         have q6 := @instNonemptyElArr (HFin rounds) _ q5
                         have q7 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif Stream)) q2
                         have q8 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q7) 0 rfl
                         have q14 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                         have q15 := @instAirArrOfSmallRoot _ _ instSmallRootTime (@instAirOfSmallRoot _ q14)
                         have q19 := @instHFiniteArr _ _ (instHFiniteHFin rounds) (@instHFiniteFixedOfFinite _ Bool.instFinite)
                         have q33 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                         have q34 := @instAirArrOfSmallRoot _ _ instSmallRootCol (@instAirOfSmallRoot _ q14)
                         have q35 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q33 q34)
                         have q39 := @instNonemptyElProdObj _ _ (@tape_nonempty Col Row) (@tape_nonempty Col Row)
                         have q48 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2)))
                         have q60 := @testable_prod _ _ q35 q35
                         have q62 := fun (q9 : Probe) (q10 : NSA.Obj.El q9.obj → NSA.Obj.El Stream) (q11 : Plot q10) => have q12 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Flip q9 :); have q16 := (fun
                           (q13 : NSA.Obj.El q9.obj) => @instTestableOfAir _ q15 :); have q17 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q9) q12) q16 (plot_proof q16) :); have q20 := (plot_proof (fun
                           (q18 : NSA.Obj.El q9.obj) => q19) :); have q21 := (@Plot.app _ _ _ _ _ _ _ _ q17 (fun (q18 : NSA.Obj.El q9.obj) => q19) q20 :); have q23 := (fun (q22 : NSA.Obj.El q9.obj) => @packet_nonempty (HFin rounds) :);
                           have q24 := (@Plot.app _ _ _ _ _ _ _ _ q21 q23 (plot_proof q23) :); have q59 := (fun (q25 : Probe) (q26 : NSA.Obj.El (Arr q25.obj q9.obj)) (q27 : NSA.Obj.El q25.obj → NSA.Obj.El Flip) (q28 : Plot q27) =>
                           have q29 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q25 :); have q30 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) World q25 :); have q31 := (Plot.app (Plot.app
                           (@legal_d2 G κ C q25) q29) q30 :); have q36 := (fun (q32 : NSA.Obj.El q25.obj) => @testable_prod _ _ q35 q35 :); have q37 := (@Plot.app _ _ _ _ _ _ _ _ q31 q36 (plot_proof q36) :); have q40 := (plot_proof (fun
                           (q38 : NSA.Obj.El q25.obj) => q39) :); have q41 := (@Plot.app _ _ _ _ _ _ _ _ q37 (fun (q38 : NSA.Obj.El q25.obj) => q39) q40 :); have q42 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) rounds q25 :);
                           have q43 := (Plot.app (@legal_ieval_const q25.obj q9.obj q26 q25) (plot_id q25) :); have q44 := (Plot.app (Plot.app (ly q25) q42) (Plot.app (Plot.asLegal q11 q25) q43) :); have q47 := (fun
                           (q45 : NSA.Obj.El q25.obj) => @HFinset.instUnionEl._proof_1 Col S (road rounds (q10 (ieval q26 q45)) (q27 q45)) :); have q49 := (@legal_auto _ _ _ q48 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
                           Finset ρ.2) (HFinset Col) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Col) S) q25 :); have q50 := (Plot.app (Plot.app (legal_road q25) q42) (Plot.app
                           (Plot.asLegal q11 q25) q43) :); have q51 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.1.2) q49 (Plot.app q50 q28) :); have q52 := (Plot.app q44 (@Transfer.Prog.plot_read _ _ _ _ _ _ q47 q51) :);
                           have q55 := (fun (q53 : NSA.Obj.El q25.obj) => @HFinset.instUnionEl._proof_1 Col T (road rounds (q10 (ieval q26 q53)) (q27 q53)) :); have q56 := (@legal_auto _ _ _ q48 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                           (fun ρ => Finset ρ.2) (HFinset Col) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Col) T) q25 :); have q57 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.1.2) q56
                           (Plot.app q50 q28) :); have q58 := (Plot.app q44 (@Transfer.Prog.plot_read _ _ _ _ _ _ q55 q57) :); (Plot.app (Plot.app q41 q52) q58 :) :); have q61 := (@plot_fun q9 (fun i => NSA.Obj.El Flip) (fun i x =>
                           Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn Flip) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i b => d2 (Y rounds (q10 i) (S ∪ road rounds
                           (q10 i) b)) (Y rounds (q10 i) (T ∪ road rounds (q10 i) b))) q59 :); (Plot.app q24 q61 :)
                         have q63 := @packet_nonempty (HFin rounds)
                         have q64 := @legal_fun (NSA.Obj.El Stream) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn Stream) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
                           ravg fun b => d2 (Y rounds i (S ∪ road rounds i b)) (Y rounds i (T ∪ road rounds i b))) q62
                         have q65 := @instModMassMeasure Stream G (HDist.unif Stream)
                         have q66 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Stream) ravg (instSummatorRElReval (HDist.measure (HDist.unif Stream))) (fun i => ravg fun b => d2 (Y rounds i (S ∪ road rounds i b)) (Y rounds i
                           (T ∪ road rounds i b))) q64
                         have q67 := @instSupportSupp Stream (HDist.measure (HDist.unif Stream))
                         have q68 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q7 q65 _ q67
                         have q69 := @Scale.instIsStrictOrderedRingR G
                         exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q8 q66 True.intro q0)); intro; 
                                       (suffices q0 : (by rename_i qi1; exact (∀ (i : NSA.Obj.El Flip), @LE.le (Scale.R G) _ 0 (@d2 G κ C V World bill._proof_1 bill._proof_2 (Y rounds qi1 (S ∪ road rounds qi1 i)) (Y rounds qi1
                                                            (T ∪ road rounds qi1 i)))) : Prop) from (by
                                           rename_i qi1
                                           set_option backward.isDefEq.respectTransparency false in
                                           have q1 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                                           have q2 := @instAirArrOfSmallRoot _ _ instSmallRootTime (@instAirOfSmallRoot _ q1)
                                           have q3 := @instHFiniteArr _ _ (instHFiniteHFin rounds) (@instHFiniteFixedOfFinite _ Bool.instFinite)
                                           have q4 := @packet_nonempty (HFin rounds)
                                           have q5 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif Flip)) (@instTestableOfAir _ q2)
                                           have q6 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q5) 0 rfl
                                           have q13 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                                           have q14 := @instAirArrOfSmallRoot _ _ instSmallRootCol (@instAirOfSmallRoot _ q1)
                                           have q15 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q13 q14)
                                           have q19 := @instNonemptyElProdObj _ _ (@tape_nonempty Col Row) (@tape_nonempty Col Row)
                                           have q27 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2)))
                                           have q38 := fun (q7 : Probe) (q8 : NSA.Obj.El q7.obj → NSA.Obj.El Flip) (q9 : Plot q8) => have q10 := (Plot.app (@legal_d2 G κ C q7) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q7) :);
                                             have q11 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) World q7 :); have q16 := (fun (q12 : NSA.Obj.El q7.obj) => @testable_prod _ _ q15 q15 :);
                                             have q17 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q10 q11) q16 (plot_proof q16) :); have q20 := (plot_proof (fun (q18 : NSA.Obj.El q7.obj) => q19) :); have q21 := (@Plot.app _ _ _ _ _ _ _ _ q17
                                             (fun (q18 : NSA.Obj.El q7.obj) => q19) q20 :); have q22 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) rounds q7 :); have q23 := (@legal_auto _ _ _ (NSA.instAllLegalEl Stream) qi1 q7 :);
                                             have q26 := (fun (q24 : NSA.Obj.El q7.obj) => @HFinset.instUnionEl._proof_1 Col S (road rounds qi1 (q8 q24)) :); have q28 := (@legal_auto _ _ _ q27 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                                             (fun ρ => Finset ρ.2) (HFinset Col) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Col) S) q7 :); have q29 := (Plot.app (Plot.app (Plot.app
                                             (legal_road q7) q22) q23) q9 :); have q30 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.1.2) q28 q29 :); have q31 := (Plot.app (Plot.app (Plot.app (ly q7) q22) q23)
                                             (@Transfer.Prog.plot_read _ _ _ _ _ _ q26 q30) :); have q34 := (fun (q32 : NSA.Obj.El q7.obj) => @HFinset.instUnionEl._proof_1 Col T (road rounds qi1 (q8 q32)) :);
                                             have q35 := (@legal_auto _ _ _ q27 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Col) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                             (GermKit.U.standard Type) Transfer.Prog.empty Col) T) q7 :); have q36 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.1.2) q35 q29 :); have q37 := (Plot.app (Plot.app (Plot.app (ly q7) q22) q23)
                                             (@Transfer.Prog.plot_read _ _ _ _ _ _ q34 q36) :); (Plot.app (Plot.app q21 q31) q37 :)
                                           have q39 := @testable_prod _ _ q15 q15
                                           have q40 := @legal_fun (NSA.Obj.El Flip) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn Flip) (fun x =>
                                             Scale.instLawRWitnessInternalSpaceDyn G) (fun i => d2 (Y rounds qi1 (S ∪ road rounds qi1 i)) (Y rounds qi1 (T ∪ road rounds qi1 i))) q38
                                           have q41 := @instModMassMeasure Flip G (HDist.unif Flip)
                                           have q42 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Flip) ravg (instSummatorRElReval (HDist.measure (HDist.unif Flip))) (fun i => d2 (Y rounds qi1 (S ∪ road rounds qi1 i)) (Y rounds qi1
                                             (T ∪ road rounds qi1 i))) q40
                                           have q43 := @instSupportSupp Flip (HDist.measure (HDist.unif Flip))
                                           have q44 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q5 q41 _ q43
                                           have q45 := @Scale.instIsStrictOrderedRingR G
                                           exact @Sums.pointwise _ _ _ _ _ _ false
                                             (Attains.instAscendLe ravg false) _ _ _ _ q6 q42 True.intro q0)); intro; exact d2_nn (by (rename_i p4_1 p4_2; exact fun I => Plot.app (Plot.app (Plot.app (ly I) (legal_auto rounds I)) (legal_auto p4_1 I)) (legal_auto (S ∪ road rounds p4_1 p4_2) I))) (by (rename_i p4_1 p4_2; exact fun I => Plot.app (Plot.app (Plot.app (ly I) (legal_auto rounds I)) (legal_auto p4_1 I)) (legal_auto (T ∪ road rounds p4_1 p4_2) I)))
  have p : 0 < G.res (hcard Time) := by (set_option backward.isDefEq.respectTransparency false in
                                         let q2 : (Hy ℝ) := hnatCast (hcard Time)
                                         let q3 := Scale.res G q2
                                         have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                         let q7 := Tropic.Step.one q6
                                         let q9 := Slack 700000000
                                         have q11 := fun (q8 : Tropic.Good q6 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q6 true true q9) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q9) (@And.left _ _ (@Slack_growth _))
                                           (Tropic.Step.of_zero q6 q9 true q8)
                                         have q12 := Tropic.Step.cmp_link q6 (Scale.v root) q9 q7 (@And.right _ _ (@SlackS_cmp _)) q11
                                         let q13 := q2 - Scale.R.val q3
                                         let q14 := Tropic.Step.cost q6 (hnatCast Current.base)
                                         let q15 : (Hy ℝ) := hnatCast Current.base ^ 50
                                         let q16 := Tropic.Step.cost q6 (Scale.v root)
                                         have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                         let q18 : (Tropic.Basis q6) := { base := 209, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q13) fun h => q7) (Tropic.fork q6 2 (fun h => q14) fun h =>
                                                                            hnatCast Current.base)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q15) fun h => q2) (Tropic.fork q6 6 (fun h => Tropic.Op.sub q6 q2 (hnatCast rounds)) fun h =>
                                                                            hnatCast rounds))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Tropic.Op.sub q6 (hnatCast rounds) q15) fun h => Tropic.Op.sub q6
                                           (hnatCast Current.base) q9) (Tropic.fork q6 10 (fun h => q9) fun h => q16)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Scale.v root) fun h => 2) (Tropic.fork q6 14 (fun h => Tropic.Op.sub q6 2
                                           (Scale.v root)) (Tropic.fork q6 15 (fun h => Tropic.Step.cost q6 q9) fun h => Scale.R.val q3)))) }
                                         have q19 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q18 1 q7 209 rfl rfl)
                                         have q20 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q19)
                                         have q21 := Tropic.spot_intro q6 q18 3 (hnatCast Current.base) 209 rfl rfl
                                         let q23 := Tropic.Step.two q6
                                         have q24 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 9 _ 209 rfl rfl) q9 _
                                           (Tropic.spot_intro q6 q18 10 q9 209 rfl rfl) _ _ q21 (@Tropic.Op.subRow q6 _ q9)))
                                         have q25 := Tropic.spot_intro q6 q18 9 (Tropic.Op.sub q6 (hnatCast Current.base) q9) 209 rfl rfl
                                         have q26 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q9) base_cast)
                                         have q29 := fun (q22 : ¬Tropic.Cmp q6 q23 q9 (hnatCast Current.base)) => have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 209 3)))
                                           (Tropic.Lin.ofSmall _ _ true _ true _ _ q21 q22) (Tropic.Pack.spot (Nat.pow 209 9)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q25 q26) :);
                                           (Tropic.Lin.finish q6 q18 true q9 true (Tropic.Pack.spot (Nat.pow 209 10)) (Tropic.spot_intro q6 q18 10 q9 209 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 209 9)) (Tropic.Pack.spot (Nat.pow 209 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 209 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 209 3))) (Tropic.Pack.spot (Nat.pow 209 9)))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q27) 0 (@Tropic.checked q6 q18 _ 209 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q9)
                                           (@And.left _ _ (@Slack_growth _))) :)
                                         have q30 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q11
                                         have q31 := Tropic.spot_intro q6 q18 12 (Scale.v root) 209 rfl rfl
                                         have q33 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q6 q18 _ (@Tropic.Lin.rscale q6 q18 _ _ (@Tropic.spot_intro q6 q18 13 _ 209 rfl rfl) q7 _
                                           (Tropic.spot_intro q6 q18 1 q7 209 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 14 _ 209 rfl rfl) _ _ q31 _ _
                                           (@Tropic.spot_intro q6 q18 13 _ 209 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
                                         have q34 := Tropic.spot_intro q6 q18 14 (Tropic.Op.sub q6 2 (Scale.v root)) 209 rfl rfl
                                         have q35 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 (Scale.v root))) (Tropic.Op.leSub q6 2 (Scale.v root)) (Scale.two_le (SlackS 700000000))
                                         have q38 := fun (q32 : ¬Tropic.Promo q6 true q7 (Scale.v root)) => have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 209 12)))
                                           (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q31 q32) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 209 14))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q34 q35) :);
                                           (Tropic.Lin.finish q6 q18 true q7 true (Tropic.Pack.spot (Nat.pow 209 1)) (Tropic.spot_intro q6 q18 1 q7 209 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                              (Tropic.Pack.spot (Nat.pow 209 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 209 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 209 14))
                                              (Tropic.Pack.spot (Nat.pow 209 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 209 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 209 12))) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 209 14))))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q36) 1 (@Tropic.checked q6 q18 _ 209 rfl rfl) (Tropic.Step.pos_one q6) :)
                                         have q39 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q38)
                                         have q40 := Tropic.Mag.weak _ _ _ _ _ _ q31 _ _ (Tropic.spot_intro q6 q18 1 q7 209 rfl rfl) u (Tropic.Step.cmp_link _ q23 _ _ q39 q12) (Tropic.Mag.rootMark q6 (Scale.v G))
                                         have q43 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 509999999) q9 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                         have q44 := Tropic.Mag.ofUnit _ _ (Q 509999999) _ (Tropic.Mag.negUnit _ _ _ q19)
                                         have q49 := Tropic.Mag.ofUnit _ _ (Q 509999999) _ q19
                                         have q51 := fun (q42 : Tropic.Cmp q6 q23 (Tropic.Step.cost q6 q9) q7) => have q45 := (Tropic.Mag.plus _ _ _ _ q44 _ (@Tropic.Mag.weak q6 q18 _ q23 _ _
                                           (@Tropic.spot_intro q6 q18 15 _ 209 rfl rfl) q7 _ (Tropic.spot_intro q6 q18 1 q7 209 rfl rfl) q42 (@Tropic.Step.cmp_link q6 q23 q9 _ (@Tropic.Step.cost_lb q6 q9) q11)
                                           (@Tropic.Mag.twoMark q6 _)) :); have q46 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 q18 15 _ 209 rfl rfl) _ q45 (@Tropic.checked q6 q18 _ 209 rfl rfl) :);
                                           have q47 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q18 15 _ 209 rfl rfl) q46 :); have q48 := (Tropic.Mag.plus _ _ _ _ q47 _ (@Tropic.Mag.weak q6 q18 _ q23 q9 _
                                           (Tropic.spot_intro q6 q18 10 q9 209 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 15 _ 209 rfl rfl) (@Tropic.Step.cost_lb q6 q9) q11 (@Tropic.Mag.twoMark q6 _)) :);
                                           have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 1 q7 209 rfl rfl) _ _ (Tropic.spot_intro q6 q18 10 q9 209 rfl rfl) q43 q12 _ (Tropic.Mag.plus _ _ _ _ q49 _ q48)
                                           (@Tropic.checked q6 q18 _ 209 rfl rfl) :); (Tropic.Mag.finish _ _ q50 :)
                                         have q52 := Tropic.Mag.ofUnit _ _ q23 _ (Tropic.Mag.negUnit _ _ _ q19)
                                         have q55 := fun (q53 : Tropic.Good q6 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q53)
                                         have q64 := fun (q41 : Tropic.Cmp q6 q23 q16 q7) => have q56 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 11 q16 209 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 q7 209 rfl rfl) q41 q55
                                           (Tropic.Mag.rootMark q6 q23) :); have q57 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q18 11 q16 209 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q52 _ q56)
                                           (@Tropic.checked q6 q18 _ 209 rfl rfl) :); have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 10 q9 209 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 q7 209 rfl rfl) (@And.right _ _
                                           (@SlackS_cmp _)) q11 q57 :); have q59 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q18 q23 q23 _ _ (@Tropic.spot_intro q6 q18 15 _ 209 rfl rfl) q9 _ (Tropic.spot_intro q6 q18 10 q9 209 rfl rfl)
                                           (@Tropic.Step.cost_ub q6 q9 q51) (@Tropic.Step.cmp_link q6 q23 q9 _ (@Tropic.Step.cost_lb q6 q9) q11) (@Tropic.Mag.rootMark q6 q23)) _ q58 :); have q60 := (Tropic.Mag.forceMark _ _ _ _ _
                                           (@Tropic.spot_intro q6 q18 15 _ 209 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q52 _ q59) (@Tropic.checked q6 q18 _ 209 rfl rfl) :); have q61 := (Tropic.Mag.marked _ _ _ _ _
                                           (@Tropic.spot_intro q6 q18 15 _ 209 rfl rfl) q60 :); have q62 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q23 _ q19) _ q61 :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                           (Tropic.spot_intro q6 q18 1 q7 209 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 15 _ 209 rfl rfl) q51 q12 _ q62 (@Tropic.checked q6 q18 _ 209 rfl rfl) :); (Tropic.Mag.finish _ _ q63 :)
                                         have q65 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q6 q18 11 q16 209 rfl rfl) _ _ q31 (Tropic.Step.cost_ub _ _ q64) q55 (Tropic.Mag.twoMark q6 (Scale.v G))
                                         have q66 := Tropic.Mag.plus _ _ _ _ q20 _ (Tropic.Mag.plus _ _ _ _ q40 _ q65)
                                         have q67 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q18 11 q16 209 rfl rfl) _ q66 (@Tropic.checked q6 q18 _ 209 rfl rfl)
                                         have q68 := Tropic.Mag.weak _ _ _ _ _ _ q21 _ _ (Tropic.spot_intro q6 q18 1 q7 209 rfl rfl) (@And.right _ _ root_cmp) q30 q67
                                         have q69 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q20 49) _ (Tropic.Mag.times _ _ _ _ q68 50)
                                         have q71 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzPlus q6 q18 _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 6 _ 209 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 7 _ 209 rfl rfl) q2 _
                                           (Tropic.spot_intro q6 q18 5 q2 209 rfl rfl) (@Tropic.Op.subRow q6 q2 _)) _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 8 _ 209 rfl rfl) q15 _
                                           (Tropic.spot_intro q6 q18 4 q15 209 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 7 _ 209 rfl rfl) (@Tropic.Op.subRow q6 _ q15)))
                                         have q72 := Tropic.spot_intro q6 q18 6 (Tropic.Op.sub q6 q2 (hnatCast rounds)) 209 rfl rfl
                                         have q73 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q2 _) time_card)
                                         have q74 := Tropic.Lin.plus _ _ _ _ _ q71 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 209 6))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q72 q73)
                                         have q76 := Tropic.spot_intro q6 q18 8 (Tropic.Op.sub q6 (hnatCast rounds) q15) 209 rfl rfl
                                         have q77 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q15) rounds_cast)
                                         have q81 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 _ _ q72 _ _ (@Tropic.spot_intro q6 q18 7 _ 209 rfl rfl) q2 _ (Tropic.spot_intro q6 q18 5 q2 209 rfl rfl)
                                           (@Tropic.Op.subRow q6 q2 _))) _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 _ _ q76 q15 _ (Tropic.spot_intro q6 q18 4 q15 209 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 7 _ 209 rfl rfl)
                                           (@Tropic.Op.subRow q6 _ q15)))
                                         have q84 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q2 _) time_card)
                                         have q85 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q15) rounds_cast)
                                         have q86 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 209 6)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q72 q84) (Tropic.Pack.spot (Nat.pow 209 8)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q76 q85)
                                         have q89 := fun (q87 : Tropic.Good q6 true true q15) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q11 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q15 49 rfl)
                                           (@Tropic.Step.sign_zero q6 q15 (@Tropic.Step.pow_even q6 _ q15 25 rfl) q87))
                                         have q91 := fun (q80 : ¬Tropic.Cmp q6 q23 q15 q2) => have q82 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q18 5 q2 209 rfl rfl) q80 :); have q83 := (Tropic.Lin.plus _ _ _ _ _
                                           (Tropic.Lin.ofZero _ _ true q15 _ q81) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 209 5))) q82 :);
                                           (Tropic.Lin.finish q6 q18 true q15 true (Tropic.Pack.spot (Nat.pow 209 4)) (Tropic.spot_intro q6 q18 4 q15 209 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 209 6)) (Tropic.Pack.spot (Nat.pow 209 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 209 5))))) (Tropic.Pack.swap
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 209 8)) (Tropic.Pack.spot (Nat.pow 209 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 209 7)))))) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 209 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 209 6)) (Tropic.Pack.spot (Nat.pow 209 8)))) (Tropic.Lin.plus _ _ _ _ _ q83 _ q86) 0
                                              (@Tropic.checked q6 q18 _ 209 rfl rfl) q89 :)
                                         have q94 := fun (q92 : Tropic.Good q6 false false q15) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q11 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q15 49 rfl) q92)
                                         have q97 := fun (q79 : Tropic.Good q6 true true q2) => have q95 := (Tropic.Step.sign_zero q6 q2 (trop_hnatCast (hcard Time)) q79 :);
                                           (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q91) q94 q95 :)
                                         have q99 := fun (q70 : ¬Tropic.Cmp q6 q23 q2 q15) => have q75 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q18 4 q15 209 rfl rfl) q70 :); have q78 := (Tropic.Lin.plus _ _ _ _
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 209 4))) q75 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 209 8))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q76 q77) :);
                                           (Tropic.Lin.finish q6 q18 true q2 true (Tropic.Pack.spot (Nat.pow 209 5)) (Tropic.spot_intro q6 q18 5 q2 209 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 209 6)) (Tropic.Pack.spot (Nat.pow 209 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 209 5)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 209 8)) (Tropic.Pack.spot (Nat.pow 209 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 209 7))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 209 6))))
                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 209 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 209 8))))) (Tropic.Lin.plus _ _ _ _ _ q74 _ q78) 0
                                              (@Tropic.checked q6 q18 _ 209 rfl rfl) q97 :)
                                         have q100 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q91) q94
                                         have q101 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 5 q2 209 rfl rfl) _ _ (Tropic.spot_intro q6 q18 4 q15 209 rfl rfl) (Classical.byContradiction q99) q100 (Tropic.Mag.twoMark q6
                                           (Scale.v G))
                                         have q102 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q18 _ _ (@Tropic.Mag.ofPow q6 q18 _ _ q21 q15 _ (@Tropic.spot_intro q6 q18 4 q15 209 rfl rfl) 50 rfl q30)) _ q101
                                         have q104 := fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q2 q7) => have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 1 q7 209 rfl rfl) _ _
                                           (@Tropic.spot_intro q6 _ 5 q2 209 rfl rfl) q4 q12 _ (Tropic.Mag.plus _ _ _ _ q69 _ q102) (@Tropic.checked q6 q18 _ 209 rfl rfl) :); (Tropic.Mag.finish _ _ q103 :)
                                         have q105 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q104)
                                         have q106 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q13) (@Iff.refl _) q105
                                         have q108 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzPlus q6 q18 _ (@Tropic.Lin.radd q6 q18 q13 _ (@Tropic.spot_intro q6 q18 0 q13 209 rfl rfl) _ _
                                           (@Tropic.spot_intro q6 q18 16 _ 209 rfl rfl) q2 _ (Tropic.spot_intro q6 q18 5 q2 209 rfl rfl) (@Tropic.Op.subRow q6 q2 _)) _ q81)
                                         have q109 := Tropic.spot_intro q6 q18 16 (Scale.R.val q3) 209 rfl rfl
                                         have q120 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q6 q18 2 q14 209 rfl rfl)
                                         have q124 := fun (q122 : Tropic.Good q6 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q122)
                                         have q134 := fun (q121 : Tropic.Cmp q6 q23 q14 q7) => have q125 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 2 q14 209 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 q7 209 rfl rfl) q121 q124
                                           (Tropic.Mag.rootMark q6 q23) :); have q126 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q18 2 q14 209 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q52 _ q125)
                                           (@Tropic.checked q6 q18 _ 209 rfl rfl) :); have q127 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q6 q18 2 q14 209 rfl rfl) q126 :); have q128 := (Tropic.Mag.plus _ _ _ _
                                           (@Tropic.Mag.weak q6 q18 q23 q23 _ _ (@Tropic.spot_intro q6 q18 15 _ 209 rfl rfl) q9 _ (Tropic.spot_intro q6 q18 10 q9 209 rfl rfl) (@Tropic.Step.cost_ub q6 q9 q51)
                                           (@Tropic.Step.cmp_link q6 q23 q9 _ (@Tropic.Step.cost_lb q6 q9) q11) (Tropic.Mag.rootMark q6 q23)) _ q127 :); have q129 := (Tropic.Mag.plus _ _ _ _ q128 _ (@Tropic.Mag.plus q6 q18 q23 _
                                           (@Tropic.Mag.weak q6 q18 q23 q23 _ _ q21 q14 _ (Tropic.spot_intro q6 q18 2 q14 209 rfl rfl) (@Tropic.Step.cost_lb q6 _) q30 (Tropic.Mag.rootMark q6 q23)) _ (@Tropic.Mag.weak q6 q18 q23 q23 q9 _
                                           (Tropic.spot_intro q6 q18 10 q9 209 rfl rfl) _ _ q21 (Classical.byContradiction q29) q11 (Tropic.Mag.rootMark q6 q23))) :); have q130 := (Tropic.Mag.forceMark _ _ _ _ _
                                           (@Tropic.spot_intro q6 q18 15 _ 209 rfl rfl) _ q129 (@Tropic.checked q6 q18 _ 209 rfl rfl) :); have q131 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q18 15 _ 209 rfl rfl) q130 :);
                                           have q132 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q23 _ q19) _ q131 :); have q133 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 1 q7 209 rfl rfl) _ _
                                           (@Tropic.spot_intro q6 q18 15 _ 209 rfl rfl) q51 q12 _ q132 (@Tropic.checked q6 q18 _ 209 rfl rfl) :); (Tropic.Mag.finish _ _ q133 :)
                                         have q135 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q6 q18 2 q14 209 rfl rfl) _ _ q21 (Tropic.Step.cost_ub _ _ q134) q124 (Tropic.Mag.twoMark q6 (Scale.v G))
                                         have q136 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q120 50) _ (Tropic.Mag.times _ _ _ _ q135 50)
                                         have q137 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 4 q15 209 rfl rfl) _ _ (Tropic.spot_intro q6 q18 5 q2 209 rfl rfl) (Classical.byContradiction q91) q94 (Tropic.Mag.twoMark q6
                                           (Scale.v G))
                                         have q148 := Tropic.checked q6 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 209 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 209 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 209 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 209 2)) 50) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 209 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 209 2)))) 50))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 209 3)) 50)
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 209 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 209 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 209 4))))
                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 209 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 209 5)))))))) 209 rfl rfl
                                         have q150 := fun (q1 : ¬0 < q3) => have q112 := (fun (q110 : ¬Tropic.Good q6 true true (Scale.R.val q3)) => q1 (@Iff.mpr _ _ (@RTrop.lt G _ q3) (@Iff.mpr _ _ (@Tropic.Op.ltNot q6 _ _) q110)) :);
                                           have q113 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q109 (Classical.byContradiction q112) :); have q114 := (Tropic.Lin.plus _ _ _ _ _ q108 (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 209 16))) q113 :); have q118 := (fun (q107 : ¬Tropic.Promo q6 true q15 q13) => have q115 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q13 209 rfl rfl) q107 :);
                                           have q116 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 209 0))) q115 _ q86 :); (Tropic.Lin.finish q6 q18 true q15 true (Tropic.Pack.spot (Nat.pow 209 4))
                                           (Tropic.spot_intro q6 q18 4 q15 209 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 209 0)) (Tropic.Pack.spot
                                           (Nat.pow 209 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 209 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 209 6))
                                           (Tropic.Pack.spot (Nat.pow 209 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 209 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 209 8))
                                           (Tropic.Pack.spot (Nat.pow 209 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 209 7))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 209 16)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 209 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 209 6)) (Tropic.Pack.spot (Nat.pow 209 8))))) (Tropic.Lin.plus _ _ _ _ _ q114 _ q116) 0
                                           (@Tropic.checked q6 q18 _ 209 rfl rfl) q89 :) :); have q119 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q118) :); have q139 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q109
                                           (Classical.byContradiction q112) :); have q144 := (fun (q138 : ¬Tropic.Cmp q6 q23 q2 q13) => have q140 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                           (Tropic.spot_intro q6 q18 0 q13 209 rfl rfl) q138 :); have q141 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 209 16))) q139 (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 209 0))) q140 :); have q142 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q18 _ q2 _ (@Tropic.Lin.radd q6 q18 q13 _ (Tropic.spot_intro q6 q18 0 q13 209 rfl rfl) _ _ q109 q2 _
                                           (Tropic.spot_intro q6 q18 5 q2 209 rfl rfl) (@Tropic.Op.subRow q6 q2 _))) _ q141 :); (Tropic.Lin.finish q6 q18 true q2 true (Tropic.Pack.spot (Nat.pow 209 5))
                                           (Tropic.spot_intro q6 q18 5 q2 209 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 209 0)) (Tropic.Pack.spot (Nat.pow 209 16))) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 209 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 209 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 209 0))))) q142 0
                                           (@Tropic.checked q6 q18 _ 209 rfl rfl) q97 :) :); have q145 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 5 q2 209 rfl rfl) _ _ (Tropic.spot_intro q6 q18 0 q13 209 rfl rfl)
                                           (Classical.byContradiction q144) q100 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q146 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q18 _ _ (@Tropic.Mag.negUnit q6 q18 _
                                           (@Tropic.Mag.ofPow q6 q18 _ _ q21 q15 _ (Tropic.spot_intro q6 q18 4 q15 209 rfl rfl) 50 rfl q30))) _ (Tropic.Mag.plus _ _ _ _ q137 _ q145) :); have q147 := (Tropic.Mag.plus _ _ _ _
                                           (Tropic.Mag.plus _ _ _ _ q20 _ q136) _ q146 :); have q149 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q13 209 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 q7 209 rfl rfl) q106
                                           (Tropic.Step.cmp_link _ q23 _ _ q119 q94) _ q147 q148 :); (Tropic.Mag.finish _ _ q149 :)
                                         exact Classical.byContradiction q150)
  rw [← mul_le_mul_iff_right₀ p, flatten (l := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_billAvg J) (legal_auto V J)) (ly J)) ‹Plot x›) (legal_auto S J)) (legal_auto T J)) _]
  suffices Scale.sum (fun i => billAvg Y i S T) ≤ G.res (hcard Time) * (16*fee r) -
      4 * (d rounds - d 0) by
    refine this.trans ((sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_sub last start)
      (by norm_num : (0:G.R) ≤ 4)) _).trans ?_)
    unfold fee; (set_option backward.isDefEq.respectTransparency false in
                 let q2 : (Hy ℝ) := hnatCast (hcard Time)
                 let q3 := Scale.res G q2
                 have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
                 let q5 : (Hy ℝ) := hnatCast cols
                 let q6 := Scale.res G q5
                 let q7 := r / q6 ^ 10
                 let q8 := 16 * q7
                 let q9 := q3 * q8
                 have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                 let q11 : (Hy ℝ) := hnatCast Current.base
                 let q12 := Scale.res G q11
                 let q13 := 4 * (0 - q12 ^ 4 * r)
                 let q14 := r / q12 ^ 45
                 have q16 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                 let q17 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q16 }
                 let q18 := Tropic.Step.one q17
                 let q20 := Scale.R.val q3
                 let q21 := q2 - q20
                 let q26 := Slack 700000000
                 let q27 := Tropic.Step.zero q17
                 have q29 := fun (q25 : Tropic.Good q17 false false q26) => @Iff.mp (0 < q26) (¬Tropic.Good q17 true true q26) (Tropic.Op.ltNot q17 q27 q26) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q17 q26 true q25)
                 have q30 := Tropic.Step.cmp_link q17 (Scale.v root) q26 q18 (@And.right _ _ (@SlackS_cmp _)) q29
                 let q31 := Tropic.Step.cost q17 (Scale.v root)
                 let q32 := Tropic.Step.cost q17 q11
                 let q33 := q11 ^ 50
                 have q34 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                 let q35 : (Hy ℝ) := hnatCast rounds
                 let q36 := Scale.R.val q12
                 let q37 := q11 - q36
                 let q38 := Scale.R.val q9 - Scale.R.val q13
                 let q39 := q20 * Scale.R.val q14
                 let q40 := Tropic.Op.sub q17 q38 q39
                 let q41 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 16) (Scale.R.val q7)
                 let q42 := Scale.R.val r / Scale.R.val (q6 ^ 10)
                 let q43 := q20 * Scale.R.val q8
                 let q44 := q36 ^ 45
                 let q45 := Tropic.Op.inv q17 q44
                 let q46 := Scale.R.val r / Scale.R.val (q12 ^ 45)
                 let q47 := @Scale.R.val G 0
                 let q48 := q47 - Scale.R.val r
                 let q49 := Scale.R.val q6
                 let q50 := q49 ^ 10
                 let q51 := q11 ^ 100
                 let q52 := q5 - q49
                 let q53 := Scale.R.val (q12 ^ 4) * Scale.R.val r
                 let q54 := q36 ^ 4
                 let q55 := @Tropic.Basis.mk q17 (nat_lit 7903) (@Tropic.fork q17 (nat_lit 20) (Tropic.fork q17 9 (Tropic.fork q17 4 (Tropic.fork q17 1 (Tropic.fork q17 0 (fun h => q31) fun h => q18) (Tropic.fork q17 2 (fun h =>
                   Scale.v root) (Tropic.fork q17 3 (fun h => q32) fun h => q11))) (Tropic.fork q17 6 (Tropic.fork q17 5 (fun h => q2) fun h => q33) (Tropic.fork q17 7 (fun h => 2) (Tropic.fork q17 8 (fun h => Tropic.Op.sub q17 2
                   (Scale.v root)) fun h => Tropic.Step.cost q17 q26)))) (Tropic.fork q17 14 (Tropic.fork q17 11 (Tropic.fork q17 10 (fun h => q26) fun h => Tropic.Op.sub q17 q11 q26) (Tropic.fork q17 12 (fun h => q21) (Tropic.fork q17 13
                   (fun h => q35) fun h => q20))) (Tropic.fork q17 17 (Tropic.fork q17 15 (fun h => Tropic.Op.sub q17 q2 q35) (Tropic.fork q17 16 (fun h => Tropic.Op.sub q17 q35 q33) fun h => q37)) (Tropic.fork q17 18 (fun h => q36)
                   (Tropic.fork q17 19 (fun h => q40) fun h => q39))))) (@Tropic.fork q17 (nat_lit 30) (Tropic.fork q17 25 (Tropic.fork q17 22 (Tropic.fork q17 21 (fun h => q38) fun h => q41) (Tropic.fork q17 23 (fun h => q42)
                   (Tropic.fork q17 24 (fun h => q43) fun h => q44))) (Tropic.fork q17 27 (Tropic.fork q17 26 (fun h => q45) fun h => Scale.R.val r) (Tropic.fork q17 28 (fun h => q46) (Tropic.fork q17 29 (fun h => q48) fun h => q27))))
                   (@Tropic.fork q17 (nat_lit 35) (Tropic.fork q17 32 (Tropic.fork q17 31 (fun h => q49) fun h => q50) (Tropic.fork q17 33 (fun h => Tropic.Op.inv q17 q50) (Tropic.fork q17 34 (fun h => q51) fun h => q52))) (@Tropic.fork q17
                   (nat_lit 38) (Tropic.fork q17 36 (fun h => q5) (Tropic.fork q17 37 (fun h => Tropic.Op.sub q17 q5 q51) fun h => q47 - Scale.R.val (q12 ^ 4 * r))) (@Tropic.fork q17 (nat_lit 39) (fun h => q53) (@Tropic.fork q17
                   (nat_lit 40) (fun (x71 : ℕ) => @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 4) (Scale.R.val (0 - q12 ^ 4 * r))) (fun h => q54)))))))
                 have q56 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl)
                 have q57 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q56) 49
                 let q59 := Tropic.Step.two q17
                 have q60 := Tropic.Lin.ofZero _ _ true q35 _ (@Tropic.Lin.rzNeg q17 q55 _ (@Tropic.Lin.radd q17 q55 _ _ (@Tropic.spot_intro q17 q55 15 _ 7903 rfl rfl) q35 _ (Tropic.spot_intro q17 q55 13 q35 7903 rfl rfl) q2 _
                   (@Tropic.spot_intro q17 q55 5 q2 7903 rfl rfl) (@Tropic.Op.subRow q17 q2 q35)))
                 have q62 := Tropic.spot_intro q17 q55 15 (Tropic.Op.sub q17 q2 q35) 7903 rfl rfl
                 have q63 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q17 q2 q35) time_card)
                 have q67 := Tropic.Lin.ofZero _ _ true q33 _ (@Tropic.Lin.rzNeg q17 q55 _ (@Tropic.Lin.radd q17 q55 _ _ (@Tropic.spot_intro q17 q55 16 _ 7903 rfl rfl) q33 _ (Tropic.spot_intro q17 q55 6 q33 7903 rfl rfl) q35 _
                   (Tropic.spot_intro q17 q55 13 q35 7903 rfl rfl) (@Tropic.Op.subRow q17 q35 q33)))
                 have q69 := Tropic.spot_intro q17 q55 16 (Tropic.Op.sub q17 q35 q33) 7903 rfl rfl
                 have q70 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q17 q35 q33) rounds_cast)
                 have q74 := Tropic.Lin.ofZero _ _ true q26 _ (@Tropic.Lin.rzNeg q17 q55 _ (@Tropic.Lin.radd q17 q55 _ _ (@Tropic.spot_intro q17 q55 11 _ 7903 rfl rfl) q26 _ (Tropic.spot_intro q17 q55 10 q26 7903 rfl rfl) q11 _
                   (@Tropic.spot_intro q17 q55 4 q11 7903 rfl rfl) (@Tropic.Op.subRow q17 q11 q26)))
                 have q76 := Tropic.spot_intro q17 q55 11 (Tropic.Op.sub q17 q11 q26) 7903 rfl rfl
                 have q77 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q17 q11 q26) base_cast)
                 have q80 := fun (q73 : ¬Tropic.Cmp q17 q59 q26 q11) => have q75 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q17 q55 4 q11 7903 rfl rfl) q73 :); have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 7903 4))) q75 (Tropic.Pack.spot (Nat.pow 7903 11)) (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q76 q77) :);
                   (Tropic.Lin.finish q17 q55 true q26 true (Tropic.Pack.spot (Nat.pow 7903 10)) (Tropic.spot_intro q17 q55 10 q26 7903 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                      (Nat.pow 7903 11)) (Tropic.Pack.spot (Nat.pow 7903 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 4))) (Tropic.Pack.spot
                      (Nat.pow 7903 11)))) (Tropic.Lin.plus _ _ _ _ _ q74 _ q78) 0 (@Tropic.checked q17 q55 _ 7903 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q17 q27 q26) (@And.left _ _ (@Slack_growth _))) :)
                 have q82 := fun (q72 : Tropic.Good q17 true true q33) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q80) q29 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q17 q11 q33 49 rfl) (@Tropic.Step.sign_zero q17 q33
                   (@Tropic.Step.pow_even q17 q11 q33 25 rfl) q72))
                 have q84 := fun (q66 : ¬Tropic.Cmp q17 q59 q33 q35) => have q68 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q17 q55 13 q35 7903 rfl rfl) q66 :); have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 7903 13))) q68 (Tropic.Pack.spot (Nat.pow 7903 16)) (Tropic.Lin.ofGood _ _ _ q33 _ _ _ q69 q70) :);
                   (Tropic.Lin.finish q17 q55 true q33 true (Tropic.Pack.spot (Nat.pow 7903 6)) (Tropic.spot_intro q17 q55 6 q33 7903 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                      (Nat.pow 7903 16)) (Tropic.Pack.spot (Nat.pow 7903 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 13))) (Tropic.Pack.spot
                      (Nat.pow 7903 16)))) (Tropic.Lin.plus _ _ _ _ _ q67 _ q71) 0 (@Tropic.checked q17 q55 _ 7903 rfl rfl) q82 :)
                 have q87 := fun (q85 : Tropic.Good q17 false false q33) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q80) q29 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q17 q11 q33 49 rfl) q85)
                 have q90 := fun (q65 : Tropic.Good q17 true true q35) => have q88 := (Tropic.Step.sign_zero q17 q35 (trop_hnatCast rounds) q65 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q84) q87 q88 :)
                 have q92 := fun (q58 : ¬Tropic.Cmp q17 q59 q35 q2) => have q61 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q17 q55 5 q2 7903 rfl rfl) q58 :); have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 7903 5))) q61 (Tropic.Pack.spot (Nat.pow 7903 15)) (Tropic.Lin.ofGood _ _ _ q35 _ _ _ q62 q63) :);
                   (Tropic.Lin.finish q17 q55 true q35 true (Tropic.Pack.spot (Nat.pow 7903 13)) (Tropic.spot_intro q17 q55 13 q35 7903 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                      (Nat.pow 7903 15)) (Tropic.Pack.spot (Nat.pow 7903 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 5))) (Tropic.Pack.spot
                      (Nat.pow 7903 15)))) (Tropic.Lin.plus _ _ _ _ _ q60 _ q64) 0 (@Tropic.checked q17 q55 _ 7903 rfl rfl) q90 :)
                 have q93 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q84) q87
                 have q94 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q92) q93
                 have q98 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q17 q55 _ (@Tropic.Mag.ofPow q17 q55 q11 _ (Tropic.spot_intro q17 q55 4 q11 7903 rfl rfl) q33 _ (Tropic.spot_intro q17 q55 6 q33 7903 rfl rfl) 50 rfl
                   (@Tropic.Step.cmp_link q17 q59 q26 q11 (Classical.byContradiction q80) q29)))
                 have q99 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q17 q55 6 q33 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 13 q35 7903 rfl rfl) (Classical.byContradiction q84) q87 (Tropic.Mag.twoMark q17 (Scale.v G))
                 have q107 := Tropic.Lin.ofZero _ _ true q36 _ (@Tropic.Lin.rzNeg q17 q55 _ (@Tropic.Lin.radd q17 q55 q37 _ (@Tropic.spot_intro q17 q55 17 q37 7903 rfl rfl) q36 _ (Tropic.spot_intro q17 q55 18 q36 7903 rfl rfl) q11 _
                   (Tropic.spot_intro q17 q55 4 q11 7903 rfl rfl) (@Tropic.Op.subRow q17 q11 q36)))
                 let q109 := Q 509999999
                 have q110 := @Iff.mp _ (¬Tropic.Cmp q17 q109 q26 q18) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                 have q112 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q17 q55 17 q37 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 18 q36 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 4 q11 7903 rfl rfl) (Tropic.Op.subRow q17 q11 q36)
                 have q113 := Tropic.Lin.rzPlus _ _ _ q112 _ (@Tropic.Lin.rzNeg q17 q55 _ (@Tropic.Lin.radd q17 q55 _ _ q76 q26 _ (Tropic.spot_intro q17 q55 10 q26 7903 rfl rfl) q11 _ (Tropic.spot_intro q17 q55 4 q11 7903 rfl rfl)
                   (@Tropic.Op.subRow q17 q11 q26)))
                 have q126 := Tropic.spot_intro q17 q55 27 (Scale.R.val r) 7903 rfl rfl
                 have q133 := fun (q130 : Tropic.Good q17 false false (Scale.R.val r)) => have q131 := (Tropic.Step.of_zero q17 (Scale.R.val r) true q130 :);
                   (@Iff.mp (q47 < Scale.R.val r) (¬Tropic.Good q17 true true (Scale.R.val r)) (Tropic.Op.ltNot q17 q27 (Scale.R.val r)) (Iff.mp (@RTrop.lt G 0 r) rp) q131 :)
                 have q138 := Tropic.Mag.ofUnit _ _ q109 _ q56
                 have q156 := Tropic.Mag.ofUnit _ _ q109 _ (@Tropic.Mag.negUnit q17 q55 _ (@Tropic.Mag.ofPow q17 q55 q11 _ (Tropic.spot_intro q17 q55 4 q11 7903 rfl rfl) q33 _ (Tropic.spot_intro q17 q55 6 q33 7903 rfl rfl) 50 rfl
                   (@Tropic.Step.cmp_link q17 q59 q26 q11 (Classical.byContradiction q80) q29)))
                 have q160 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q17 q55 _ (@Tropic.Lin.radd q17 q55 _ _ (@Tropic.spot_intro q17 q55 38 _ 7903 rfl rfl) q53 _ (Tropic.spot_intro q17 q55 39 q53 7903 rfl rfl) q27 _
                   (@Tropic.spot_intro q17 q55 30 q27 7903 rfl rfl) (@Tropic.Op.subRow q17 q27 q53)) 4) _ (@Tropic.Lin.rscale q17 q55 _ _ (@Tropic.spot_intro q17 q55 40 _ 7903 rfl rfl) _ _ (@Tropic.spot_intro q17 q55 38 _ 7903 rfl rfl) 1 4
                   (@Tropic.Op.scaleMul q17 _ _ _ 1 4 rfl (@Tropic.Op.castRow q17 4)))
                 have q161 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q17 q55 _ (@Tropic.Lin.radd q17 q55 q38 _ (@Tropic.spot_intro q17 q55 21 q38 7903 rfl rfl) _ _ (@Tropic.spot_intro q17 q55 40 _ 7903 rfl rfl) q43 _
                   (@Tropic.spot_intro q17 q55 24 q43 7903 rfl rfl) (@Tropic.Op.subRow q17 q43 _))) _ (@Tropic.Lin.rzNeg q17 q55 _ (@Tropic.Lin.radd q17 q55 q40 _ (@Tropic.spot_intro q17 q55 19 q40 7903 rfl rfl) q39 _
                   (Tropic.spot_intro q17 q55 20 q39 7903 rfl rfl) q38 _ (@Tropic.spot_intro q17 q55 21 q38 7903 rfl rfl) (@Tropic.Op.subRow q17 q38 q39)))
                 have q162 := Tropic.Lin.ofZero _ _ true q39 _ (Tropic.Lin.rzPlus _ _ _ q160 _ q161)
                 have q163 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q27)
                 have q164 := Tropic.Lin.ofGood _ _ _ q39 _ _ _ (Tropic.spot_intro q17 q55 30 q27 7903 rfl rfl) q163
                 have q165 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 7903 30)) q164 4
                 have q174 := fun (q171 : q47 = Scale.R.val r) => have q172 := (Tropic.Step.of_zero q17 (Scale.R.val r) true (@Iff.mp _ _ (@Tropic.Op.eqZero q17 _) q171) :);
                   (@Iff.mp (q47 < Scale.R.val r) (¬Tropic.Good q17 true true (Scale.R.val r)) (Tropic.Op.ltNot q17 q27 (Scale.R.val r)) (Iff.mp (@RTrop.lt G 0 r) rp) q172 :)
                 have q175 := Tropic.Op.impApp _ _ (@Scale.R.gap G 0 r) (Iff.mpr (Iff.refl (¬q47 = Scale.R.val r)) q174)
                 have q177 := fun (q170 : ¬Tropic.Cmp q17 (Scale.v G) q18 q48) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q48) (Iff.refl (¬Scale.Tiny G q48)) q175 (@Iff.mpr _ _ (@Iff.refl _) q170)
                 have q178 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 29 q48 7903 rfl rfl) (Classical.byContradiction q177) q30 (Tropic.Mag.rootMark q17 (Scale.v G))
                 have q181 := Tropic.Lin.ofZero _ _ true q40 _ (@Tropic.Lin.rzNeg q17 q55 _ (@Tropic.Lin.radd q17 q55 q40 _ (Tropic.spot_intro q17 q55 19 q40 7903 rfl rfl) q39 _ (Tropic.spot_intro q17 q55 20 q39 7903 rfl rfl) q38 _
                   (Tropic.spot_intro q17 q55 21 q38 7903 rfl rfl) (@Tropic.Op.subRow q17 q38 q39)))
                 have q189 := fun (q187 : ¬Tropic.Good q17 true false (Scale.R.val r)) => @Iff.mp (q47 < Scale.R.val r) (¬Tropic.Good q17 true true (Scale.R.val r)) (Tropic.Op.ltNot q17 q27 (Scale.R.val r)) (Iff.mp (@RTrop.lt G 0 r) rp)
                   (Tropic.Step.sign_cover _ _ q187)
                 have q215 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q56)
                 have q228 := Tropic.Lin.ofGood _ _ _ q48 _ _ _ (Tropic.spot_intro q17 q55 30 q27 7903 rfl rfl) q163
                 have q232 := Tropic.Lin.ofZero _ _ true (Scale.R.val r) _ (@Tropic.Lin.rzNeg q17 q55 _ (@Tropic.Lin.radd q17 q55 q48 _ (Tropic.spot_intro q17 q55 29 q48 7903 rfl rfl) _ _ q126 q27 _
                   (Tropic.spot_intro q17 q55 30 q27 7903 rfl rfl) (@Tropic.Op.subRow q17 q27 _)))
                 have q233 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q27)
                 have q234 := Tropic.Lin.ofGood _ _ _ (Scale.R.val r) _ _ _ (Tropic.spot_intro q17 q55 30 q27 7903 rfl rfl) q233
                 have q238 := fun (q231 : ¬Tropic.Promo q17 false (Scale.R.val r) q48) => have q235 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q17 q55 29 q48 7903 rfl rfl) q231 :); have q236 := (Tropic.Lin.plus _ _ _ _
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 30))) q234 (Tropic.Pack.spot (Nat.pow 7903 29)) q235 :);
                   (Tropic.Lin.finish q17 q55 true (Scale.R.val r) true (Tropic.Pack.spot (Nat.pow 7903 27)) q126 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7903 29)) (Tropic.Pack.spot
                      (Nat.pow 7903 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 30))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 30))) (Tropic.Pack.spot (Nat.pow 7903 29))))
                      (Tropic.Lin.plus _ _ _ _ _ q232 _ q236) 0 (@Tropic.checked q17 q55 _ 7903 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q17 q27 (Scale.R.val r)) (Iff.mp (@RTrop.lt G 0 r) rp)) :)
                 have q239 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q238)
                 have q241 := fun (q227 : ¬Tropic.Cmp q17 q59 q48 (Scale.R.val r)) => have q229 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7903 30)) q228 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 27)))
                   (Tropic.Lin.ofSmall _ _ true _ true _ _ q126 q227) :); have q230 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q17 q55 _ q48 _ (@Tropic.Lin.radd q17 q55 q48 _
                   (Tropic.spot_intro q17 q55 29 q48 7903 rfl rfl) _ _ q126 q27 _ (Tropic.spot_intro q17 q55 30 q27 7903 rfl rfl) (@Tropic.Op.subRow q17 q27 _))) _ q229 :);
                   (Tropic.Lin.finish q17 q55 true q48 false (Tropic.Pack.spot (Nat.pow 7903 29)) (Tropic.spot_intro q17 q55 29 q48 7903 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7903 29))
                      (Tropic.Pack.spot (Nat.pow 7903 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 30)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7903 30)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 27))))) q230 0
                      (@Tropic.checked q17 q55 _ 7903 rfl rfl) q239 :)
                 have q242 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q177) q30
                 have q243 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q17 q55 29 q48 7903 rfl rfl) _ _ q126 (Classical.byContradiction q241) q242 (Tropic.Mag.twoMark q17 (Scale.v G))
                 have q257 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q17 q55 _ (@Tropic.Lin.radd q17 q55 _ _ (@Tropic.spot_intro q17 q55 38 _ 7903 rfl rfl) q53 _ (Tropic.spot_intro q17 q55 39 q53 7903 rfl rfl) q27 _
                   (Tropic.spot_intro q17 q55 30 q27 7903 rfl rfl) (@Tropic.Op.subRow q17 q27 q53))) 4
                 have q258 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q17 q55 _ _ (@Tropic.spot_intro q17 q55 40 _ 7903 rfl rfl) _ _ (@Tropic.spot_intro q17 q55 38 _ 7903 rfl rfl) 1 4 (@Tropic.Op.scaleMul q17 _ _ _ 1 4 rfl
                   (@Tropic.Op.castRow q17 4)))
                 have q259 := Tropic.Lin.rzPlus _ _ _ q258 _ (@Tropic.Lin.radd q17 q55 q38 _ (Tropic.spot_intro q17 q55 21 q38 7903 rfl rfl) _ _ (@Tropic.spot_intro q17 q55 40 _ 7903 rfl rfl) q43 _
                   (Tropic.spot_intro q17 q55 24 q43 7903 rfl rfl) (@Tropic.Op.subRow q17 q43 _))
                 have q260 := Tropic.Lin.ofZero _ _ true q43 _ (Tropic.Lin.rzPlus _ _ _ q257 _ q259)
                 have q261 := Tropic.Lin.ofGood _ _ _ q43 _ _ _ (Tropic.spot_intro q17 q55 30 q27 7903 rfl rfl) q233
                 have q262 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 30))) q261 4
                 have q263 := Tropic.Step.prod_sign q17 q54 (Scale.R.val r) q53 rfl false false (Tropic.Step.pow_even q17 q36 q54 2 rfl) (Classical.byContradiction q189)
                 have q264 := Tropic.Lin.ofGood _ _ _ q43 false _ _ (Tropic.spot_intro q17 q55 39 q53 7903 rfl rfl) q263
                 have q265 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 7903 39)) q264 4
                 have q272 := Tropic.Op.scaleMul q17 16 q42 q41 1 16 rfl (Tropic.Op.castRow q17 16)
                 have q273 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q17 q55 22 q41 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 23 q42 7903 rfl rfl) _ _ q272
                 have q281 := Tropic.checked q17 q55 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7903 22)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                   (Nat.pow 7903 23)) 16)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 23))) 16)) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 22))) 1))) 7903 rfl rfl
                 have q284 := Tropic.Step.prod_sign q17 (Scale.R.val r) (Tropic.Op.inv q17 q50) q42 (Tropic.Op.divRow q17 (Scale.R.val r) q50) false false (Classical.byContradiction q189) (@Iff.mpr _ _
                   (@Tropic.Step.inv_good q17 q50 _ rfl _ _) (@Tropic.Step.pow_even q17 q49 q50 5 rfl))
                 have q299 := Tropic.spot_intro q17 q55 37 (Tropic.Op.sub q17 q5 q51) 7903 rfl rfl
                 have q300 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q17 q5 q51) cols_cast)
                 have q305 := Tropic.Lin.ofZero _ _ true q51 _ (@Tropic.Lin.rzNeg q17 q55 _ (@Tropic.Lin.radd q17 q55 _ _ q299 q51 _ (Tropic.spot_intro q17 q55 34 q51 7903 rfl rfl) q5 _ (Tropic.spot_intro q17 q55 36 q5 7903 rfl rfl)
                   (@Tropic.Op.subRow q17 q5 q51)))
                 have q307 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q17 q5 q51) cols_cast)
                 have q311 := fun (q309 : Tropic.Good q17 true true q51) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q80) q29 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q17 q11 q51 99 rfl) (@Tropic.Step.sign_zero q17 q51
                   (@Tropic.Step.pow_even q17 q11 q51 50 rfl) q309))
                 have q313 := fun (q304 : ¬Tropic.Cmp q17 q59 q51 q5) => have q306 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q17 q55 36 q5 7903 rfl rfl) q304 :); have q308 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 7903 36))) q306 (Tropic.Pack.spot (Nat.pow 7903 37)) (Tropic.Lin.ofGood _ _ _ q51 _ _ _ q299 q307) :);
                   (Tropic.Lin.finish q17 q55 true q51 true (Tropic.Pack.spot (Nat.pow 7903 34)) (Tropic.spot_intro q17 q55 34 q51 7903 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                      (Nat.pow 7903 37)) (Tropic.Pack.spot (Nat.pow 7903 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 36))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 36))) (Tropic.Pack.spot
                      (Nat.pow 7903 37)))) (Tropic.Lin.plus _ _ _ _ _ q305 _ q308) 0 (@Tropic.checked q17 q55 _ 7903 rfl rfl) q311 :)
                 have q316 := fun (q314 : Tropic.Good q17 false false q51) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q80) q29 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q17 q11 q51 99 rfl) q314)
                 have q319 := fun (q303 : Tropic.Good q17 true true q5) => have q317 := (Tropic.Step.sign_zero q17 q5 (trop_hnatCast cols) q303 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q313) q316 q317 :)
                 have q321 := fun (q297 : ¬Tropic.Cmp q17 q59 q5 q51) => have q298 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q17 q55 34 q51 7903 rfl rfl) q297 :); have q301 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 7903 34))) q298 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 37))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q299 q300) :); have q302 := (Tropic.Lin.plus _ _ _ _ _
                   (@Tropic.Lin.ofZero q17 q55 _ q5 _ (@Tropic.Lin.radd q17 q55 _ _ (@Tropic.spot_intro q17 q55 37 _ 7903 rfl rfl) q51 _ (Tropic.spot_intro q17 q55 34 q51 7903 rfl rfl) q5 _ (Tropic.spot_intro q17 q55 36 q5 7903 rfl rfl)
                   (@Tropic.Op.subRow q17 q5 q51))) _ q301 :); (Tropic.Lin.finish q17 q55 true q5 true (Tropic.Pack.spot (Nat.pow 7903 36)) (Tropic.spot_intro q17 q55 36 q5 7903 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.spot (Nat.pow 7903 37)) (Tropic.Pack.spot (Nat.pow 7903 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 36)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 7903 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 37))))) q302 0 (@Tropic.checked q17 q55 _ 7903 rfl rfl) q319 :)
                 have q322 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q313) q316
                 have q323 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q17 q55 36 q5 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 34 q51 7903 rfl rfl) (Classical.byContradiction q321) q322 (Tropic.Mag.twoMark q17 (Scale.v G))
                 have q335 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q56) 19
                 have q345 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q17 q55 _ (@Tropic.Mag.ofPow q17 q55 q11 _ (Tropic.spot_intro q17 q55 4 q11 7903 rfl rfl) q51 _ (Tropic.spot_intro q17 q55 34 q51 7903 rfl rfl) 100 rfl
                   (@Tropic.Step.cmp_link q17 q59 q26 q11 (Classical.byContradiction q80) q29)))
                 have q346 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q80) q29
                 have q347 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q17 q55 4 q11 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 6 q33 7903 rfl rfl) _ rfl q346
                 have q348 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q347) 20
                 have q349 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q345 10) _ q348
                 have q351 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzPlus q17 q55 _ (@Tropic.Lin.radd q17 q55 _ _ q62 q35 _ (Tropic.spot_intro q17 q55 13 q35 7903 rfl rfl) q2 _ (Tropic.spot_intro q17 q55 5 q2 7903 rfl rfl)
                   (@Tropic.Op.subRow q17 q2 q35)) _ (@Tropic.Lin.radd q17 q55 _ _ q69 q33 _ (Tropic.spot_intro q17 q55 6 q33 7903 rfl rfl) q35 _ (Tropic.spot_intro q17 q55 13 q35 7903 rfl rfl) (@Tropic.Op.subRow q17 q35 q33)))
                 have q352 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q17 q2 q35) time_card)
                 have q353 := Tropic.Lin.plus _ _ _ _ _ q351 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 15))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q62 q352)
                 have q355 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q17 q35 q33) rounds_cast)
                 have q360 := fun (q357 : Tropic.Good q17 true true q2) => have q358 := (Tropic.Step.sign_zero q17 q2 (trop_hnatCast (hcard Time)) q357 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q92) q93 q358 :)
                 have q362 := fun (q350 : ¬Tropic.Cmp q17 q59 q2 q33) => have q354 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q17 q55 6 q33 7903 rfl rfl) q350 :); have q356 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 7903 6))) q354 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 16))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q69 q355) :);
                   (Tropic.Lin.finish q17 q55 true q2 true (Tropic.Pack.spot (Nat.pow 7903 5)) (Tropic.spot_intro q17 q55 5 q2 7903 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.spot (Nat.pow 7903 15)) (Tropic.Pack.spot (Nat.pow 7903 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7903 16))
                      (Tropic.Pack.spot (Nat.pow 7903 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 13))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 7903 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 16))))) (Tropic.Lin.plus _ _ _ _ _ q353 _ q356) 0 (@Tropic.checked q17 q55 _ 7903 rfl rfl) q360 :)
                 have q363 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q17 q55 5 q2 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 6 q33 7903 rfl rfl) (Classical.byContradiction q362) q94 (Tropic.Mag.twoMark q17 (Scale.v G))
                 have q375 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q56) 999
                 have q437 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q17 q55 q109 _ (@Tropic.Mag.negUnit q17 q55 _ (@Tropic.Mag.ofPow q17 q55 q11 _ (Tropic.spot_intro q17 q55 4 q11 7903 rfl rfl) q51 _
                   (Tropic.spot_intro q17 q55 34 q51 7903 rfl rfl) 100 rfl q346))) 10
                 have q480 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q17 q55 6 q33 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 13 q35 7903 rfl rfl) (Classical.byContradiction q84) q87 (Tropic.Mag.twoMark q17 q109)
                 have q506 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q17 q55 3 q32 7903 rfl rfl)
                 have q509 := Tropic.Mag.ofUnit _ _ q109 _ (Tropic.Mag.negUnit _ _ _ q56)
                 have q515 := fun (q508 : Tropic.Cmp q17 q59 (Tropic.Step.cost q17 q26) q18) => have q510 := (Tropic.Mag.plus _ _ _ _ q509 _ (@Tropic.Mag.weak q17 q55 q109 q59 _ _ (@Tropic.spot_intro q17 q55 9 _ 7903 rfl rfl) q18 _
                   (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl) q508 (@Tropic.Step.cmp_link q17 q59 q26 _ (@Tropic.Step.cost_lb q17 q26) q29) (Tropic.Mag.twoMark q17 q109)) :); have q511 := (Tropic.Mag.forceMark _ _ _ _ _
                   (@Tropic.spot_intro q17 q55 9 _ 7903 rfl rfl) _ q510 (@Tropic.checked q17 q55 _ 7903 rfl rfl) :); have q512 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q17 q55 9 _ 7903 rfl rfl) q511 :);
                   have q513 := (Tropic.Mag.plus _ _ _ _ q512 _ (@Tropic.Mag.weak q17 q55 q109 q59 q26 _ (Tropic.spot_intro q17 q55 10 q26 7903 rfl rfl) _ _ (@Tropic.spot_intro q17 q55 9 _ 7903 rfl rfl) (@Tropic.Step.cost_lb q17 q26) q29
                   (Tropic.Mag.twoMark q17 q109)) :); have q514 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 10 q26 7903 rfl rfl) q110 q30 _
                   (Tropic.Mag.plus _ _ _ _ q138 _ q513) (@Tropic.checked q17 q55 _ 7903 rfl rfl) :); (Tropic.Mag.finish _ _ q514 :)
                 have q516 := Tropic.Mag.ofUnit _ _ q59 _ (Tropic.Mag.negUnit _ _ _ q56)
                 have q519 := fun (q517 : Tropic.Good q17 false false q32) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q517)
                 have q529 := fun (q507 : Tropic.Cmp q17 q59 q32 q18) => have q520 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q17 q55 3 q32 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl) q507 q519
                   (Tropic.Mag.rootMark q17 q59) :); have q521 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q17 q55 3 q32 7903 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q516 _ q520) (@Tropic.checked q17 q55 _ 7903 rfl rfl) :);
                   have q522 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q17 q55 3 q32 7903 rfl rfl) q521 :); have q523 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q17 q55 q59 q59 _ _
                   (@Tropic.spot_intro q17 q55 9 _ 7903 rfl rfl) q26 _ (Tropic.spot_intro q17 q55 10 q26 7903 rfl rfl) (@Tropic.Step.cost_ub q17 q26 q515) (@Tropic.Step.cmp_link q17 q59 q26 _ (@Tropic.Step.cost_lb q17 q26) q29)
                   (@Tropic.Mag.rootMark q17 q59)) _ q522 :); have q524 := (Tropic.Mag.plus _ _ _ _ q523 _ (@Tropic.Mag.plus q17 q55 q59 _ (@Tropic.Mag.weak q17 q55 q59 q59 q11 _ (Tropic.spot_intro q17 q55 4 q11 7903 rfl rfl) q32 _
                   (Tropic.spot_intro q17 q55 3 q32 7903 rfl rfl) (@Tropic.Step.cost_lb q17 q11) q346 (Tropic.Mag.rootMark q17 q59)) _ (@Tropic.Mag.weak q17 q55 q59 q59 q26 _ (Tropic.spot_intro q17 q55 10 q26 7903 rfl rfl) q11 _
                   (Tropic.spot_intro q17 q55 4 q11 7903 rfl rfl) (Classical.byContradiction q80) q29 (Tropic.Mag.rootMark q17 q59))) :); have q525 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q17 q55 9 _ 7903 rfl rfl) _ q524
                   (@Tropic.checked q17 q55 _ 7903 rfl rfl) :); have q526 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q17 q55 9 _ 7903 rfl rfl) q525 :); have q527 := (Tropic.Mag.plus _ _ _ _
                   (Tropic.Mag.ofUnit _ _ q59 _ q56) _ q526 :); have q528 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl) _ _ (@Tropic.spot_intro q17 q55 9 _ 7903 rfl rfl) q515 q30 _ q527
                   (@Tropic.checked q17 q55 _ 7903 rfl rfl) :); (Tropic.Mag.finish _ _ q528 :)
                 have q530 := Tropic.Mag.weak _ _ _ q59 _ _ (Tropic.spot_intro q17 q55 3 q32 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 4 q11 7903 rfl rfl) (Tropic.Step.cost_ub _ _ q529) q519 (Tropic.Mag.twoMark q17 (Scale.v G))
                 have q531 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q506 50) _ (Tropic.Mag.times _ _ _ _ q530 50)
                 have q547 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q17 q55 35 q52 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 31 q49 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 36 q5 7903 rfl rfl) (Tropic.Op.subRow q17 q5 q49)
                 have q548 := Tropic.Lin.rzPlus _ _ _ q547 _ (@Tropic.Lin.rzNeg q17 q55 _ (@Tropic.Lin.radd q17 q55 _ _ q299 q51 _ (Tropic.spot_intro q17 q55 34 q51 7903 rfl rfl) q5 _ (Tropic.spot_intro q17 q55 36 q5 7903 rfl rfl)
                   (@Tropic.Op.subRow q17 q5 q51)))
                 have q551 := Tropic.Step.inv_good q17 q50 (Tropic.Op.inv q17 q50) rfl false false
                 have q627 := Tropic.spot_intro q17 q55 2 (Scale.v root) 7903 rfl rfl
                 have q629 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzPlus q17 q55 _ (@Tropic.Lin.rscale q17 q55 _ _ (@Tropic.spot_intro q17 q55 7 _ 7903 rfl rfl) q18 _ (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl) 1 2
                   (@Tropic.Op.castRow q17 2)) _ (@Tropic.Lin.radd q17 q55 _ _ (@Tropic.spot_intro q17 q55 8 _ 7903 rfl rfl) _ _ q627 _ _ (@Tropic.spot_intro q17 q55 7 _ 7903 rfl rfl) (@Tropic.Op.subRow q17 _ _)))
                 have q630 := Tropic.spot_intro q17 q55 8 (Tropic.Op.sub q17 2 (Scale.v root)) 7903 rfl rfl
                 have q631 := @Iff.mp _ (Tropic.Good q17 true true (Tropic.Op.sub q17 2 (Scale.v root))) (Tropic.Op.leSub q17 2 (Scale.v root)) (Scale.two_le (SlackS 700000000))
                 have q634 := fun (q628 : ¬Tropic.Promo q17 true q18 (Scale.v root)) => have q632 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q627 q628)
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 8))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q630 q631) :);
                   (Tropic.Lin.finish q17 q55 true q18 true (Tropic.Pack.spot (Nat.pow 7903 1)) (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                      (Nat.pow 7903 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7903 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7903 8)) (Tropic.Pack.spot (Nat.pow 7903 2)))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 8)))))
                      (Tropic.Lin.plus _ _ _ _ _ q629 _ q632) 1 (@Tropic.checked q17 q55 _ 7903 rfl rfl) (Tropic.Step.pos_one q17) :)
                 have q635 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q634)
                 have q636 := Tropic.Mag.weak _ _ _ _ _ _ q627 _ _ (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl) u (Tropic.Step.cmp_link _ q59 _ _ q635 q30) (Tropic.Mag.rootMark q17 (Scale.v G))
                 have q640 := fun (q638 : Tropic.Good q17 false false q31) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q638)
                 have q649 := fun (q637 : Tropic.Cmp q17 q59 q31 q18) => have q641 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q17 q55 0 q31 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl) q637 q640
                   (Tropic.Mag.rootMark q17 q59) :); have q642 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q17 q55 0 q31 7903 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q516 _ q641) (@Tropic.checked q17 q55 _ 7903 rfl rfl) :);
                   have q643 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q17 q55 10 q26 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q29 q642 :);
                   have q644 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q17 q55 q59 q59 _ _ (@Tropic.spot_intro q17 q55 9 _ 7903 rfl rfl) q26 _ (Tropic.spot_intro q17 q55 10 q26 7903 rfl rfl) (@Tropic.Step.cost_ub q17 q26 q515)
                   (@Tropic.Step.cmp_link q17 q59 q26 _ (@Tropic.Step.cost_lb q17 q26) q29) (Tropic.Mag.rootMark q17 q59)) _ q643 :); have q645 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q17 q55 9 _ 7903 rfl rfl) _
                   (Tropic.Mag.plus _ _ _ _ q516 _ q644) (@Tropic.checked q17 q55 _ 7903 rfl rfl) :); have q646 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q17 q55 9 _ 7903 rfl rfl) q645 :); have q647 := (Tropic.Mag.plus _ _ _ _
                   (Tropic.Mag.ofUnit _ _ q59 _ q56) _ q646 :); have q648 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl) _ _ (@Tropic.spot_intro q17 q55 9 _ 7903 rfl rfl) q515 q30 _ q647
                   (@Tropic.checked q17 q55 _ 7903 rfl rfl) :); (Tropic.Mag.finish _ _ q648 :)
                 have q650 := Tropic.Mag.weak _ _ _ q59 _ _ (Tropic.spot_intro q17 q55 0 q31 7903 rfl rfl) _ _ q627 (Tropic.Step.cost_ub _ _ q649) q640 (Tropic.Mag.twoMark q17 (Scale.v G))
                 have q651 := Tropic.Mag.plus _ _ _ _ q215 _ (Tropic.Mag.plus _ _ _ _ q636 _ q650)
                 have q652 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q17 q55 0 q31 7903 rfl rfl) _ q651 (@Tropic.checked q17 q55 _ 7903 rfl rfl)
                 have q653 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q17 q55 4 q11 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl) (@And.right _ _ root_cmp) q346 q652
                 have q654 := Tropic.Mag.plus _ _ _ _ q215 _ (Tropic.Mag.plus _ _ _ _ q530 _ q653)
                 have q655 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q17 q55 3 q32 7903 rfl rfl) _ q654 (@Tropic.checked q17 q55 _ 7903 rfl rfl)
                 have q656 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q17 q55 3 q32 7903 rfl rfl) q655
                 have q657 := Tropic.Mag.ofUnit q17 q55 (Scale.v G) (Tropic.Pack.spot (Nat.pow 7903 1)) q56
                 have q658 := Tropic.Mag.times _ _ _ _ q656 50
                 have q659 := Tropic.Mag.weak _ _ _ q59 _ _ (Tropic.spot_intro q17 q55 4 q11 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 3 q32 7903 rfl rfl) (Tropic.Step.cost_lb q17 q11) q346 (Tropic.Mag.twoMark q17 (Scale.v G))
                 have q660 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q347
                 have q661 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q659 50) _ (Tropic.Mag.plus _ _ _ _ q660 _ q363)
                 have q662 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q657 _ q658) _ q661
                 have q664 := fun (q1 : ¬q9 - q13 ≤ q3 * q14) => have q200 := (fun (q198 : Tropic.Good q17 true true q40) => q1 (@Iff.mpr _ _ (@RTrop.le G _ _) (@Iff.mpr _ _ (@Tropic.Op.leSub q17 q38 q39) q198)) :); have q207 := (fun
                   (q204 : Tropic.Good q17 false false q40) => have q205 := (@Iff.mpr (Scale.R.val (q9 - q13) ≤ Scale.R.val (q3 * q14)) (Tropic.Good q17 true true q40) (Tropic.Op.leSub q17 q38 q39) (Tropic.Step.of_zero _ _ true q204) :);
                   (q1 (Iff.mpr (@RTrop.le G (q9 - q13) (q3 * q14)) q205) :) :); have q461 := (fun (q459 : ¬Tropic.Good q17 true false q40) => q1 (@Iff.mpr _ _ (@RTrop.le G (q9 - q13) (q3 * q14)) (@Iff.mpr _ _ (Tropic.Op.leSub q17 q38 q39)
                   (@Tropic.Step.sign_cover q17 q40 q459))) :); have q462 := (Tropic.Lin.ofGood _ _ _ q39 _ _ _ (Tropic.spot_intro q17 q55 19 q40 7903 rfl rfl) (Classical.byContradiction q461) :); have q534 := (fun
                   (q333 : Tropic.Promo q17 true q5 q49) => have q336 := (Tropic.Step.cmp_link _ q59 _ _ (Tropic.Step.promo_cmp _ _ _ _ q333) q322 :); have q337 := (Tropic.Mag.ofPow _ _ _ _
                   (Tropic.spot_intro q17 q55 31 q49 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 32 q50 7903 rfl rfl) _ rfl q336 :); have q338 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q337) :); have q341 := (fun
                   (q339 : Tropic.Good q17 false false q50) => Tropic.Step.cmp_link _ q59 _ _ (Tropic.Step.promo_cmp _ _ _ _ q333) q322 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q17 q49 q50 9 rfl) q339) :);
                   have q342 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q17 q55 32 q50 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl) (@Scale.R.mod G (q6 ^ 10 :)) q341 (Tropic.Mag.rootMark q17 (Scale.v G)) :);
                   have q364 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q363 20) _ (@Tropic.Mag.times q17 q55 _ _ (@Tropic.Mag.weak q17 q55 _ q59 q5 _ (Tropic.spot_intro q17 q55 36 q5 7903 rfl rfl) q49 _
                   (Tropic.spot_intro q17 q55 31 q49 7903 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q333) q322 (Tropic.Mag.twoMark q17 (Scale.v G))) 10) :); have q365 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q17 q55 _ _
                   (@Tropic.Mag.weak q17 q55 _ q59 q51 _ (Tropic.spot_intro q17 q55 34 q51 7903 rfl rfl) q5 _ (Tropic.spot_intro q17 q55 36 q5 7903 rfl rfl) (Classical.byContradiction q313) q316 (Tropic.Mag.twoMark q17
                   (Scale.v G))) 10) _ q364 :); have q368 := (fun (q334 : ¬Tropic.Cmp q17 (Scale.v G) q2 q18) => have q343 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q17 q55 _ _ (@Tropic.Mag.strong q17 q55 _ _ q18 _
                   (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl) q2 _ (Tropic.spot_intro q17 q55 5 q2 7903 rfl rfl) q334 q30) 19) _ q342 :); have q344 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q335 _ q338) _ q343 :);
                   have q366 := (Tropic.Mag.plus _ _ _ _ q344 _ (Tropic.Mag.plus _ _ _ _ q349 _ q365) :); have q367 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl) _ _
                   (Tropic.spot_intro q17 q55 5 q2 7903 rfl rfl) q334 q30 _ q366 (@Tropic.checked q17 q55 _ 7903 rfl rfl) :); (Tropic.Mag.finish _ _ q367 :) :); have q369 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2)
                   (Classical.byContradiction q368) :); have q370 := (@Iff.mp _ (¬Tropic.Cmp q17 (Scale.v G) q18 q21) (@Iff.refl _) q369 :); have q376 := (Tropic.Mag.plus _ _ _ _ q375 _ (@Tropic.Mag.plus q17 q55 _ _ q338 _ q342) :);
                   have q378 := (fun (q373 : ¬Tropic.Cmp q17 (Scale.v G) q11 q18) => have q374 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q17 q55 _ _ (@Tropic.Mag.times q17 q55 _ _ (@Tropic.Mag.strong q17 q55 _ _ q18 _
                   (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl) q11 _ (Tropic.spot_intro q17 q55 4 q11 7903 rfl rfl) q373 q30) 999) _ (Tropic.Mag.times _ _ _ _ q345 10)) _ (@Tropic.Mag.plus q17 q55 _ _ (@Tropic.Mag.times q17 q55 _ _
                   (@Tropic.Mag.weak q17 q55 _ q59 q51 _ (Tropic.spot_intro q17 q55 34 q51 7903 rfl rfl) q5 _ (Tropic.spot_intro q17 q55 36 q5 7903 rfl rfl) (Classical.byContradiction q313) q316 (Tropic.Mag.twoMark q17 (Scale.v G))) 10) _
                   (@Tropic.Mag.times q17 q55 _ _ (@Tropic.Mag.weak q17 q55 _ q59 q5 _ (Tropic.spot_intro q17 q55 36 q5 7903 rfl rfl) q49 _ (Tropic.spot_intro q17 q55 31 q49 7903 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q333) q322
                   (Tropic.Mag.twoMark q17 (Scale.v G))) 10)) :); have q377 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 4 q11 7903 rfl rfl) q373 q30 _
                   (Tropic.Mag.plus _ _ _ _ q376 _ q374) (@Tropic.checked q17 q55 _ 7903 rfl rfl) :); (Tropic.Mag.finish _ _ q377 :) :); have q379 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q11) (Classical.byContradiction q378) :);
                   have q380 := (@Iff.mp _ (¬Tropic.Cmp q17 (Scale.v G) q18 q37) (@Iff.refl _) q379 :); have q387 := (fun (q384 : Tropic.Promo q17 true q26 q37) => have q385 := (Tropic.Step.cmp_link _ q59 _ _
                   (Tropic.Step.promo_cmp _ _ _ _ q384) q29 :); have q386 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q17 q55 17 q37 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl) q380 q385 _
                   (@Tropic.Mag.plus q17 q55 _ _ (@Tropic.Mag.strong q17 q55 _ q109 q18 _ (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl) q26 _ (Tropic.spot_intro q17 q55 10 q26 7903 rfl rfl) q110 q30) _ (@Tropic.Mag.weak q17 q55 _ q59 q26 _
                   (Tropic.spot_intro q17 q55 10 q26 7903 rfl rfl) q37 _ (Tropic.spot_intro q17 q55 17 q37 7903 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q384) q29 (Tropic.Mag.twoMark q17 (Scale.v G))))
                   (@Tropic.checked q17 q55 _ 7903 rfl rfl) :); (Tropic.Mag.finish _ _ q386 :) :); have q388 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q17 q55 17 q37 7903 rfl rfl) q387 :);
                   have q389 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 17))) q388 (Tropic.Pack.spot (Nat.pow 7903 11)) (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q76 q77) :); have q393 := (fun
                   (q383 : ¬Tropic.Promo q17 true q26 q36) => have q390 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q17 q55 18 q36 7903 rfl rfl) q383 :); have q391 := (Tropic.Lin.plus _ _ _ _ _
                   (Tropic.Lin.ofZero _ _ true q26 _ q113) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 18))) q390 :); (Tropic.Lin.finish q17 q55 true q26 true (Tropic.Pack.spot (Nat.pow 7903 10))
                   (Tropic.spot_intro q17 q55 10 q26 7903 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7903 17)) (Tropic.Pack.spot (Nat.pow 7903 18)))
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7903 11)) (Tropic.Pack.spot (Nat.pow 7903 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 7903 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 18)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 17))) (Tropic.Pack.spot (Nat.pow 7903 11))))
                   (Tropic.Lin.plus _ _ _ _ _ q391 _ q389) 0 (@Tropic.checked q17 q55 _ 7903 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q17 q27 q26) (@And.left _ _ (@Slack_growth _))) :) :); have q394 := (Tropic.Step.promo_cmp _ _ _ _
                   (Classical.byContradiction q393) :); have q395 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q17 q55 18 q36 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 41 q54 7903 rfl rfl) _ rfl
                   (Tropic.Step.cmp_link _ q59 _ _ q394 q29) :); have q398 := (fun (q396 : Tropic.Good q17 false false q54) => Tropic.Step.cmp_link _ q59 _ _ q394 q29 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q17 q36 q54 3 rfl) q396) :);
                   have q399 := (Tropic.Step.prod_nz q17 q54 (Scale.R.val r) q53 rfl q398 q133 :); have q400 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q17 q55 41 q54 7903 rfl rfl) _ _ q126 _ _
                   (Tropic.spot_intro q17 q55 39 q53 7903 rfl rfl) rfl q399 :); have q401 := (Tropic.Mag.ofUnit _ _ q109 _ q395 :); have q402 := (Tropic.Mag.ofUnit _ _ q109 _ q400 :); have q403 := (Tropic.Mag.plus _ _ _ _ q138 _
                   (Tropic.Mag.plus _ _ _ _ q401 _ q402) :); have q406 := (fun (q404 : Tropic.Good q17 false false q44) => Tropic.Step.cmp_link _ q59 _ _ q394 q29 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q17 q36 q44 44 rfl) q404) :);
                   have q407 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q17 q55 25 q44 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 26 q45 7903 rfl rfl) rfl q406 :); have q408 := (Tropic.Mag.ofPow _ _ _ _
                   (Tropic.spot_intro q17 q55 18 q36 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 25 q44 7903 rfl rfl) _ rfl (Tropic.Step.cmp_link _ q59 _ _ q394 q29) :); have q409 := (Tropic.Mag.ofUnit _ _ q109 _ q408 :);
                   have q410 := (Tropic.Mag.ofUnit _ _ q109 _ q407 :); have q413 := (fun (q411 : Tropic.Good q17 false false q45) => Tropic.Step.cmp_link _ q59 _ _ q394 q29 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q17 q36 q44 44 rfl)
                   (@Iff.mp _ _ (@Tropic.Step.inv_good q17 q44 q45 rfl _ _) q411)) :); have q414 := (Tropic.Step.prod_nz q17 (Scale.R.val r) q45 q46 (Tropic.Op.divRow q17 (Scale.R.val r) q44) q133 q413 :);
                   have q415 := (Tropic.Mag.ofMul _ _ _ _ q126 _ _ (Tropic.spot_intro q17 q55 26 q45 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 28 q46 7903 rfl rfl) (Tropic.Op.divRow q17 (Scale.R.val r) q44) q414 :);
                   have q416 := (Tropic.Mag.ofUnit _ _ q109 _ (Tropic.Mag.negUnit _ _ _ q415) :); have q425 := (Tropic.Mag.ofUnit _ _ q109 _ (@Tropic.Mag.negUnit q17 q55 _ (@Tropic.Mag.ofInv q17 q55 q50 _
                   (Tropic.spot_intro q17 q55 32 q50 7903 rfl rfl) _ _ (@Tropic.spot_intro q17 q55 33 _ 7903 rfl rfl) rfl q341)) :); have q428 := (fun (q426 : Tropic.Good q17 false false (Tropic.Op.inv q17 q50)) =>
                   Tropic.Step.cmp_link _ q59 _ _ (Tropic.Step.promo_cmp _ _ _ _ q333) q322 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q17 q49 q50 9 rfl) (@Iff.mp _ _ (@Tropic.Step.inv_good q17 q50 _ rfl _ _) q426)) :);
                   have q429 := (Tropic.Step.prod_nz q17 (Scale.R.val r) (Tropic.Op.inv q17 q50) q42 (Tropic.Op.divRow q17 (Scale.R.val r) q50) q133 q428 :); have q430 := (Tropic.Mag.ofMul _ _ _ _ q126 _ _
                   (@Tropic.spot_intro q17 q55 33 _ 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 23 q42 7903 rfl rfl) (Tropic.Op.divRow q17 (Scale.R.val r) q50) q429 :); have q431 := (Tropic.Mag.ofUnit _ _ q109 _ q430 :);
                   have q432 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q17 q55 q109 _ (@Tropic.Mag.times q17 q55 q109 _ q138 955) _ (@Tropic.Mag.ofUnit q17 q55 q109 _ (Tropic.Mag.negUnit _ _ _ q337))) _
                   (Tropic.Mag.plus _ _ _ _ q425 _ q431) :); have q472 := (fun (q470 : ¬Tropic.Good q17 true false q45) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q393) (@Iff.mp _ _
                   (@Tropic.Step.pow_odd q17 q36 q44 22 rfl _) (@Iff.mp _ _ (@Tropic.Step.inv_good q17 q44 q45 rfl _ _) (@Tropic.Step.sign_cover q17 q45 q470))) :); have q473 := (Tropic.Step.prod_sign q17 (Scale.R.val r) q45 q46
                   (Tropic.Op.divRow q17 (Scale.R.val r) q44) false false (Classical.byContradiction q189) (Classical.byContradiction q472) :); have q488 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q393) :);
                   have q493 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q17 q55 28 q46 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl) (@Scale.R.mod G q14) q414 (Tropic.Mag.rootMark q17 (Scale.v G)) :);
                   have q498 := (fun (q372 : Tropic.Promo q17 true q2 q20) => have q417 := (Tropic.Step.cmp_link _ q59 _ _ (Tropic.Step.promo_cmp _ _ _ _ q372) q94 :); have q418 := (Tropic.Step.prod_nz q17 q20 q46 q39 rfl q417 q414 :);
                   have q419 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q17 q55 14 q20 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 28 q46 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 20 q39 7903 rfl rfl) rfl q418 :);
                   have q420 := (Tropic.Mag.ofUnit _ _ q109 _ (Tropic.Mag.negUnit _ _ _ q419) :); have q421 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q409 _ q410) _ (Tropic.Mag.plus _ _ _ _ q416 _ q420) :);
                   have q438 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q420 _ q437) _ (@Tropic.Mag.plus q17 q55 q109 _ (@Tropic.Mag.times q17 q55 q109 _ (@Tropic.Mag.strong q17 q55 q109 q109 q18 _
                   (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl) q26 _ (Tropic.spot_intro q17 q55 10 q26 7903 rfl rfl) q110 q30) 954) _ (@Tropic.Mag.times q17 q55 q109 _ (@Tropic.Mag.weak q17 q55 q109 q59 q26 _
                   (Tropic.spot_intro q17 q55 10 q26 7903 rfl rfl) q36 _ (Tropic.spot_intro q17 q55 18 q36 7903 rfl rfl) q394 q29 (Tropic.Mag.twoMark q17 q109)) 955)) :); have q469 := (fun (q467 : ¬Tropic.Good q17 true false q20) =>
                   Tropic.Step.promo_sign _ _ _ _ q372 (Tropic.Step.sign_cover _ _ q467) :); have q474 := (Tropic.Step.prod_sign q17 q20 q46 q39 rfl false false (Classical.byContradiction q469) q473 :); have q476 := (fun
                   (q466 : Tropic.Good q17 true true q39) => Tropic.Step.prod_nz q17 q20 q46 q39 rfl q417 q414 (Tropic.Step.sign_zero _ _ q474 q466) :); have q484 := (fun (q382 : Tropic.Cmp q17 q59 q36 q11) =>
                   have q422 := (Tropic.Mag.plus _ _ _ _ q156 _ (@Tropic.Mag.plus q17 q55 q109 _ (@Tropic.Mag.weak q17 q55 q109 q59 q26 _ (Tropic.spot_intro q17 q55 10 q26 7903 rfl rfl) q36 _
                   (Tropic.spot_intro q17 q55 18 q36 7903 rfl rfl) q394 q29 (Tropic.Mag.twoMark q17 q109)) _ (@Tropic.Mag.times q17 q55 q109 _ (@Tropic.Mag.weak q17 q55 q109 q59 q36 _ (Tropic.spot_intro q17 q55 18 q36 7903 rfl rfl) q11 _
                   (Tropic.spot_intro q17 q55 4 q11 7903 rfl rfl) q382 (Tropic.Step.cmp_link _ q59 _ _ q394 q29) (Tropic.Mag.twoMark q17 q109)) 50)) :); have q455 := (fun (q424 : Tropic.Promo q17 true q39 q43) =>
                   have q433 := (Tropic.Step.cmp_link _ q59 _ _ (Tropic.Step.promo_cmp _ _ _ _ q424) q418 :); have q434 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q17 q55 14 q20 7903 rfl rfl) _ _
                   (Tropic.spot_intro q17 q55 22 q41 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 24 q43 7903 rfl rfl) rfl q433 :); have q435 := (Tropic.Mag.ofUnit _ _ q109 _ q434 :); have q436 := (Tropic.Mag.plus _ _ _ _
                   (Tropic.Mag.plus _ _ _ _ q435 _ q409) _ (@Tropic.Mag.plus q17 q55 q109 _ q410 _ q416) :); have q442 := (fun (q440 : Tropic.Good q17 false false q41) => Tropic.Step.cmp_link _ q59 _ _
                   (Tropic.Step.promo_cmp _ _ _ _ q424) q418 (Tropic.Step.prod_right q17 q20 q41 q43 rfl q440) :); have q447 := (fun (q439 : ¬Tropic.Cmp q17 q59 q41 q42) => have q443 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                   (Tropic.spot_intro q17 q55 23 q42 7903 rfl rfl) q439 :); have q444 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 23))) q443 16 :); have q445 := (Tropic.Lin.plus _ _ _ _ _
                   (@Tropic.Lin.ofZero q17 q55 _ q41 _ (@Tropic.Lin.rzNeg q17 q55 _ q273)) _ q444 :); (Tropic.Lin.finish q17 q55 false q41 true (Tropic.Pack.spot (Nat.pow 7903 22)) (Tropic.spot_intro q17 q55 22 q41 7903 rfl rfl)
                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7903 22)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7903 23)) 16)))) (Tropic.Pack.times
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 23))) 16)) q445 0 q281 q442 :) :); have q448 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q17 q55 22 q41 7903 rfl rfl) _ _
                   (Tropic.spot_intro q17 q55 23 q42 7903 rfl rfl) (Classical.byContradiction q447) q442 (Tropic.Mag.twoMark q17 q109) :); have q449 := (Tropic.Mag.plus _ _ _ _ q448 _ (@Tropic.Mag.times q17 q55 q109 _
                   (@Tropic.Mag.weak q17 q55 q109 q59 q36 _ (Tropic.spot_intro q17 q55 18 q36 7903 rfl rfl) q11 _ (Tropic.spot_intro q17 q55 4 q11 7903 rfl rfl) q382 (Tropic.Step.cmp_link _ q59 _ _ q394 q29)
                   (Tropic.Mag.twoMark q17 q109)) 1000) :); have q450 := (Tropic.Mag.weak _ _ _ q59 _ _ (Tropic.spot_intro q17 q55 20 q39 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 24 q43 7903 rfl rfl)
                   (Tropic.Step.promo_cmp _ _ _ _ q424) q418 (Tropic.Mag.twoMark q17 q109) :); have q451 := (Tropic.Mag.plus _ _ _ _ q450 _ (@Tropic.Mag.plus q17 q55 q109 _ (@Tropic.Mag.times q17 q55 q109 _
                   (@Tropic.Mag.weak q17 q55 q109 q59 q51 _ (Tropic.spot_intro q17 q55 34 q51 7903 rfl rfl) q5 _ (Tropic.spot_intro q17 q55 36 q5 7903 rfl rfl) (Classical.byContradiction q313) q316 (Tropic.Mag.twoMark q17 q109)) 10) _
                   (@Tropic.Mag.times q17 q55 q109 _ (@Tropic.Mag.weak q17 q55 q109 q59 q5 _ (Tropic.spot_intro q17 q55 36 q5 7903 rfl rfl) q49 _ (Tropic.spot_intro q17 q55 31 q49 7903 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q333) q322
                   (Tropic.Mag.twoMark q17 q109)) 10)) :); have q452 := (Tropic.Mag.plus _ _ _ _ q438 _ (Tropic.Mag.plus _ _ _ _ q449 _ q451) :); have q453 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q432 _ q436) _ q452 :);
                   have q454 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 10 q26 7903 rfl rfl) q110 q30 _ q453 (@Tropic.checked q17 q55 _ 7903 rfl rfl) :);
                   (Tropic.Mag.finish _ _ q454 :) :); have q456 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q17 q55 24 q43 7903 rfl rfl) q455 :); have q478 := (fun (q423 : ¬Tropic.Cmp q17 q59 q39 q53) =>
                   have q457 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q17 q55 39 q53 7903 rfl rfl) q423 :); have q458 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 39))) q457 4 :);
                   have q463 := (Tropic.Lin.plus _ _ _ _ _ q458 (Tropic.Pack.spot (Nat.pow 7903 19)) q462 :); have q464 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 24))) q456 _ q463 :);
                   have q465 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q162 _ q165) _ q464 :); (Tropic.Lin.finish q17 q55 true q39 true (Tropic.Pack.spot (Nat.pow 7903 20)) (Tropic.spot_intro q17 q55 20 q39 7903 rfl rfl)
                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7903 38)) (Tropic.Pack.spot (Nat.pow 7903 39))) (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 7903 30)))) 4) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7903 40)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7903 38)) 4)))) (Tropic.Pack.plus
                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7903 21)) (Tropic.Pack.spot (Nat.pow 7903 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 24))))) (Tropic.Pack.swap
                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7903 19)) (Tropic.Pack.spot (Nat.pow 7903 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 21))))))) (Tropic.Pack.times (Tropic.Pack.spot
                   (Nat.pow 7903 30)) 4)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 24))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 39))) 4) (Tropic.Pack.spot
                   (Nat.pow 7903 19))))) q465 0 (@Tropic.checked q17 q55 _ 7903 rfl rfl) q476 :) :); have q479 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q17 q55 20 q39 7903 rfl rfl) _ _
                   (Tropic.spot_intro q17 q55 39 q53 7903 rfl rfl) (Classical.byContradiction q478) q418 (Tropic.Mag.twoMark q17 q109) :); have q481 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q479 _ q480) _
                   (@Tropic.Mag.plus q17 q55 q109 _ (@Tropic.Mag.weak q17 q55 q109 q59 q35 _ (Tropic.spot_intro q17 q55 13 q35 7903 rfl rfl) q2 _ (Tropic.spot_intro q17 q55 5 q2 7903 rfl rfl) (Classical.byContradiction q92) q93
                   (Tropic.Mag.twoMark q17 q109)) _ (@Tropic.Mag.weak q17 q55 q109 q59 q2 _ (Tropic.spot_intro q17 q55 5 q2 7903 rfl rfl) q20 _ (Tropic.spot_intro q17 q55 14 q20 7903 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q372) q94
                   (Tropic.Mag.twoMark q17 q109))) :); have q482 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q403 _ q421) _ (Tropic.Mag.plus _ _ _ _ q422 _ q481) :); have q483 := (Tropic.Mag.forceOut _ _ _ _ _ _
                   (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 10 q26 7903 rfl rfl) q110 q30 _ q482 (@Tropic.checked q17 q55 _ 7903 rfl rfl) :); (Tropic.Mag.finish _ _ q483 :) :);
                   have q485 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q17 q55 4 q11 7903 rfl rfl) q484 :); have q490 := (fun (q381 : ¬Tropic.Promo q17 false q36 q37) => have q486 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                   (Tropic.spot_intro q17 q55 17 q37 7903 rfl rfl) q381 :); have q487 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 4))) q485 (Tropic.Pack.spot (Nat.pow 7903 17)) q486 :);
                   (Tropic.Lin.finish q17 q55 true q36 true (Tropic.Pack.spot (Nat.pow 7903 18)) (Tropic.spot_intro q17 q55 18 q36 7903 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 7903 17)) (Tropic.Pack.spot (Nat.pow 7903 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 4))) (Tropic.Pack.spot
                   (Nat.pow 7903 17)))) (Tropic.Lin.plus _ _ _ _ _ q107 _ q487) 0 (@Tropic.checked q17 q55 _ 7903 rfl rfl) q488 :) :); have q491 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q490) :);
                   have q492 := (Tropic.Step.cmp_link _ q59 _ _ q491 (Tropic.Step.cmp_link _ q59 _ _ q394 q29) :); have q494 := (Tropic.Mag.plus _ _ _ _ q493 _ (@Tropic.Mag.plus q17 q55 _ _ (@Tropic.Mag.times q17 q55 _ _
                   (@Tropic.Mag.weak q17 q55 _ q59 q36 _ (Tropic.spot_intro q17 q55 18 q36 7903 rfl rfl) q37 _ (Tropic.spot_intro q17 q55 17 q37 7903 rfl rfl) q491 (Tropic.Step.cmp_link _ q59 _ _ q394 q29) (Tropic.Mag.twoMark q17
                   (Scale.v G))) 45) _ q243) :); have q495 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q17 q55 _ _ q178 _ (@Tropic.Mag.times q17 q55 _ _ (@Tropic.Mag.strong q17 q55 _ _ q37 _
                   (Tropic.spot_intro q17 q55 17 q37 7903 rfl rfl) q18 _ (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl) q380 q492) 44)) _ q494 :); have q496 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q17 q55 _ _
                   (@Tropic.Mag.plus q17 q55 _ _ (Tropic.Mag.times _ _ _ _ q215 45) _ (@Tropic.Mag.ofUnit q17 q55 _ _ q408)) _ (@Tropic.Mag.plus q17 q55 _ _ (@Tropic.Mag.ofUnit q17 q55 _ _ q407) _ (@Tropic.Mag.ofUnit q17 q55 _ _
                   (Tropic.Mag.negUnit _ _ _ q415)))) _ q495 :); have q497 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q17 q55 17 q37 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl) q380 q492 _ q496
                   (@Tropic.checked q17 q55 _ 7903 rfl rfl) :); (Tropic.Mag.finish _ _ q497 :) :); have q499 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q17 q55 14 q20 7903 rfl rfl) q498 :); have q504 := (fun
                   (q371 : ¬Tropic.Promo q17 true q2 q21) => have q500 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q17 q55 12 q21 7903 rfl rfl) q371 :); have q501 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 7903 14))) q499 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 12))) q500 :); have q502 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q17 q55 _ q2 _ (@Tropic.Lin.radd q17 q55 q21 _
                   (Tropic.spot_intro q17 q55 12 q21 7903 rfl rfl) q20 _ (Tropic.spot_intro q17 q55 14 q20 7903 rfl rfl) q2 _ (Tropic.spot_intro q17 q55 5 q2 7903 rfl rfl) (@Tropic.Op.subRow q17 q2 q20))) _ q501 :);
                   (Tropic.Lin.finish q17 q55 true q2 true (Tropic.Pack.spot (Nat.pow 7903 5)) (Tropic.spot_intro q17 q55 5 q2 7903 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7903 12))
                   (Tropic.Pack.spot (Nat.pow 7903 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 7903 12))))) q502 0 (@Tropic.checked q17 q55 _ 7903 rfl rfl) q360 :) :); have q505 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q504) :); have q532 := (Tropic.Mag.plus _ _ _ _
                   (Tropic.Mag.plus _ _ _ _ q215 _ q531) _ (@Tropic.Mag.plus q17 q55 _ _ (Tropic.Mag.plus _ _ _ _ q98 _ q99) _ (@Tropic.Mag.plus q17 q55 _ _ (@Tropic.Mag.weak q17 q55 _ q59 q35 _
                   (Tropic.spot_intro q17 q55 13 q35 7903 rfl rfl) q2 _ (Tropic.spot_intro q17 q55 5 q2 7903 rfl rfl) (Classical.byContradiction q92) q93 (Tropic.Mag.twoMark q17 (Scale.v G))) _ (@Tropic.Mag.weak q17 q55 _ q59 q2 _
                   (Tropic.spot_intro q17 q55 5 q2 7903 rfl rfl) q21 _ (Tropic.spot_intro q17 q55 12 q21 7903 rfl rfl) q505 q94 (Tropic.Mag.twoMark q17 (Scale.v G))))) :); have q533 := (Tropic.Mag.forceOut _ _ _ _ _ _
                   (Tropic.spot_intro q17 q55 12 q21 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl) q370 (Tropic.Step.cmp_link _ q59 _ _ q505 q94) _ q532 (@Tropic.checked q17 q55 _ 7903 rfl rfl) :);
                   (Tropic.Mag.finish _ _ q533 :) :); have q535 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q17 q55 31 q49 7903 rfl rfl) q534 :); have q540 := (fun (q332 : ¬Tropic.Promo q17 true q5 q52) =>
                   have q536 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q17 q55 35 q52 7903 rfl rfl) q332 :); have q537 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 31))) q535 (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 7903 35))) q536 :); have q538 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q17 q55 _ q5 _ (@Tropic.Lin.radd q17 q55 q52 _ (Tropic.spot_intro q17 q55 35 q52 7903 rfl rfl) q49 _
                   (@Tropic.spot_intro q17 q55 31 q49 7903 rfl rfl) q5 _ (Tropic.spot_intro q17 q55 36 q5 7903 rfl rfl) (@Tropic.Op.subRow q17 q5 q49))) _ q537 :); (Tropic.Lin.finish q17 q55 true q5 true (Tropic.Pack.spot (Nat.pow 7903 36))
                   (Tropic.spot_intro q17 q55 36 q5 7903 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7903 35)) (Tropic.Pack.spot (Nat.pow 7903 31))) (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 7903 36)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 35))))) q538 0 (@Tropic.checked q17 q55 _ 7903 rfl rfl) q319 :) :);
                   have q541 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q540) :); have q614 := (fun (q23 : Tropic.Promo q17 true q2 q20) => have q95 := (Tropic.Step.cmp_link _ q59 _ _
                   (Tropic.Step.promo_cmp _ _ _ _ q23) q94 :); have q96 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q17 q55 14 q20 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl) (@Scale.R.mod G q3) q95
                   (Tropic.Mag.rootMark q17 (Scale.v G)) :); have q100 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q98 _ q99) _ (@Tropic.Mag.plus q17 q55 _ _ (@Tropic.Mag.weak q17 q55 _ q59 q35 _
                   (Tropic.spot_intro q17 q55 13 q35 7903 rfl rfl) q2 _ (Tropic.spot_intro q17 q55 5 q2 7903 rfl rfl) (Classical.byContradiction q92) q93 (Tropic.Mag.twoMark q17 (Scale.v G))) _ (@Tropic.Mag.weak q17 q55 _ q59 q2 _
                   (Tropic.spot_intro q17 q55 5 q2 7903 rfl rfl) q20 _ (Tropic.spot_intro q17 q55 14 q20 7903 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q23) q94 (Tropic.Mag.twoMark q17 (Scale.v G)))) :); have q103 := (fun
                   (q24 : ¬Tropic.Cmp q17 (Scale.v G) q11 q18) => have q97 := (Tropic.Mag.plus _ _ _ _ q96 _ (@Tropic.Mag.times q17 q55 _ _ (@Tropic.Mag.strong q17 q55 _ _ q18 _ (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl) q11 _
                   (Tropic.spot_intro q17 q55 4 q11 7903 rfl rfl) q24 q30) 49) :); have q101 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q57 _ q97) _ q100 :); have q102 := (Tropic.Mag.forceOut _ _ _ _ _ _
                   (@Tropic.spot_intro q17 _ 1 q18 7903 rfl rfl) _ _ (@Tropic.spot_intro q17 _ 4 q11 7903 rfl rfl) q24 q30 _ q101 (@Tropic.checked q17 q55 _ 7903 rfl rfl) :); (Tropic.Mag.finish _ _ q102 :) :);
                   have q104 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q11) (Classical.byContradiction q103) :); have q105 := (@Iff.mp _ (¬Tropic.Cmp q17 (Scale.v G) q18 q37) (@Iff.refl _) q104 :); have q119 := (fun
                   (q116 : Tropic.Promo q17 true q26 q37) => have q117 := (Tropic.Step.cmp_link _ q59 _ _ (Tropic.Step.promo_cmp _ _ _ _ q116) q29 :); have q118 := (Tropic.Mag.forceOut _ _ _ _ _ _
                   (Tropic.spot_intro q17 q55 17 q37 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl) q105 q117 _ (@Tropic.Mag.plus q17 q55 _ _ (@Tropic.Mag.strong q17 q55 _ q109 q18 _
                   (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl) q26 _ (Tropic.spot_intro q17 q55 10 q26 7903 rfl rfl) q110 q30) _ (@Tropic.Mag.weak q17 q55 _ q59 q26 _ (Tropic.spot_intro q17 q55 10 q26 7903 rfl rfl) q37 _
                   (Tropic.spot_intro q17 q55 17 q37 7903 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q116) q29 (Tropic.Mag.twoMark q17 (Scale.v G)))) (@Tropic.checked q17 q55 _ 7903 rfl rfl) :); (Tropic.Mag.finish _ _ q118 :) :);
                   have q120 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q17 q55 17 q37 7903 rfl rfl) q119 :); have q121 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 17))) q120 (Tropic.Pack.spot
                   (Nat.pow 7903 11)) (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q76 q77) :); have q123 := (fun (q111 : ¬Tropic.Promo q17 true q26 q36) => have q114 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                   (Tropic.spot_intro q17 q55 18 q36 7903 rfl rfl) q111 :); have q115 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q26 _ q113) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 18))) q114 :);
                   (Tropic.Lin.finish q17 q55 true q26 true (Tropic.Pack.spot (Nat.pow 7903 10)) (Tropic.spot_intro q17 q55 10 q26 7903 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                   (Tropic.Pack.spot (Nat.pow 7903 17)) (Tropic.Pack.spot (Nat.pow 7903 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7903 11))
                   (Tropic.Pack.spot (Nat.pow 7903 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 18)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 7903 17))) (Tropic.Pack.spot (Nat.pow 7903 11)))) (Tropic.Lin.plus _ _ _ _ _ q115 _ q121) 0 (@Tropic.checked q17 q55 _ 7903 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q17 q27 q26) (@And.left _ _
                   (@Slack_growth _))) :) :); have q124 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q123) :); have q125 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q17 q55 18 q36 7903 rfl rfl) _ _
                   (Tropic.spot_intro q17 q55 41 q54 7903 rfl rfl) _ rfl (Tropic.Step.cmp_link _ q59 _ _ q124 q29) :); have q129 := (fun (q127 : Tropic.Good q17 false false q54) => Tropic.Step.cmp_link _ q59 _ _ q124 q29 (@Iff.mp _ _
                   (@Tropic.Step.pow_zero_link q17 q36 q54 3 rfl) q127) :); have q134 := (Tropic.Step.prod_nz q17 q54 (Scale.R.val r) q53 rfl q129 q133 :); have q135 := (Tropic.Mag.ofMul _ _ _ _
                   (Tropic.spot_intro q17 q55 41 q54 7903 rfl rfl) _ _ q126 _ _ (Tropic.spot_intro q17 q55 39 q53 7903 rfl rfl) rfl q134 :); have q136 := (Tropic.Mag.ofUnit _ _ q109 _ q125 :);
                   have q137 := (Tropic.Mag.ofUnit _ _ q109 _ q135 :); have q139 := (Tropic.Mag.plus _ _ _ _ q136 _ q137 :); have q142 := (fun (q140 : Tropic.Good q17 false false q44) => Tropic.Step.cmp_link _ q59 _ _ q124 q29 (@Iff.mp _ _
                   (@Tropic.Step.pow_zero_link q17 q36 q44 44 rfl) q140) :); have q143 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q17 q55 25 q44 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 26 q45 7903 rfl rfl) rfl q142 :);
                   have q144 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q17 q55 18 q36 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 25 q44 7903 rfl rfl) _ rfl (Tropic.Step.cmp_link _ q59 _ _ q124 q29) :);
                   have q145 := (Tropic.Mag.ofUnit _ _ q109 _ q144 :); have q146 := (Tropic.Mag.ofUnit _ _ q109 _ q143 :); have q149 := (fun (q147 : Tropic.Good q17 false false q45) => Tropic.Step.cmp_link _ q59 _ _ q124 q29 (@Iff.mp _ _
                   (@Tropic.Step.pow_zero_link q17 q36 q44 44 rfl) (@Iff.mp _ _ (@Tropic.Step.inv_good q17 q44 q45 rfl _ _) q147)) :); have q150 := (Tropic.Step.prod_nz q17 (Scale.R.val r) q45 q46 (Tropic.Op.divRow q17
                   (Scale.R.val r) q44) q133 q149 :); have q151 := (Tropic.Mag.ofMul _ _ _ _ q126 _ _ (Tropic.spot_intro q17 q55 26 q45 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 28 q46 7903 rfl rfl) (Tropic.Op.divRow q17
                   (Scale.R.val r) q44) q150 :); have q152 := (Tropic.Mag.ofUnit _ _ q109 _ (Tropic.Mag.negUnit _ _ _ q151) :); have q153 := (Tropic.Mag.ofUnit _ _ q109 _ (@Tropic.Mag.negUnit q17 q55 _ (@Tropic.Mag.ofMul q17 q55 q20 _
                   (Tropic.spot_intro q17 q55 14 q20 7903 rfl rfl) q46 _ (Tropic.spot_intro q17 q55 28 q46 7903 rfl rfl) q39 _ (@Tropic.spot_intro q17 q55 20 q39 7903 rfl rfl) rfl (@Tropic.Step.prod_nz q17 q20 q46 q39 rfl q95 q150))) :);
                   have q154 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q145 _ q146) _ (Tropic.Mag.plus _ _ _ _ q152 _ q153) :); have q155 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q138 _ q139) _ q154 :);
                   have q157 := (Tropic.Mag.weak _ _ _ q59 _ _ (Tropic.spot_intro q17 q55 10 q26 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 18 q36 7903 rfl rfl) q124 q29 (Tropic.Mag.twoMark q17 q109) :);
                   have q168 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q17 q55 _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q56) _ (@Tropic.Mag.times q17 q55 _ _ (@Tropic.Mag.ofUnit q17 q55 _ _ q144) 20)) _ (@Tropic.Mag.plus q17 q55 _ _
                   (@Tropic.Mag.times q17 q55 _ _ (@Tropic.Mag.ofUnit q17 q55 _ _ q143) 20) _ (@Tropic.Mag.times q17 q55 _ _ (@Tropic.Mag.ofUnit q17 q55 _ _ (Tropic.Mag.negUnit _ _ _ q151)) 20)) :); have q169 := (Tropic.Mag.ofUnit _ _
                   (Scale.v G) _ (@Tropic.Mag.negUnit q17 q55 _ (@Tropic.Mag.ofMul q17 q55 q20 _ (Tropic.spot_intro q17 q55 14 q20 7903 rfl rfl) q46 _ (Tropic.spot_intro q17 q55 28 q46 7903 rfl rfl) q39 _
                   (Tropic.spot_intro q17 q55 20 q39 7903 rfl rfl) rfl (@Tropic.Step.prod_nz q17 q20 q46 q39 rfl q95 q150))) :); have q179 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q169 20) _
                   (Tropic.Mag.times _ _ _ _ q178 20) :); have q186 := (fun (q184 : ¬Tropic.Good q17 true false q20) => Tropic.Step.promo_sign _ _ _ _ q23 (Tropic.Step.sign_cover _ _ q184) :); have q192 := (fun
                   (q190 : ¬Tropic.Good q17 true false q45) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q123) (@Iff.mp _ _ (@Tropic.Step.pow_odd q17 q36 q44 22 rfl _) (@Iff.mp _ _ (@Tropic.Step.inv_good q17 q44 q45 rfl _ _)
                   (@Tropic.Step.sign_cover q17 q45 q190))) :); have q193 := (Tropic.Step.prod_sign q17 (Scale.R.val r) q45 q46 (Tropic.Op.divRow q17 (Scale.R.val r) q44) false false (Classical.byContradiction q189)
                   (Classical.byContradiction q192) :); have q194 := (Tropic.Step.prod_sign q17 q20 q46 q39 rfl false false (Classical.byContradiction q186) q193 :); have q195 := (fun (q183 : Tropic.Promo q17 false q40 q39) =>
                   Tropic.Step.promo_sign _ _ _ _ q183 q194 :); have q196 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q17 q55 20 q39 7903 rfl rfl) q195 :); have q202 := (fun (q180 : ¬Tropic.Promo q17 true q40 q38) =>
                   have q182 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q17 q55 21 q38 7903 rfl rfl) q180 :); have q197 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 21))) q182 (Tropic.Pack.spot
                   (Nat.pow 7903 20)) q196 :); (Tropic.Lin.finish q17 q55 true q40 true (Tropic.Pack.spot (Nat.pow 7903 19)) (Tropic.spot_intro q17 q55 19 q40 7903 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7903 19)) (Tropic.Pack.spot (Nat.pow 7903 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 21))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 7903 21))) (Tropic.Pack.spot (Nat.pow 7903 20)))) (Tropic.Lin.plus _ _ _ _ _ q181 _ q197) 0 (@Tropic.checked q17 q55 _ 7903 rfl rfl) q200 :) :); have q203 := (Tropic.Step.promo_cmp _ _ _ _
                   (Classical.byContradiction q202) :); have q208 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q17 q55 21 q38 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl) (@Scale.R.mod G (q9 - q13))
                   (Tropic.Step.cmp_link _ q59 _ _ q203 q207) (Tropic.Mag.rootMark q17 (Scale.v G)) :); have q209 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q208 20) _ (@Tropic.Mag.ofUnit q17 q55 _ _
                   (@Tropic.Mag.ofPow q17 q55 q11 _ (Tropic.spot_intro q17 q55 4 q11 7903 rfl rfl) q51 _ (@Tropic.spot_intro q17 q55 34 q51 7903 rfl rfl) 100 rfl (@Tropic.Step.cmp_link q17 q59 q26 q11
                   (Classical.byContradiction q80) q29))) :); have q210 := (Tropic.Mag.plus _ _ _ _ q168 _ (Tropic.Mag.plus _ _ _ _ q179 _ q209) :); have q250 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q123) :);
                   have q544 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q17 q55 _ _ (@Tropic.Mag.times q17 q55 _ _ (@Tropic.Mag.ofUnit q17 q55 _ _ q143) 20) _ (@Tropic.Mag.times q17 q55 _ _ (@Tropic.Mag.ofUnit q17 q55 _ _
                   (Tropic.Mag.negUnit _ _ _ q151)) 20)) _ q179 :); have q566 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q17 q55 q109 _ q153 _ q437) _ (@Tropic.Mag.plus q17 q55 q109 _ (@Tropic.Mag.times q17 q55 q109 _
                   (@Tropic.Mag.strong q17 q55 q109 q109 q18 _ (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl) q26 _ (Tropic.spot_intro q17 q55 10 q26 7903 rfl rfl) q110 q30) 954) _ (@Tropic.Mag.times q17 q55 q109 _ q157 955)) :);
                   have q585 := (fun (q166 : Tropic.Promo q17 true q39 q43) => have q216 := (Tropic.Step.cmp_link _ q59 _ _ (Tropic.Step.promo_cmp _ _ _ _ q166) (Tropic.Step.prod_nz q17 q20 q46 q39 rfl q95 q150) :);
                   have q217 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q17 q55 14 q20 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 22 q41 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 24 q43 7903 rfl rfl) rfl q216 :);
                   have q218 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q217) _ (@Tropic.Mag.ofUnit q17 q55 _ _ q144) :); have q219 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q215 45) _ q218 :);
                   have q220 := (Tropic.Mag.plus _ _ _ _ q219 _ (@Tropic.Mag.plus q17 q55 _ _ (@Tropic.Mag.ofUnit q17 q55 _ _ q143) _ (@Tropic.Mag.plus q17 q55 _ _ (@Tropic.Mag.ofUnit q17 q55 _ _
                   (Tropic.Mag.negUnit _ _ _ q151)) _ q169)) :); have q223 := (fun (q221 : Tropic.Good q17 false false q41) => Tropic.Step.cmp_link _ q59 _ _ (Tropic.Step.promo_cmp _ _ _ _ q166)
                   (Tropic.Step.prod_nz q17 q20 q46 q39 rfl q95 q150) (Tropic.Step.prod_right q17 q20 q41 q43 rfl q221) :); have q224 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q17 q55 22 q41 7903 rfl rfl) _ _
                   (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl) (@Scale.R.mod G q8) q223 (Tropic.Mag.rootMark q17 (Scale.v G)) :); have q226 := (Tropic.Mag.weak _ _ _ q59 _ _ (Tropic.spot_intro q17 q55 20 q39 7903 rfl rfl) _ _
                   (Tropic.spot_intro q17 q55 24 q43 7903 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q166) (Tropic.Step.prod_nz q17 q20 q46 q39 rfl q95 q150) (Tropic.Mag.twoMark q17 (Scale.v G)) :); have q247 := (fun
                   (q213 : Tropic.Promo q17 false q36 q37) => have q214 := (Tropic.Step.cmp_link _ q59 _ _ (Tropic.Step.promo_cmp _ _ _ _ q213) (Tropic.Step.cmp_link _ q59 _ _ q124 q29) :); have q225 := (Tropic.Mag.plus _ _ _ _ q224 _
                   (@Tropic.Mag.times q17 q55 _ _ (@Tropic.Mag.strong q17 q55 _ _ q37 _ (Tropic.spot_intro q17 q55 17 q37 7903 rfl rfl) q18 _ (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl) q105 q214) 44) :);
                   have q244 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q17 q55 _ _ (@Tropic.Mag.weak q17 q55 _ q59 q36 _ (Tropic.spot_intro q17 q55 18 q36 7903 rfl rfl) q37 _ (Tropic.spot_intro q17 q55 17 q37 7903 rfl rfl)
                   (Tropic.Step.promo_cmp _ _ _ _ q213) (Tropic.Step.cmp_link _ q59 _ _ q124 q29) (Tropic.Mag.twoMark q17 (Scale.v G))) 45) _ (Tropic.Mag.plus _ _ _ _ q226 _ q243) :); have q245 := (Tropic.Mag.plus _ _ _ _
                   (Tropic.Mag.plus _ _ _ _ q178 _ q225) _ q244 :); have q246 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q17 q55 17 q37 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl) q105 q214 _
                   (Tropic.Mag.plus _ _ _ _ q220 _ q245) (@Tropic.checked q17 q55 _ 7903 rfl rfl) :); (Tropic.Mag.finish _ _ q246 :) :); have q248 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                   (Tropic.spot_intro q17 q55 17 q37 7903 rfl rfl) q247 :); have q252 := (fun (q211 : ¬Tropic.Cmp q17 q59 q36 q11) => have q212 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                   (Tropic.spot_intro q17 q55 4 q11 7903 rfl rfl) q211 :); have q249 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 4))) q212 (Tropic.Pack.spot (Nat.pow 7903 17)) q248 :);
                   (Tropic.Lin.finish q17 q55 true q36 true (Tropic.Pack.spot (Nat.pow 7903 18)) (Tropic.spot_intro q17 q55 18 q36 7903 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 7903 17)) (Tropic.Pack.spot (Nat.pow 7903 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 4))) (Tropic.Pack.spot
                   (Nat.pow 7903 17)))) (Tropic.Lin.plus _ _ _ _ _ q107 _ q249) 0 (@Tropic.checked q17 q55 _ 7903 rfl rfl) q250 :) :); have q253 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q17 q55 18 q36 7903 rfl rfl) _ _
                   (Tropic.spot_intro q17 q55 4 q11 7903 rfl rfl) (Classical.byContradiction q252) (Tropic.Step.cmp_link _ q59 _ _ q124 q29) (Tropic.Mag.twoMark q17 (Scale.v G)) :); have q254 := (Tropic.Mag.plus _ _ _ _
                   (@Tropic.Mag.times q17 q55 _ _ q98 20) _ (Tropic.Mag.times _ _ _ _ q253 900) :); have q255 := (Tropic.Mag.plus _ _ _ _ q254 _ (@Tropic.Mag.plus q17 q55 _ _ (@Tropic.Mag.times q17 q55 _ _ q226 20) _
                   (@Tropic.Mag.times q17 q55 _ _ q99 20)) :); have q283 := (fun (q277 : ¬Tropic.Cmp q17 q59 q41 q42) => have q278 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q17 q55 23 q42 7903 rfl rfl) q277 :);
                   have q279 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 23))) q278 16 :); have q280 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q17 q55 _ q41 _
                   (@Tropic.Lin.rzNeg q17 q55 _ q273)) _ q279 :); (Tropic.Lin.finish q17 q55 false q41 true (Tropic.Pack.spot (Nat.pow 7903 22)) (Tropic.spot_intro q17 q55 22 q41 7903 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                   (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7903 22)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7903 23)) 16)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 7903 23))) 16)) q280 0 q281 q223 :) :); have q286 := (fun (q276 : Tropic.Good q17 true true q42) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q283) q223 (Tropic.Step.sign_zero _ _ q284 q276) :);
                   have q288 := (fun (q271 : ¬Tropic.Promo q17 true q42 q41) => have q274 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q17 q55 22 q41 7903 rfl rfl) q271 :); have q275 := (Tropic.Lin.plus _ _ _ _ _
                   (Tropic.Lin.ofZero _ _ true q42 _ q273) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 22))) q274 :); (Tropic.Lin.finish q17 q55 true q42 true (Tropic.Pack.spot (Nat.pow 7903 23))
                   (Tropic.spot_intro q17 q55 23 q42 7903 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7903 22)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                   (Nat.pow 7903 23)) 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 22)))) q275 15 (@Tropic.checked q17 q55 _ 7903 rfl rfl) q286 :) :); have q290 := (fun (q270 : ¬Tropic.Good q17 true false q41) =>
                   Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q288) (Tropic.Step.sign_cover _ _ q270) :); have q291 := (Tropic.Step.prod_sign q17 q20 q41 q43 rfl false false (Classical.byContradiction q186)
                   (Classical.byContradiction q290) :); have q293 := (fun (q269 : Tropic.Good q17 true true q43) => Tropic.Step.cmp_link _ q59 _ _ (Tropic.Step.promo_cmp _ _ _ _ q166) (Tropic.Step.prod_nz q17 q20 q46 q39 rfl q95 q150)
                   (Tropic.Step.sign_zero _ _ q291 q269) :); have q295 := (fun (q256 : ¬Tropic.Cmp q17 q59 q43 q38) => have q266 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q17 q55 21 q38 7903 rfl rfl) q256 :);
                   have q267 := (Tropic.Lin.plus _ _ _ _ _ q265 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 21))) q266 :); have q268 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q260 _ q262) _ q267 :);
                   (Tropic.Lin.finish q17 q55 true q43 true (Tropic.Pack.spot (Nat.pow 7903 24)) (Tropic.spot_intro q17 q55 24 q43 7903 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7903 38)) (Tropic.Pack.spot (Nat.pow 7903 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 30))))) 4) (Tropic.Pack.plus (Tropic.Pack.swap
                   (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7903 40)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7903 38)) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 7903 21)) (Tropic.Pack.spot (Nat.pow 7903 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 24)))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 30))) 4)) (Tropic.Pack.plus
                   (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7903 39)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 21))))) q268 0 (@Tropic.checked q17 q55 _ 7903 rfl rfl) q293 :) :); have q296 := (Tropic.Mag.weak _ _ _ _ _ _
                   (Tropic.spot_intro q17 q55 24 q43 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 21 q38 7903 rfl rfl) (Classical.byContradiction q295) q216 (Tropic.Mag.twoMark q17 (Scale.v G)) :); have q324 := (Tropic.Mag.plus _ _ _ _
                   (Tropic.Mag.times _ _ _ _ q296 20) _ q323 :); have q325 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q17 q55 _ _ q243 20) _ q324 :); have q326 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q17 q55 _ _
                   (@Tropic.Mag.times q17 q55 _ _ (@Tropic.Mag.weak q17 q55 _ q59 q35 _ (Tropic.spot_intro q17 q55 13 q35 7903 rfl rfl) q2 _ (Tropic.spot_intro q17 q55 5 q2 7903 rfl rfl) (Classical.byContradiction q92) q93
                   (Tropic.Mag.twoMark q17 (Scale.v G))) 20) _ (@Tropic.Mag.times q17 q55 _ _ (@Tropic.Mag.weak q17 q55 _ q59 q2 _ (Tropic.spot_intro q17 q55 5 q2 7903 rfl rfl) q20 _ (Tropic.spot_intro q17 q55 14 q20 7903 rfl rfl)
                   (Tropic.Step.promo_cmp _ _ _ _ q23) q94 (Tropic.Mag.twoMark q17 (Scale.v G))) 20)) _ q325 :); have q327 := (Tropic.Mag.plus _ _ _ _ q210 _ (Tropic.Mag.plus _ _ _ _ q255 _ q326) :); have q329 := (fun
                   (q167 : ¬Tropic.Cmp q17 (Scale.v G) q5 q18) => have q328 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 36 q5 7903 rfl rfl) q167 q30 _ q327
                   (@Tropic.checked q17 q55 _ 7903 rfl rfl) :); (Tropic.Mag.finish _ _ q328 :) :); have q330 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q5) (Classical.byContradiction q329) :); have q331 := (@Iff.mp _ (¬Tropic.Cmp q17
                   (Scale.v G) q18 q52) (@Iff.refl _) q330 :); have q542 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q17 q55 _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q217) 20) _ (@Tropic.Mag.times q17 q55 _ _
                   (@Tropic.Mag.ofUnit q17 q55 _ _ q144) 20) :); have q543 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q215 9) _ q542 :); have q545 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q17 q55 _ _ q224 20) _
                   (@Tropic.Mag.plus q17 q55 _ _ (@Tropic.Mag.times q17 q55 _ _ (@Tropic.Mag.strong q17 q55 _ _ q52 _ (Tropic.spot_intro q17 q55 35 q52 7903 rfl rfl) q18 _ (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl) q331
                   (Tropic.Step.cmp_link _ q59 _ _ q541 q322)) 8) _ (@Tropic.Mag.times q17 q55 _ _ q345 9)) :); have q555 := (fun (q550 : Tropic.Good q17 false false q49) => have q552 := (@Iff.mpr (Tropic.Good q17 false false q50)
                   (Tropic.Good q17 false false q49) (Tropic.Step.pow_zero_link q17 q49 q50 9 rfl) q550 :); have q553 := (Tropic.Step.prod_right _ (Scale.R.val r) _ q42 (Tropic.Op.divRow q17 (Scale.R.val r) q50) (Iff.mpr q551 q552) :);
                   (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q283) q223 q553 :) :); have q556 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q17 q55 31 q49 7903 rfl rfl) _ _
                   (Tropic.spot_intro q17 q55 32 q50 7903 rfl rfl) _ rfl q555 :); have q557 := (Tropic.Mag.ofUnit _ _ q109 _ (Tropic.Mag.negUnit _ _ _ q556) :); have q558 := (Tropic.Mag.plus _ _ _ _
                   (Tropic.Mag.times _ _ _ _ q138 955) _ q557 :); have q561 := (fun (q559 : Tropic.Good q17 false false q50) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q283) q223 (@Tropic.Step.prod_right q17 _ _ q42
                   (Tropic.Op.divRow q17 (Scale.R.val r) q50) (@Iff.mpr _ _ q551 q559)) :); have q562 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q17 q55 32 q50 7903 rfl rfl) _ _
                   (@Tropic.spot_intro q17 q55 33 _ 7903 rfl rfl) rfl q561 :); have q563 := (Tropic.Mag.ofUnit _ _ q109 _ (Tropic.Mag.negUnit _ _ _ q562) :); have q564 := (Tropic.Mag.plus _ _ _ _ q563 _ (@Tropic.Mag.ofUnit q17 q55 q109 _
                   (@Tropic.Mag.ofMul q17 q55 _ _ q126 _ _ (@Tropic.spot_intro q17 q55 33 _ 7903 rfl rfl) q42 _ (Tropic.spot_intro q17 q55 23 q42 7903 rfl rfl) (Tropic.Op.divRow q17 (Scale.R.val r) q50)
                   (@Tropic.Step.cmp_link q17 q59 q41 q42 (Classical.byContradiction q283) q223))) :); have q565 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q558 _ q564) _ (@Tropic.Mag.plus q17 q55 q109 _
                   (@Tropic.Mag.plus q17 q55 q109 _ (@Tropic.Mag.ofUnit q17 q55 q109 _ q217) _ q145) _ (@Tropic.Mag.plus q17 q55 q109 _ q146 _ q152)) :); have q567 := (Tropic.Mag.weak _ _ _ q59 _ _
                   (Tropic.spot_intro q17 q55 20 q39 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 24 q43 7903 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q166) (Tropic.Step.prod_nz q17 q20 q46 q39 rfl q95 q150) (Tropic.Mag.twoMark q17 q109) :);
                   have q572 := (fun (q549 : Tropic.Promo q17 true q51 q49) => have q568 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q17 q55 q109 _ (@Tropic.Mag.weak q17 q55 q109 q59 q51 _
                   (Tropic.spot_intro q17 q55 34 q51 7903 rfl rfl) q49 _ (Tropic.spot_intro q17 q55 31 q49 7903 rfl rfl) (@Tropic.Step.promo_cmp q17 q51 q49 _ q549) q316 (Tropic.Mag.twoMark q17 q109)) 10) _ q567 :);
                   have q569 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q17 q55 q109 _ (@Tropic.Mag.weak q17 q55 q109 q59 q41 _ (Tropic.spot_intro q17 q55 22 q41 7903 rfl rfl) q42 _ (Tropic.spot_intro q17 q55 23 q42 7903 rfl rfl)
                   (Classical.byContradiction q283) q223 (Tropic.Mag.twoMark q17 q109)) _ (@Tropic.Mag.times q17 q55 q109 _ (@Tropic.Mag.weak q17 q55 q109 q59 q36 _ (Tropic.spot_intro q17 q55 18 q36 7903 rfl rfl) q11 _
                   (Tropic.spot_intro q17 q55 4 q11 7903 rfl rfl) (Classical.byContradiction q252) (Tropic.Step.cmp_link _ q59 _ _ q124 q29) (Tropic.Mag.twoMark q17 q109)) 1000)) _ q568 :); have q570 := (Tropic.Mag.plus _ _ _ _ q565 _
                   (Tropic.Mag.plus _ _ _ _ q566 _ q569) :); have q571 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 10 q26 7903 rfl rfl) q110 q30 _ q570
                   (@Tropic.checked q17 q55 _ 7903 rfl rfl) :); (Tropic.Mag.finish _ _ q571 :) :); have q573 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q17 q55 31 q49 7903 rfl rfl) q572 :);
                   have q574 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q51 _ q548) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 31))) q573 :); have q578 := (fun (q546 : ¬Tropic.Promo q17 true q51 q52) =>
                   have q575 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q17 q55 35 q52 7903 rfl rfl) q546 :); have q576 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 35))) q575 (Tropic.Pack.spot
                   (Nat.pow 7903 37)) (Tropic.Lin.ofGood _ _ _ q51 _ _ _ q299 q307) :); (Tropic.Lin.finish q17 q55 true q51 true (Tropic.Pack.spot (Nat.pow 7903 34)) (Tropic.spot_intro q17 q55 34 q51 7903 rfl rfl) (Tropic.Pack.plus
                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7903 35)) (Tropic.Pack.spot (Nat.pow 7903 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 36)))) (Tropic.Pack.swap
                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7903 37)) (Tropic.Pack.spot (Nat.pow 7903 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 36)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 7903 31)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 35))) (Tropic.Pack.spot (Nat.pow 7903 37)))) (Tropic.Lin.plus _ _ _ _ _ q574 _ q576) 0
                   (@Tropic.checked q17 q55 _ 7903 rfl rfl) q311 :) :); have q579 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q578) :); have q580 := (Tropic.Mag.weak _ _ _ q59 _ _
                   (Tropic.spot_intro q17 q55 34 q51 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 35 q52 7903 rfl rfl) q579 q316 (Tropic.Mag.twoMark q17 (Scale.v G)) :); have q581 := (Tropic.Mag.plus _ _ _ _
                   (Tropic.Mag.times _ _ _ _ q253 900) _ (Tropic.Mag.times _ _ _ _ q580 9) :); have q582 := (Tropic.Mag.plus _ _ _ _ q581 _ (@Tropic.Mag.plus q17 q55 _ _ (@Tropic.Mag.times q17 q55 _ _ q226 20) _
                   (@Tropic.Mag.times q17 q55 _ _ q243 20)) :); have q583 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q543 _ q544) _ (Tropic.Mag.plus _ _ _ _ q545 _ q582) :); have q584 := (Tropic.Mag.forceOut _ _ _ _ _ _
                   (Tropic.spot_intro q17 q55 35 q52 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl) q331 (Tropic.Step.cmp_link _ q59 _ _ q541 q322) _ q583 (@Tropic.checked q17 q55 _ 7903 rfl rfl) :);
                   (Tropic.Mag.finish _ _ q584 :) :); have q586 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q17 q55 24 q43 7903 rfl rfl) q585 :); have q594 := (fun (q592 : Tropic.Good q17 true true q39) =>
                   Tropic.Step.prod_nz q17 q20 q46 q39 rfl q95 q150 (Tropic.Step.sign_zero _ _ q194 q592) :); have q596 := (fun (q159 : ¬Tropic.Cmp q17 q59 q39 q53) => have q587 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                   (Tropic.spot_intro q17 q55 39 q53 7903 rfl rfl) q159 :); have q588 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 39))) q587 4 :); have q589 := (Tropic.Lin.plus _ _ _ _ _ q588
                   (Tropic.Pack.spot (Nat.pow 7903 19)) q462 :); have q590 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 24))) q586 _ q589 :); have q591 := (Tropic.Lin.plus _ _ _ _ _
                   (Tropic.Lin.plus _ _ _ _ _ q162 _ q165) _ q590 :); (Tropic.Lin.finish q17 q55 true q39 true (Tropic.Pack.spot (Nat.pow 7903 20)) (Tropic.spot_intro q17 q55 20 q39 7903 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7903 38)) (Tropic.Pack.spot (Nat.pow 7903 39))) (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 7903 30)))) 4) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7903 40)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7903 38)) 4)))) (Tropic.Pack.plus (Tropic.Pack.swap
                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7903 21)) (Tropic.Pack.spot (Nat.pow 7903 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 24))))) (Tropic.Pack.swap (Tropic.Pack.plus
                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7903 19)) (Tropic.Pack.spot (Nat.pow 7903 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 21))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7903 30)) 4))
                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 24))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 39))) 4) (Tropic.Pack.spot (Nat.pow 7903 19))))) q591 0
                   (@Tropic.checked q17 q55 _ 7903 rfl rfl) q594 :) :); have q597 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q17 q55 20 q39 7903 rfl rfl) _ _ (Tropic.spot_intro q17 q55 39 q53 7903 rfl rfl)
                   (Classical.byContradiction q596) (Tropic.Step.prod_nz q17 q20 q46 q39 rfl q95 q150) (Tropic.Mag.twoMark q17 q109) :); have q598 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q597 _ q480) _
                   (@Tropic.Mag.plus q17 q55 q109 _ (@Tropic.Mag.weak q17 q55 q109 q59 q35 _ (Tropic.spot_intro q17 q55 13 q35 7903 rfl rfl) q2 _ (Tropic.spot_intro q17 q55 5 q2 7903 rfl rfl) (Classical.byContradiction q92) q93
                   (Tropic.Mag.twoMark q17 q109)) _ (@Tropic.Mag.weak q17 q55 q109 q59 q2 _ (Tropic.spot_intro q17 q55 5 q2 7903 rfl rfl) q20 _ (Tropic.spot_intro q17 q55 14 q20 7903 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q23) q94
                   (Tropic.Mag.twoMark q17 q109))) :); have q601 := (fun (q108 : Tropic.Cmp q17 q59 q36 q11) => have q158 := (Tropic.Mag.plus _ _ _ _ q157 _ (@Tropic.Mag.times q17 q55 q109 _ (@Tropic.Mag.weak q17 q55 q109 q59 q36 _
                   (Tropic.spot_intro q17 q55 18 q36 7903 rfl rfl) q11 _ (Tropic.spot_intro q17 q55 4 q11 7903 rfl rfl) q108 (Tropic.Step.cmp_link _ q59 _ _ q124 q29) (Tropic.Mag.twoMark q17 q109)) 50) :);
                   have q599 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q156 _ q158) _ q598 :); have q600 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl) _ _
                   (Tropic.spot_intro q17 q55 10 q26 7903 rfl rfl) q110 q30 _ (Tropic.Mag.plus _ _ _ _ q155 _ q599) (@Tropic.checked q17 q55 _ 7903 rfl rfl) :); (Tropic.Mag.finish _ _ q600 :) :);
                   have q602 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q17 q55 4 q11 7903 rfl rfl) q601 :); have q606 := (fun (q106 : ¬Tropic.Promo q17 false q36 q37) => have q603 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                   (Tropic.spot_intro q17 q55 17 q37 7903 rfl rfl) q106 :); have q604 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 4))) q602 (Tropic.Pack.spot (Nat.pow 7903 17)) q603 :);
                   (Tropic.Lin.finish q17 q55 true q36 true (Tropic.Pack.spot (Nat.pow 7903 18)) (Tropic.spot_intro q17 q55 18 q36 7903 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 7903 17)) (Tropic.Pack.spot (Nat.pow 7903 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 4))) (Tropic.Pack.spot
                   (Nat.pow 7903 17)))) (Tropic.Lin.plus _ _ _ _ _ q107 _ q604) 0 (@Tropic.checked q17 q55 _ 7903 rfl rfl) q250 :) :); have q607 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q606) :);
                   have q608 := (Tropic.Step.cmp_link _ q59 _ _ q607 (Tropic.Step.cmp_link _ q59 _ _ q124 q29) :); have q609 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q17 q55 28 q46 7903 rfl rfl) _ _
                   (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl) (@Scale.R.mod G q14) q150 (Tropic.Mag.rootMark q17 (Scale.v G)) :); have q610 := (Tropic.Mag.plus _ _ _ _ q609 _ (@Tropic.Mag.plus q17 q55 _ _ (@Tropic.Mag.times q17 q55 _ _
                   (@Tropic.Mag.weak q17 q55 _ q59 q36 _ (Tropic.spot_intro q17 q55 18 q36 7903 rfl rfl) q37 _ (Tropic.spot_intro q17 q55 17 q37 7903 rfl rfl) q607 (Tropic.Step.cmp_link _ q59 _ _ q124 q29) (Tropic.Mag.twoMark q17
                   (Scale.v G))) 45) _ q243) :); have q611 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q17 q55 _ _ q178 _ (@Tropic.Mag.times q17 q55 _ _ (@Tropic.Mag.strong q17 q55 _ _ q37 _
                   (Tropic.spot_intro q17 q55 17 q37 7903 rfl rfl) q18 _ (Tropic.spot_intro q17 q55 1 q18 7903 rfl rfl) q105 q608) 44)) _ q610 :); have q612 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q17 q55 _ _
                   (@Tropic.Mag.plus q17 q55 _ _ (Tropic.Mag.times _ _ _ _ q215 45) _ (@Tropic.Mag.ofUnit q17 q55 _ _ q144)) _ (@Tropic.Mag.plus q17 q55 _ _ (@Tropic.Mag.ofUnit q17 q55 _ _ q143) _ (@Tropic.Mag.ofUnit q17 q55 _ _
                   (Tropic.Mag.negUnit _ _ _ q151)))) _ q611 :); have q613 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q17 _ 17 _ 7903 rfl rfl) _ _ (@Tropic.spot_intro q17 _ 1 q18 7903 rfl rfl) q105 q608 _ q612
                   (@Tropic.checked q17 q55 _ 7903 rfl rfl) :); (Tropic.Mag.finish _ _ q613 :) :); have q615 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q17 q55 14 q20 7903 rfl rfl) q614 :); have q620 := (fun
                   (q22 : ¬Tropic.Promo q17 true q2 q21) => have q616 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q17 q55 12 q21 7903 rfl rfl) q22 :); have q617 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 7903 14))) q615 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 12))) q616 :); have q618 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q17 _ _ q2 _ (@Tropic.Lin.radd q17 _ q21 _
                   (@Tropic.spot_intro q17 _ 12 q21 7903 rfl rfl) q20 _ (@Tropic.spot_intro q17 _ 14 q20 7903 rfl rfl) q2 _ (@Tropic.spot_intro q17 _ 5 q2 7903 rfl rfl) (@Tropic.Op.subRow q17 q2 q20))) _ q617 :);
                   (Tropic.Lin.finish q17 q55 true q2 true (Tropic.Pack.spot (Nat.pow 7903 5)) (@Tropic.spot_intro q17 _ 5 q2 7903 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7903 12))
                   (Tropic.Pack.spot (Nat.pow 7903 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7903 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 7903 12))))) q618 0 (@Tropic.checked q17 q55 _ 7903 rfl rfl) q360 :) :); have q621 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q620) :); have q622 := (Tropic.Mag.plus _ _ _ _
                   (Tropic.Mag.plus _ _ _ _ q215 _ q531) _ (@Tropic.Mag.plus q17 q55 _ _ (Tropic.Mag.plus _ _ _ _ q98 _ q99) _ (@Tropic.Mag.plus q17 q55 _ _ (@Tropic.Mag.weak q17 q55 _ q59 q35 _
                   (Tropic.spot_intro q17 q55 13 q35 7903 rfl rfl) q2 _ (Tropic.spot_intro q17 q55 5 q2 7903 rfl rfl) (Classical.byContradiction q92) q93 (Tropic.Mag.twoMark q17 (Scale.v G))) _ (@Tropic.Mag.weak q17 q55 _ q59 q2 _
                   (Tropic.spot_intro q17 q55 5 q2 7903 rfl rfl) q21 _ (Tropic.spot_intro q17 q55 12 q21 7903 rfl rfl) q621 q94 (Tropic.Mag.twoMark q17 (Scale.v G))))) :); have q624 := (fun (q19 : ¬Tropic.Cmp q17 (Scale.v G) q18 q21) =>
                   have q623 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q17 _ 12 q21 7903 rfl rfl) _ _ (@Tropic.spot_intro q17 _ 1 q18 7903 rfl rfl) q19 (Tropic.Step.cmp_link _ q59 _ _ q621 q94) _ q622
                   (@Tropic.checked q17 q55 _ 7903 rfl rfl) :); (Tropic.Mag.finish _ _ q623 :) :); have q626 := (fun (q15 : Tropic.Cmp q17 (Scale.v G) q2 q18) => @Iff.mp _ (¬Tropic.Cmp q17 (Scale.v G) q18 q21) (@Iff.refl _)
                   (@Tropic.Op.impApp _ _ (@Scale.res_approx G q2) q15) (Classical.byContradiction q624) :); have q663 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 1 _ 7903 rfl rfl) _ _
                   (@Tropic.spot_intro _ _ 5 q2 7903 rfl rfl) q626 q30 _ q662 (@Tropic.checked q17 q55 _ 7903 rfl rfl) :); (Tropic.Mag.finish _ _ q663 :)
                 exact Classical.byContradiction q664)
  rw [← Scale.sum_const, ← ld.sum_step]
  (suffices q0 : ∀ (i : NSA.Obj.El Time), billAvg Y i S T ≤ 16 * fee r - 4 * (d (hval i + 1) - d (hval i)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q7 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El Time) (q3 : Plot q2) => have q4 := (Plot.app (@legal_billAvg G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q5 := (Plot.app (Plot.app (Plot.app q4
        (ly q1)) q3) (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) S q1) :); (Plot.app q5 (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) T q1) :)
      let q8 : (Space.{1}) := Space.witness (internalSpace Dyn)
      have q9 := @legal_fun (NSA.Obj.El Time) (fun x => Scale.R G) (internalSpace Dyn) q8 (instLawElInternalSpaceDyn Time) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => billAvg Y i S T) q7
      have q10 := @Scale.small_hFinite _ _ this
      let q11 := HMeasure.count (HFinset.univ Time)
      have q12 := @instTestableOfAir _ (@instAirOfSmallRoot _ instSmallRootTime)
      have q13 := @testable_sub _ (HFinset.pred (HFinset.univ Time)) q12
      have q14 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q13
      have q15 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ this)
      have q16 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Time) Scale.sum (instSummatorRElReval q11) (fun i => billAvg Y i S T) q9
      have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
      have q22 := fun (q17 : Probe) (q18 : NSA.Obj.El q17.obj → NSA.Obj.El Time) (q19 : Plot q18) => @legal_auto _ _ _ (Scale.instAllLegalR G) (16 * fee r) q17
      have q23 := @legal_fun (NSA.Obj.El Time) (fun x => Scale.R G) (internalSpace Dyn) q8 (instLawElInternalSpaceDyn Time) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => 16 * fee r) q22
      have q24 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Time) Scale.sum (instSummatorRElReval q11) (fun i => 16 * fee r) q23
      have q34 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
      have q42 := fun (q25 : Probe) (q26 : NSA.Obj.El q25.obj → NSA.Obj.El Time) (q27 : Plot q26) => have q30 := (fun (q28 : NSA.Obj.El q25.obj) => @instAddHy._proof_1 ℕ instAddNat (hval (q26 q28)) 1 :); have q31 := (@legal_auto _ _ _
        (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q25 :); have q33 := (fun (q32 : NSA.Obj.El q25.obj) => @hval._proof_1 rounds (q26 q32) :); have q35 := (@legal_auto _ _ _ q34 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
        (fixed ℕ) Transfer.Prog.empty rounds) q25 :); have q36 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) q35 q27 :); have q37 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q26 i)) q31
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q33 q36) :); have q38 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 1 q25 :); have q39 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q30 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q37 q38) :);
        have q40 := (Plot.app (@Scale.legal_sub G q25) (Plot.app (ld q25) q39) :); have q41 := (@Plot.app _ _ _ _ _ _ _ _ (ld q25) (fun i => hval (q26 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q33 q36) :); (Plot.app q40 q41 :)
      have q43 := @legal_fun (NSA.Obj.El Time) (fun x => Scale.R G) (internalSpace Dyn) q8 (instLawElInternalSpaceDyn Time) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => d (hval i + 1) - d (hval i)) q42
      have q44 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Time) Scale.sum (instSummatorRElReval q11) (fun i => d (hval i + 1) - d (hval i)) q43
      have q45 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
      have q46 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q14 q15 _ (@instSupportCount Time (HFinset.univ Time))
      have q47 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ q16 (Sums.sub _ q24 (Sums.mul_left _ 4 q44)) True.intro q0)); intro i
  unfold billAvg d
  linarith only [h.drift i S T]
