-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Drag
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Reset

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

variable {A : NSA.Obj.{0}} [locTier.Small A] {X : Board A V}
variable {f : Menu A} {m : G.R} {T : Scale}

open Grid

theorem Dock.locate {s} (h : Dock f X m s)
    {U K : NSA.Obj.{0}} [locTier.Small U] (w : Grid U K A Reed Reed)
    (l : Menu U) (p : ∀ g, g ∈ l → push w g ∈ f)
    (off : ∀ a, Off s (block w a)) (c : ∀ a, HFinset.card (block w a) = HFinset.card a) :
    Located ledgerD locPrice locTier LocStep V l (drag w (reset X)) := by
  have lx : Legal X := h.surf.legal
  have lr : Legal (reset X) := by exact fun I => Plot.app (Plot.app (Plot.app (legal_reset I) (legal_auto V I)) (legal_auto A I)) (lx I)
  have z : drag w (reset X) ∅ = fun _ => 0 := by funext; simp [drag]
  have rd : Reads (reset X) := by
    intro a x y t; unfold reset; split
    · rfl
    exact h.surf.reads a x y t
  refine ⟨h.surf.mass,h.large,by exact fun I => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_drag I) (legal_auto V I)) (legal_auto U I)) (legal_auto K I)) (legal_auto A I)) (legal_auto Reed I))
                                   (legal_auto Reed I)) (legal_auto w I)) (lr I),drag_reads w rd,by rw [z]; intros; rfl,
    ?_,?_,?_,?_,?_,?_⟩
  · intro a g v ok
    apply gate_of_focus (drag_reads w rd) ok
    intro u
    rw [drag_gate w rd lr]
    obtain ⟨v₁,v₂⟩ := push_focus w u
    exact h.gate _ _ (p g v) ⟨v₁,.inr v₂⟩
  · intro a q
    change Small _ _ (d2 (drag w _ a) _)
    rw [drag_perm w rd lr]
    exact h.perm _ _
  · intro a b v d r
    let y := drag w (reset X)
    rw [show ravg (fun x => (y a x).quadGap (y b x) (y v x) (y d x)) =
      gap (y a) (y b) (y v) (y d) by unfold gap d2; (suffices q0 : ∀ (i : NSA.Obj.El (Tape U Reed)), Flag.quadGap (y a i) (y b i) (y v i) (y d i) = e (y a i) (y b i) + e (y b i) (y v i) + e (y v i) (y d i) + e (y d i) (y a i) - e (y a i)
                                                       (y v i) - e (y b i) (y d i) from (by
                                                        set_option backward.isDefEq.respectTransparency false in
                                                        rename_i qi1
                                                        let q3 := Tape U Reed
                                                        let q5 := internalSpace Dyn
                                                        have q21 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q6 := (Plot.app (@Flag.legal_quadGap G κ C q1) (@legal_auto _ _ _
                                                          (@Obj.instAllLegal G κ C) V q1) :); have q7 := (Plot.app (@legal_drag G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q8 := (@legal_auto _ _ _
                                                          (NSA.instAllLegalEl (GermKit.U.standard Type)) U q1 :); have q9 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) K q1 :); have q10 := (@legal_auto _ _ _
                                                          (NSA.instAllLegalEl (GermKit.U.standard Type)) A q1 :); have q11 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Reed q1 :); have q12 := (Plot.app (Plot.app
                                                          (Plot.app (Plot.app q7 q8) q9) q10) q11 :); have q13 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Grid U K A Reed Reed)) w q1 :); have q14 := (Plot.app (Plot.app
                                                          (Plot.app q12 q11) q13) (lr q1) :); have q15 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset U)) a q1 :); have q16 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset U)) b q1 :);
                                                          have q17 := (Plot.app (Plot.app q6 (Plot.app (Plot.app q14 q15) q4)) (Plot.app (Plot.app q14 q16) q4) :); have q18 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset U)) v q1 :);
                                                          have q19 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset U)) d q1 :); (Plot.app (Plot.app q17 (Plot.app (Plot.app q14 q18) q4)) (Plot.app (Plot.app q14 q19) q4) :)
                                                        let q22 := Space.witness q5
                                                        have q23 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 q22 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.quadGap (y a i)
                                                          (y b i) (y v i) (y d i)) q21
                                                        have q24 := @instHFiniteProdObj _ _ (instHFiniteHFin chunks) (instHFiniteHFin height)
                                                        have q25 := @instHFiniteProdObj _ _ q24 (instHFiniteHFin extent)
                                                        have q26 := @instAirOfSmallRoot _ (@instSmallRootOfLocTier _ qi1)
                                                        have q27 := @instHFiniteOfTestable _ (@instTestableOfAir _ q26)
                                                        have q28 := @instHFiniteArr _ _ q27 (@instHFiniteFixedOfFinite _ Bool.instFinite)
                                                        have q29 := @instHFiniteArr _ _ q25 q28
                                                        have q30 := @tape_nonempty U Reed
                                                        let q31 := HDist.measure (HDist.unif q3)
                                                        have q32 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                                                        have q33 := @Scale.instSmallProdObj _ _ _ q32 instSmallRootSheet
                                                        have q34 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                                                        have q35 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qi1) (@instAirOfSmallRoot _ q34)
                                                        have q36 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q33 q35)
                                                        have q37 := @HMeasure.slim_of_testable _ q31 q36
                                                        have q38 := @instModMassMeasure q3 G (HDist.unif q3)
                                                        have q39 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q31) (fun i => Flag.quadGap (y a i) (y b i) (y v i) (y d i)) q23
                                                        have q56 := fun (q40 : Probe) (q41 : NSA.Obj.El q40.obj → NSA.Obj.El q3) (q42 : Plot q41) => have q43 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q40 :);
                                                          have q44 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) U q40 :); have q45 := (Plot.app (Plot.app (@legal_drag G κ C q40) q43) q44 :);
                                                          have q46 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) K q40 :); have q47 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) A q40 :);
                                                          have q48 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Reed q40 :); have q49 := (Plot.app (Plot.app (Plot.app (Plot.app q45 q46) q47) q48) q48 :);
                                                          have q50 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Grid U K A Reed Reed)) w q40 :); have q51 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset U)) a q40 :); have q52 := (Plot.app
                                                          (Plot.app (Plot.app q49 q50) (lr q40)) q51 :); have q53 := (Plot.app (Plot.app (@legal_e G κ C q40) q43) (Plot.app q52 q42) :); have q54 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                                          (HFinset U)) b q40 :); have q55 := (Plot.app (Plot.app (Plot.app q49 q50) (lr q40)) q54 :); (Plot.app q53 (Plot.app q55 q42) :)
                                                        have q57 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 q22 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (y a i) (y b i)) q56
                                                        have q58 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q31) (fun i => e (y a i) (y b i)) q57
                                                        have q75 := fun (q59 : Probe) (q60 : NSA.Obj.El q59.obj → NSA.Obj.El q3) (q61 : Plot q60) => have q62 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q59 :);
                                                          have q63 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) U q59 :); have q64 := (Plot.app (Plot.app (@legal_drag G κ C q59) q62) q63 :);
                                                          have q65 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) K q59 :); have q66 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) A q59 :);
                                                          have q67 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Reed q59 :); have q68 := (Plot.app (Plot.app (Plot.app (Plot.app q64 q65) q66) q67) q67 :);
                                                          have q69 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Grid U K A Reed Reed)) w q59 :); have q70 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset U)) b q59 :); have q71 := (Plot.app
                                                          (Plot.app (Plot.app q68 q69) (lr q59)) q70 :); have q72 := (Plot.app (Plot.app (@legal_e G κ C q59) q62) (Plot.app q71 q61) :); have q73 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                                          (HFinset U)) v q59 :); have q74 := (Plot.app (Plot.app (Plot.app q68 q69) (lr q59)) q73 :); (Plot.app q72 (Plot.app q74 q61) :)
                                                        have q76 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 q22 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (y b i) (y v i)) q75
                                                        have q77 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q31) (fun i => e (y b i) (y v i)) q76
                                                        have q94 := fun (q78 : Probe) (q79 : NSA.Obj.El q78.obj → NSA.Obj.El q3) (q80 : Plot q79) => have q81 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q78 :);
                                                          have q82 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) U q78 :); have q83 := (Plot.app (Plot.app (@legal_drag G κ C q78) q81) q82 :);
                                                          have q84 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) K q78 :); have q85 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) A q78 :);
                                                          have q86 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Reed q78 :); have q87 := (Plot.app (Plot.app (Plot.app (Plot.app q83 q84) q85) q86) q86 :);
                                                          have q88 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Grid U K A Reed Reed)) w q78 :); have q89 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset U)) v q78 :); have q90 := (Plot.app
                                                          (Plot.app (Plot.app q87 q88) (lr q78)) q89 :); have q91 := (Plot.app (Plot.app (@legal_e G κ C q78) q81) (Plot.app q90 q80) :); have q92 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                                          (HFinset U)) d q78 :); have q93 := (Plot.app (Plot.app (Plot.app q87 q88) (lr q78)) q92 :); (Plot.app q91 (Plot.app q93 q80) :)
                                                        have q95 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 q22 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (y v i) (y d i)) q94
                                                        have q96 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q31) (fun i => e (y v i) (y d i)) q95
                                                        have q113 := fun (q97 : Probe) (q98 : NSA.Obj.El q97.obj → NSA.Obj.El q3) (q99 : Plot q98) => have q100 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q97 :);
                                                          have q101 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) U q97 :); have q102 := (Plot.app (Plot.app (@legal_drag G κ C q97) q100) q101 :);
                                                          have q103 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) K q97 :); have q104 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) A q97 :);
                                                          have q105 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Reed q97 :); have q106 := (Plot.app (Plot.app (Plot.app q102 q103) q104) q105 :);
                                                          have q107 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Grid U K A Reed Reed)) w q97 :); have q108 := (Plot.app (Plot.app (Plot.app q106 q105) q107) (lr q97) :);
                                                          have q109 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset U)) d q97 :); have q110 := (Plot.app (Plot.app (@legal_e G κ C q97) q100) (Plot.app (Plot.app q108 q109) q99) :);
                                                          have q111 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset U)) a q97 :); (Plot.app q110 (Plot.app (Plot.app q108 q111) q99) :)
                                                        have q114 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 q22 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (y d i) (y a i)) q113
                                                        have q115 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q31) (fun i => e (y d i) (y a i)) q114
                                                        have q116 := Sums.add _ (Sums.add _ (Sums.add _ q58 q77) q96) q115
                                                        have q133 := fun (q117 : Probe) (q118 : NSA.Obj.El q117.obj → NSA.Obj.El q3) (q119 : Plot q118) => have q120 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q117 :);
                                                          have q121 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) U q117 :); have q122 := (Plot.app (Plot.app (@legal_drag G κ C q117) q120) q121 :);
                                                          have q123 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) K q117 :); have q124 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) A q117 :);
                                                          have q125 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Reed q117 :); have q126 := (Plot.app (Plot.app (Plot.app q122 q123) q124) q125 :);
                                                          have q127 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Grid U K A Reed Reed)) w q117 :); have q128 := (Plot.app (Plot.app (Plot.app q126 q125) q127) (lr q117) :);
                                                          have q129 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset U)) a q117 :); have q130 := (Plot.app (Plot.app (@legal_e G κ C q117) q120) (Plot.app (Plot.app q128 q129) q119) :);
                                                          have q131 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset U)) v q117 :); (Plot.app q130 (Plot.app (Plot.app q128 q131) q119) :)
                                                        have q134 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 q22 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (y a i) (y v i)) q133
                                                        have q135 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q31) (fun i => e (y a i) (y v i)) q134
                                                        have q152 := fun (q136 : Probe) (q137 : NSA.Obj.El q136.obj → NSA.Obj.El q3) (q138 : Plot q137) => have q139 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q136 :);
                                                          have q140 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) U q136 :); have q141 := (Plot.app (Plot.app (@legal_drag G κ C q136) q139) q140 :);
                                                          have q142 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) K q136 :); have q143 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) A q136 :);
                                                          have q144 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Reed q136 :); have q145 := (Plot.app (Plot.app (Plot.app q141 q142) q143) q144 :);
                                                          have q146 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Grid U K A Reed Reed)) w q136 :); have q147 := (Plot.app (Plot.app (Plot.app q145 q144) q146) (lr q136) :);
                                                          have q148 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset U)) b q136 :); have q149 := (Plot.app (Plot.app (@legal_e G κ C q136) q139) (Plot.app (Plot.app q147 q148) q138) :);
                                                          have q150 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset U)) d q136 :); (Plot.app q149 (Plot.app (Plot.app q147 q150) q138) :)
                                                        have q153 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 q22 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (y b i) (y d i)) q152
                                                        have q154 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q31) (fun i => e (y b i) (y d i)) q153
                                                        have q155 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q37 q38 _ (@instSupportSupp q3 q31)
                                                        have q156 := @Scale.instIsStrictOrderedRingR G
                                                        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ q39 (Sums.sub _ (Sums.sub _ q116 q135) q154) True.intro q0)); intro; rfl,
      drag_gap w rd lr]
    exact h.smooth _ _ _ _ ⟨rect w r,off _,off _,off _,off _⟩
  · intro i
    obtain ⟨j,e⟩ : ∃ j : A, block w {i} = {j} := by
      have u := c {i}
      (suffices q0 : ∀ {A K U : Type} (capture capture_1 capture_2 : ℕ) (w : Geo U K A ((Fin capture × Fin capture_1) × Fin capture_2) ((Fin capture × Fin capture_1) × Fin capture_2)) (i : U), Finset.card (Finset.map w.s
         (w.c ×ˢ {i})) = Finset.card {i} → ∃ j, Finset.map w.s (w.c ×ˢ {i}) = {j} from (by
          set_option backward.isDefEq.respectTransparency false in
          let q4 := GermKit.U.standard Type
          let q36 := Grid U K A Reed Reed
          let q40 : (NSA.Obj.El (HFinset U)) := {i}
          let q41 := block w q40
          have q127 := fun (q1 : ShelfModel.Stage) => have q125 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q123 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 K q5) => have q121 := (fun
            (q7 : ShelfModel.Sample → Type) (q8 : Rep q1 U q7) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q7 (@Transfer.Prog.models_empty q1) q8 :); have q16 := (Transfer.Prog.models_push _ (fun ρ =>
            Type) q4 _ K _ q5 q15 q6 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q2 q16 q3 :); have q119 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q1 chunks q9) => have q18 := (Transfer.Prog.models_push _
            (fun ρ => ℕ) (fixed ℕ) _ chunks _ q9 (@Transfer.Prog.models_empty q1) q10 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Current.Piece _
            (fun i => Fin (q9 i)) (@Transfer.Prog.models_empty q1) q19 :); have q117 := (fun (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q1 height q11) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ q11
            (@Transfer.Prog.models_empty q1) q12 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Depth _ (fun i => Fin (q11 i)) q20 q22 :);
            have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Row _ (fun i => Fin (q9 i) × Fin (q11 i)) (@Transfer.Prog.models_empty q1) q24 :);
            have q115 := (fun (q13 : ShelfModel.Sample → ℕ) (q14 : Rep q1 extent q13) => have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ extent _ q13 (@Transfer.Prog.models_empty q1) q14 :);
            have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Sheet _ (fun i => Fin (q13 i)) q25 q27 :); have q29 := (Transfer.Prog.rep_readType _
            (fun ρ => ρ.1.2 × ρ.2) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Reed _ (fun i => (Fin (q9 i) × Fin (q11 i)) × Fin (q13 i)) q17 q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ =>
            Type) q4 _ Reed _ (fun i => (Fin (q9 i) × Fin (q11 i)) × Fin (q13 i)) q30 q29 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Geo ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ q31 :); have q114 := (fun (q33 : Reidx q1)
            (q34 : (i : ShelfModel.Sample) → Geo (q7 (q33.run i)) (q5 (q33.run i)) (q2 (q33.run i)) ((Fin (q9 (q33.run i)) × Fin (q11 (q33.run i))) × Fin (q13 (q33.run i))) ((Fin (q9 (q33.run i)) × Fin (q11 (q33.run i))) × Fin (q13
            (q33.run i)))) (q35 : Rep q33.stage w q34) => have q112 := (fun (q37 : Reidx q33.stage) (q38 : (i : ShelfModel.Sample) → q7 (q33.run (q37.run i))) (q39 : Rep q37.stage i q38) => have q42 := (Transfer.Prog.models_push _ (fun ρ =>
            Type) q4 _ A _ (fun i => q2 (q33.run (q37.run i))) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx q3 q33) q37) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ K _ (fun i => q5 (q33.run
            (q37.run i))) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx q6 q33) q37) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q7 (q33.run (q37.run i))) q43 (Rep.reidx
            (Rep.reidx q8 q33) q37) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q33.run (q37.run i))) q44 (Rep.reidx (Rep.reidx q3 q33) q37) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
            (fixed ℕ) _ chunks _ (fun i => q9 (q33.run (q37.run i))) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx q10 q33) q37) :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q46 :);
            have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Current.Piece _ (fun i => Fin (q9 (q33.run (q37.run i)))) (@Transfer.Prog.models_empty q37.stage) q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
            (fixed ℕ) _ height _ (fun i => q11 (q33.run (q37.run i))) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx q12 q33) q37) :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q49 :);
            have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Depth _ (fun i => Fin (q11 (q33.run (q37.run i)))) q48 q50 :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q51 :);
            have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Row _ (fun i => Fin (q9 (q33.run (q37.run i))) × Fin (q11 (q33.run (q37.run i)))) (@Transfer.Prog.models_empty q37.stage) q52 :);
            have q54 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ extent _ (fun i => q13 (q33.run (q37.run i))) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx q14 q33) q37) :);
            have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Sheet _ (fun i => Fin (q13 (q33.run (q37.run i)))) q53 q55 :);
            have q57 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Reed _ (fun i => (Fin (q9 (q33.run (q37.run i))) × Fin (q11 (q33.run (q37.run i)))) × Fin
            (q13 (q33.run (q37.run i)))) q45 q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Reed _ (fun i => (Fin (q9 (q33.run (q37.run i))) × Fin (q11 (q33.run (q37.run i)))) × Fin (q13 (q33.run
            (q37.run i)))) q58 q57 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Geo ρ.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) q36 _ w _ (fun i => q34 (q37.run i)) q59 (@Rep.reidx _ q36 _ w q34 q35 q37) :);
            have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q7 (q33.run (q37.run i))) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx q8 q33) q37) :); have q62 := (Transfer.Prog.models_push _
            (fun ρ => ρ.2) U _ i _ q38 q61 q39 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSingletonEl._proof_1 U i) _ q62 :); have q64 := (@Transfer.Prog.models_push q37.stage
            ((ρ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Type) × Type) × Geo ρ.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) (fun ρ => Finset ρ.1.1.1.1.2) (HFinset U) (Transfer.Prog.push
            ((_ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Type) × Type) (fun ρ => Geo ρ.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) q36 (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Type)
            (fun ρ => Type) q4 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push
            ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty K) U) A) Reed) Reed) w) q40 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q5 (q33.run (q37.run i))⟩, q7 (q33.run (q37.run i))⟩, q2
            (q33.run (q37.run i))⟩, (Fin (q9 (q33.run (q37.run i))) × Fin (q11 (q33.run (q37.run i)))) × Fin (q13 (q33.run (q37.run i)))⟩, (Fin (q9 (q33.run (q37.run i))) × Fin (q11 (q33.run (q37.run i)))) × Fin (q13 (q33.run
            (q37.run i)))⟩, q34 (q37.run i)⟩) (fun i => {q38 i}) q60 q63 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@block._proof_1 U K A Reed Reed w q40) _ q64 :); have q66 := (@Transfer.Prog.models_push q37.stage
            ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) q41 (fun i => ⟨PUnit.unit, q2 (q33.run (q37.run i))⟩) (fun i => Finset.map (q34 (q37.run i)).s
            ((q34 (q37.run i)).c ×ˢ {q38 i})) q42 q65 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 A q41) _ q66 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 U q40) _
            (@Transfer.Prog.models_push _ _ _ _ _ q40 _ _ q61 q63) :); have q69 := (Transfer.tr_eq _ _ (HFinset.card q41) (HFinset.card q40) _ _ q67 q68 :); have q111 := (fun (q70 : Reidx q37.stage)
            (q71 : ∀ (i : ShelfModel.Sample), Finset.card (Finset.map (q34 (q37.run (q70.run i))).s ((q34 (q37.run (q70.run i))).c ×ˢ {q38 (q70.run i)})) = Finset.card {q38 (q70.run i)}) => have q82 := (Rep.reidx (Rep.reidx
            (Rep.reidx q10 q33) q37) q70 :); have q86 := (Rep.reidx (Rep.reidx (Rep.reidx q12 q33) q37) q70 :); have q92 := (Rep.reidx (Rep.reidx (Rep.reidx q14 q33) q37) q70 :); have q106 := (fun (q72 : NSA.Obj.El A)
            (q73 : Reidx q70.stage) (q74 : (i : ShelfModel.Sample) → q2 (q33.run (q37.run (q70.run (q73.run i))))) (q75 : Rep q73.stage q72 q74) => have q76 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q8 q33) q37) q70) q73 :);
            have q77 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q33) q37) q70) q73 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ K _ (fun i => q5 (q33.run (q37.run (q70.run (q73.run i)))))
            (@Transfer.Prog.models_empty q73.stage) q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q7 (q33.run (q37.run (q70.run (q73.run i))))) q78 q76 :); have q80 := (Rep.reidx (Rep.reidx (Rep.reidx
            (Rep.reidx q3 q33) q37) q70) q73 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q33.run (q37.run (q70.run (q73.run i))))) q79 q80 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
            (fixed ℕ) _ chunks _ (fun i => q9 (q33.run (q37.run (q70.run (q73.run i))))) (@Transfer.Prog.models_empty q73.stage) (Rep.reidx q82 q73) :); have q84 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q83 :);
            have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Current.Piece _ (fun i => Fin (q9 (q33.run (q37.run (q70.run (q73.run i)))))) (@Transfer.Prog.models_empty q73.stage) q84 :); have q87 := (Transfer.Prog.models_push _
            (fun ρ => ℕ) (fixed ℕ) _ height _ (fun i => q11 (q33.run (q37.run (q70.run (q73.run i))))) (@Transfer.Prog.models_empty q73.stage) (Rep.reidx q86 q73) :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q87 :);
            have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Depth _ (fun i => Fin (q11 (q33.run (q37.run (q70.run (q73.run i)))))) q85 q88 :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q89 :);
            have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Row _ (fun i => Fin (q9 (q33.run (q37.run (q70.run (q73.run i))))) × Fin (q11 (q33.run (q37.run (q70.run (q73.run i))))))
            (@Transfer.Prog.models_empty q73.stage) q90 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ extent _ (fun i => q13 (q33.run (q37.run (q70.run (q73.run i))))) (@Transfer.Prog.models_empty q73.stage)
            (Rep.reidx q92 q73) :); have q94 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Sheet _ (fun i => Fin (q13 (q33.run (q37.run (q70.run
            (q73.run i)))))) q91 q94 :); have q96 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Reed _ (fun i => (Fin (q9 (q33.run (q37.run (q70.run
            (q73.run i))))) × Fin (q11 (q33.run (q37.run (q70.run (q73.run i)))))) × Fin (q13 (q33.run (q37.run (q70.run (q73.run i)))))) q81 q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Reed _ (fun i => (Fin (q9
            (q33.run (q37.run (q70.run (q73.run i))))) × Fin (q11 (q33.run (q37.run (q70.run (q73.run i)))))) × Fin (q13 (q33.run (q37.run (q70.run (q73.run i)))))) q97 q96 :); have q99 := (Transfer.Prog.models_push _ (fun ρ =>
            Geo ρ.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) q36 _ w _ (fun i => q34 (q37.run (q70.run (q73.run i)))) q98 (@Rep.reidx _ q36 _ w _ (@Rep.reidx _ q36 _ w _ (@Rep.reidx _ q36 _ w q34 q35 q37) q70) q73) :);
            have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSingletonEl._proof_1 U i) _ (@Transfer.Prog.models_push _ _ _ U _ i _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ U _ _
            (@Transfer.Prog.models_empty q73.stage) q76) (@Rep.reidx _ U _ i _ (@Rep.reidx _ U _ i q38 q39 q70) q73)) :); have q101 := (@Transfer.Prog.models_push q73.stage
            ((ρ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Type) × Type) × Geo ρ.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) (fun ρ => Finset ρ.1.1.1.1.2) (HFinset U) (Transfer.Prog.push
            ((_ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Type) × Type) (fun ρ => Geo ρ.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) q36 (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Type)
            (fun ρ => Type) q4 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push
            ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty K) U) A) Reed) Reed) w) q40 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q5 (q33.run (q37.run (q70.run (q73.run i))))⟩, q7 (q33.run
            (q37.run (q70.run (q73.run i))))⟩, q2 (q33.run (q37.run (q70.run (q73.run i))))⟩, (Fin (q9 (q33.run (q37.run (q70.run (q73.run i))))) × Fin (q11 (q33.run (q37.run (q70.run (q73.run i)))))) × Fin (q13 (q33.run (q37.run (q70.run
            (q73.run i)))))⟩, (Fin (q9 (q33.run (q37.run (q70.run (q73.run i))))) × Fin (q11 (q33.run (q37.run (q70.run (q73.run i)))))) × Fin (q13 (q33.run (q37.run (q70.run (q73.run i)))))⟩, q34 (q37.run (q70.run (q73.run i)))⟩) (fun i =>
            {q38 (q70.run (q73.run i))}) q99 q100 :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (@block._proof_1 U K A Reed Reed w q40) _ q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q33.run
            (q37.run (q70.run (q73.run i))))) (@Transfer.Prog.models_empty q73.stage) q80 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) A _ q72 _ q74 q103 q75 :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _
            (@HFinset.instSingletonEl._proof_1 A q72) _ q104 :); (Transfer.tr_eq _ _ q41 _ _ _ q102 q105 :) :); have q107 := (@Transfer.tr_ex q70.stage A (fun i => q2 (q33.run (q37.run (q70.run i)))) (fun j => q41 = {j}) (fun i j =>
            Finset.map (q34 (q37.run (q70.run i))).s ((q34 (q37.run (q70.run i))).c ×ˢ {q38 (q70.run i)}) = {j}) (Rep.reidx (Rep.reidx (Rep.reidx q3 q33) q37) q70) q106 :); have q109 := (fun (q108 : ShelfModel.Sample) => q0 _ _ _ _ _
            (q71 q108) :); (Transfer.doneBase q70.stage _ (Transfer.finish _ _ q107 q109) :) :); (Transfer.dischargeProof _ _ _ u _ q69 q111 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q8 q33) q112 :) :);
            (Transfer.discharge _ _ q36 _ _ q32 q114 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q115 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q117 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q119 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q121 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
            (Type 1) Type) q123 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q125 :)
          exact Transfer.doneClose _ _ q127); rename_i qc1 qc0; clear A qc1 X f locate s h U K qc0 w l p off c lx lr z rd i u; intro A K U capture capture capture w i u)
      exact Finset.card_eq_one.mp (u.trans (by simp))
    change ¬ Small _ _ (d2 (drag w (reset X) {i}) (fun _ => 0))
    rw [← z,drag_d w rd lr,e,empty]
    exact h.active _
  · intro a
    change (d2 (drag w (reset X) a) (fun _ => 0) / V.dim).val ^ 2 ≼ₐ[locPrice.v] _
    rw [← z,drag_d w rd lr,empty,← c a]
    exact h.growth _
  · intro a _ _ u v
    change Small _ _ (ex (drag w (reset X) a) (fun _ => 0) _)
    rw [← z,drag_ex w rd lr]
    exact h.tail _ u (by rw [c]; exact v)
