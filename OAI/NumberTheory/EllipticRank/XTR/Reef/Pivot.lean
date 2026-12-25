-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Roll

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

/-- Observe the sector from random shift and tape. -/
def rotor (X : Board A V) (s) (g : Bins G) (j : g.Row) (z : g.Shift ×ᵢ Sea A) :=
  g.part (ifst z) (X s (isnd z)) j

omit [locTier.Small A] in
theorem legal_rotor {s} {g : Bins G} {j : g.Row} (l : Legal X) :
    Legal (rotor X s g j) := by unfold rotor; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Bins.legal_part g J) (legal_auto V J)) (Transfer.Prog.plot_read
                                  ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto
                                  (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Bins.Shift g))
                                  (Sea A)) J) ‹Plot x›))) (Plot.app (Plot.app (l J) (legal_auto s J)) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2)
                                  (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                  (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Bins.Shift g)) (Sea A)) J) ‹Plot x›)))) (legal_auto j J)

variable (h : Surf wave f X m) {g : Bins G} {j : g.Row} {σ : Side} {s : HFinset A}
omit [locTier.Small A] in
theorem rotor_pair (q y) : rotor X s g j (ipair q y) = g.part q (X s y) j := by simp [rotor]
include h

theorem rotor_bound (a b c d) (away : Away s a b c d) :
    ravg (fun z => rock X a b c d (rotor X s g j z)) ≤
      gap (X a) (X b) (X c) (X d) + bill g X s a c + bill g X s b d := by
  obtain ⟨_,oa,ob,oc,od⟩ := away
  have l : Legal X := h.legal
  rw [ravg_pair (hf := by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_rock J) (l J)) (legal_auto a J)) (legal_auto b J)) (legal_auto c J)) (legal_auto d J)) (Plot.app
    (legal_rotor (fun I => l I) J) ‹Plot x›)) _]
  simp only [rotor_pair]
  unfold rock
  conv_lhs =>
    arg 1; ext q
    rw [diagonal (l := by exact fun I => plot_fun fun J r x a_1 => plot_fun fun J_1 r x_1 a_2 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_quadGap J_1) (Plot.app (Plot.app (Sector.legal_obj J_1) (legal_auto V J_1))
                            (Plot.app (Plot.app (Plot.app (Plot.app (Bins.legal_part g J_1) (legal_auto V J_1)) (legal_auto q J_1)) (Plot.app (Plot.app (l J_1) (legal_auto s J_1)) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
                            (legal_ieval_const r J_1) (plot_id J_1))))) (legal_auto j J_1)))) (Plot.app (Plot.app (Plot.app (Sector.legal_see J_1) (legal_auto V J_1)) (Plot.app (Plot.app (Plot.app (Plot.app (Bins.legal_part g J_1)
                            (legal_auto V J_1)) (legal_auto q J_1)) (Plot.app (Plot.app (l J_1) (legal_auto s J_1)) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (legal_auto j J_1))) (Plot.app
                            (Plot.app (l J_1) (legal_auto a J_1)) ‹Plot x_1›))) (Plot.app (Plot.app (Plot.app (Sector.legal_see J_1) (legal_auto V J_1)) (Plot.app (Plot.app (Plot.app (Plot.app (Bins.legal_part g J_1) (legal_auto V J_1))
                            (legal_auto q J_1)) (Plot.app (Plot.app (l J_1) (legal_auto s J_1)) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (legal_auto j J_1))) (Plot.app (Plot.app (l J_1)
                            (legal_auto b J_1)) ‹Plot x_1›))) (Plot.app (Plot.app (Plot.app (Sector.legal_see J_1) (legal_auto V J_1)) (Plot.app (Plot.app (Plot.app (Plot.app (Bins.legal_part g J_1) (legal_auto V J_1)) (legal_auto q J_1))
                            (Plot.app (Plot.app (l J_1) (legal_auto s J_1)) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (legal_auto j J_1))) (Plot.app (Plot.app (l J_1)
                            (legal_auto c J_1)) ‹Plot x_1›))) (Plot.app (Plot.app (Plot.app (Sector.legal_see J_1) (legal_auto V J_1)) (Plot.app (Plot.app (Plot.app (Plot.app (Bins.legal_part g J_1) (legal_auto V J_1)) (legal_auto q J_1))
      (Plot.app (Plot.app (l J_1) (legal_auto s J_1)) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (legal_auto j J_1))) (Plot.app (Plot.app (l J_1) (legal_auto d J_1)) ‹Plot x_1›))) s _
      (by intros; rw [h.splice_on,h.splice_off oa,h.splice_off ob,
      h.splice_off oc,h.splice_off od])]
  rw [ravg_swap (hf := by exact fun I => plot_fun fun J r x a_1 => plot_fun fun J_1 r x_1 a_2 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_quadGap J_1) (Plot.app (Plot.app (Sector.legal_obj J_1) (legal_auto V J_1))
                            (Plot.app (Plot.app (Plot.app (Plot.app (Bins.legal_part g J_1) (legal_auto V J_1)) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.app (l J_1)
                            (legal_auto s J_1)) ‹Plot x_1›)) (legal_auto j J_1)))) (Plot.app (Plot.app (Plot.app (Sector.legal_see J_1) (legal_auto V J_1)) (Plot.app (Plot.app (Plot.app (Plot.app (Bins.legal_part g J_1) (legal_auto V J_1))
                            (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.app (l J_1) (legal_auto s J_1)) ‹Plot x_1›)) (legal_auto j J_1))) (Plot.app (Plot.app (l J_1)
                            (legal_auto a J_1)) ‹Plot x_1›))) (Plot.app (Plot.app (Plot.app (Sector.legal_see J_1) (legal_auto V J_1)) (Plot.app (Plot.app (Plot.app (Plot.app (Bins.legal_part g J_1) (legal_auto V J_1)) (Plot.app
                            (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.app (l J_1) (legal_auto s J_1)) ‹Plot x_1›)) (legal_auto j J_1))) (Plot.app (Plot.app (l J_1)
                            (legal_auto b J_1)) ‹Plot x_1›))) (Plot.app (Plot.app (Plot.app (Sector.legal_see J_1) (legal_auto V J_1)) (Plot.app (Plot.app (Plot.app (Plot.app (Bins.legal_part g J_1) (legal_auto V J_1)) (Plot.app
                            (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.app (l J_1) (legal_auto s J_1)) ‹Plot x_1›)) (legal_auto j J_1))) (Plot.app (Plot.app (l J_1)
                            (legal_auto c J_1)) ‹Plot x_1›))) (Plot.app (Plot.app (Plot.app (Sector.legal_see J_1) (legal_auto V J_1)) (Plot.app (Plot.app (Plot.app (Plot.app (Bins.legal_part g J_1) (legal_auto V J_1)) (Plot.app
    (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.app (l J_1) (legal_auto s J_1)) ‹Plot x_1›)) (legal_auto j J_1))) (Plot.app (Plot.app (l J_1) (legal_auto d J_1)) ‹Plot x_1›))) _]
  unfold gap d2 bill; (suffices q0 : ∀ (i : NSA.Obj.El (Sea A)), @LE.le (Scale.R G) _ (@ravg G (Bins.Shift g) instHFiniteOfTestable _ (fun i_1 => Flag.quadGap (Sector.see (Bins.part g i_1 (X s i) j) (X a i)) (Sector.see (Bins.part g i_1
                         (X s i) j) (X b i)) (Sector.see (Bins.part g i_1 (X s i) j) (X c i)) (Sector.see (Bins.part g i_1 (X s i) j) (X d i)))) (e (X a i) (X b i) + e (X b i) (X c i) + e (X c i) (X d i) + e (X d i) (X a i) - e (X a i)
                         (X c i) - e (X b i) (X d i) + Bins.loss g (X a i) (X c i) (X s i) + Bins.loss g (X b i) (X d i) (X s i)) from (by
                          set_option backward.isDefEq.respectTransparency false in
                          rename_i qi1 _
                          let q4 : (Space.{1}) := internalSpace Dyn
                          have q7 := @Scale.Small.testable _ _ (@Bins.instSmallShift G g)
                          let q38 := Space.witness q4
                          have q40 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (Sea A)) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Bins.Shift g) q1 :);
                            have q8 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q1) q5) (fun (q6 : NSA.Obj.El q1.obj) => q7) (plot_proof (fun (q6 : NSA.Obj.El q1.obj) => q7)) :); have q10 := (fun (q9 : NSA.Obj.El q1.obj) =>
                            @instHFiniteOfTestable _ q7 :); have q11 := (@Plot.app _ _ _ _ _ _ _ _ q8 q10 (plot_proof q10) :); have q13 := (fun (q12 : NSA.Obj.El q1.obj) => @Bins.instNonemptyElShift G g :);
                            have q14 := (@Plot.app _ _ _ _ _ _ _ _ q11 q13 (plot_proof q13) :); have q37 := (fun (q15 : Probe) (q16 : NSA.Obj.El (Arr q15.obj q1.obj)) (q17 : NSA.Obj.El q15.obj → NSA.Obj.El (Bins.Shift g))
                            (q18 : Plot q17) => have q19 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q15 :); have q20 := (Plot.app (Plot.app (@Bins.legal_part G κ C g q15) q19) q18 :); have q21 := (@legal_auto _ _ _
                            (NSA.instAllLegalEl (HFinset A)) s q15 :); have q22 := (Plot.app (@legal_ieval_const q15.obj q1.obj q16 q15) (plot_id q15) :); have q23 := (Plot.app (Plot.app (l q15) q21) (Plot.app (Plot.asLegal q3 q15) q22) :);
                            have q24 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Bins.Row g)) j q15 :); have q25 := (Plot.app (Plot.app (@Sector.legal_obj G κ C q15) q19) (Plot.app (Plot.app q20 q23) q24) :); have q26 := (Plot.app (Plot.app
                            (@Sector.legal_see G κ C q15) q19) (Plot.app (Plot.app q20 q23) q24) :); have q27 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) a q15 :); have q28 := (Plot.app (Plot.app (l q15) q27) (Plot.app
                            (Plot.asLegal q3 q15) q22) :); have q29 := (Plot.app (Plot.app (@Flag.legal_quadGap G κ C q15) q25) (Plot.app q26 q28) :); have q30 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) b q15 :);
                            have q31 := (Plot.app (Plot.app (l q15) q30) (Plot.app (Plot.asLegal q3 q15) q22) :); have q32 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) c q15 :); have q33 := (Plot.app (Plot.app (l q15) q32)
                            (Plot.app (Plot.asLegal q3 q15) q22) :); have q34 := (Plot.app (Plot.app q29 (Plot.app q26 q31)) (Plot.app q26 q33) :); have q35 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) d q15 :);
                            have q36 := (Plot.app (Plot.app (l q15) q35) (Plot.app (Plot.asLegal q3 q15) q22) :); (Plot.app q34 (Plot.app q26 q36) :) :); have q39 := (@plot_fun q1 (fun i => NSA.Obj.El (Bins.Shift g)) (fun i x =>
                            Scale.R G) q4 q38 (fun i => instLawElInternalSpaceDyn (Bins.Shift g)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Flag.quadGap (Sector.see (Bins.part g i_1 (X s (q2 i)) j) (X a (q2 i)))
                            (Sector.see (Bins.part g i_1 (X s (q2 i)) j) (X b (q2 i))) (Sector.see (Bins.part g i_1 (X s (q2 i)) j) (X c (q2 i))) (Sector.see (Bins.part g i_1 (X s (q2 i)) j) (X d (q2 i)))) q37 :); (Plot.app q14 q39 :)
                          have q41 := @instHFiniteOfTestable _ q7
                          have q42 := @Bins.instNonemptyElShift G g
                          have q43 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q38 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => Flag.quadGap (Sector.see
                            (Bins.part g i_1 (X s i) j) (X a i)) (Sector.see (Bins.part g i_1 (X s i) j) (X b i)) (Sector.see (Bins.part g i_1 (X s i) j) (X c i)) (Sector.see (Bins.part g i_1 (X s i) j) (X d i))) q40
                          have q44 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                          have q45 := @Scale.instSmallProdObj _ _ _ q44 instSmallRootSheet
                          have q46 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                          have q47 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qi1) (@instAirOfSmallRoot _ q46)
                          have q48 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q45 q47)
                          have q49 := @instHFiniteOfTestable _ q48
                          have q50 := @tape_nonempty A Reed
                          let q51 := HDist.measure (HDist.unif (Sea A))
                          have q52 := @HMeasure.slim_of_testable _ q51 q48
                          have q53 := @instModMassMeasure (Sea A) G (HDist.unif (Sea A))
                          have q54 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q51) (fun i => ravg fun i_1 => Flag.quadGap (Sector.see (Bins.part g i_1 (X s i) j) (X a i)) (Sector.see
                            (Bins.part g i_1 (X s i) j) (X b i)) (Sector.see (Bins.part g i_1 (X s i) j) (X c i)) (Sector.see (Bins.part g i_1 (X s i) j) (X d i))) q43
                          have q63 := fun (q55 : Probe) (q56 : NSA.Obj.El q55.obj → NSA.Obj.El (Sea A)) (q57 : Plot q56) => have q58 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q55 :); have q59 := (@legal_auto _ _ _
                            (NSA.instAllLegalEl (HFinset A)) a q55 :); have q60 := (Plot.app (Plot.app (@legal_e G κ C q55) q58) (Plot.app (Plot.app (l q55) q59) q57) :); have q61 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                            (HFinset A)) b q55 :); (Plot.app q60 (Plot.app (Plot.app (l q55) q61) q57) :)
                          have q64 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q38 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X a i) (X b i)) q63
                          have q65 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q51) (fun i => e (X a i) (X b i)) q64
                          have q74 := fun (q66 : Probe) (q67 : NSA.Obj.El q66.obj → NSA.Obj.El (Sea A)) (q68 : Plot q67) => have q69 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q66 :); have q70 := (@legal_auto _ _ _
                            (NSA.instAllLegalEl (HFinset A)) b q66 :); have q71 := (Plot.app (Plot.app (@legal_e G κ C q66) q69) (Plot.app (Plot.app (l q66) q70) q68) :); have q72 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                            (HFinset A)) c q66 :); (Plot.app q71 (Plot.app (Plot.app (l q66) q72) q68) :)
                          have q75 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q38 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X b i) (X c i)) q74
                          have q76 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q51) (fun i => e (X b i) (X c i)) q75
                          have q85 := fun (q77 : Probe) (q78 : NSA.Obj.El q77.obj → NSA.Obj.El (Sea A)) (q79 : Plot q78) => have q80 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q77 :); have q81 := (@legal_auto _ _ _
                            (NSA.instAllLegalEl (HFinset A)) c q77 :); have q82 := (Plot.app (Plot.app (@legal_e G κ C q77) q80) (Plot.app (Plot.app (l q77) q81) q79) :); have q83 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                            (HFinset A)) d q77 :); (Plot.app q82 (Plot.app (Plot.app (l q77) q83) q79) :)
                          have q86 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q38 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X c i) (X d i)) q85
                          have q87 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q51) (fun i => e (X c i) (X d i)) q86
                          have q96 := fun (q88 : Probe) (q89 : NSA.Obj.El q88.obj → NSA.Obj.El (Sea A)) (q90 : Plot q89) => have q91 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q88 :); have q92 := (@legal_auto _ _ _
                            (NSA.instAllLegalEl (HFinset A)) d q88 :); have q93 := (Plot.app (Plot.app (@legal_e G κ C q88) q91) (Plot.app (Plot.app (l q88) q92) q90) :); have q94 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                            (HFinset A)) a q88 :); (Plot.app q93 (Plot.app (Plot.app (l q88) q94) q90) :)
                          have q97 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q38 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X d i) (X a i)) q96
                          have q98 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q51) (fun i => e (X d i) (X a i)) q97
                          have q99 := Sums.add _ (Sums.add _ (Sums.add _ q65 q76) q87) q98
                          have q108 := fun (q100 : Probe) (q101 : NSA.Obj.El q100.obj → NSA.Obj.El (Sea A)) (q102 : Plot q101) => have q103 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q100 :); have q104 := (@legal_auto _ _ _
                            (NSA.instAllLegalEl (HFinset A)) a q100 :); have q105 := (Plot.app (Plot.app (@legal_e G κ C q100) q103) (Plot.app (Plot.app (l q100) q104) q102) :); have q106 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                            (HFinset A)) c q100 :); (Plot.app q105 (Plot.app (Plot.app (l q100) q106) q102) :)
                          have q109 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q38 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X a i) (X c i)) q108
                          have q110 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q51) (fun i => e (X a i) (X c i)) q109
                          have q119 := fun (q111 : Probe) (q112 : NSA.Obj.El q111.obj → NSA.Obj.El (Sea A)) (q113 : Plot q112) => have q114 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q111 :); have q115 := (@legal_auto _ _ _
                            (NSA.instAllLegalEl (HFinset A)) b q111 :); have q116 := (Plot.app (Plot.app (@legal_e G κ C q111) q114) (Plot.app (Plot.app (l q111) q115) q113) :); have q117 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                            (HFinset A)) d q111 :); (Plot.app q116 (Plot.app (Plot.app (l q111) q117) q113) :)
                          have q120 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q38 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X b i) (X d i)) q119
                          have q121 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q51) (fun i => e (X b i) (X d i)) q120
                          have q132 := fun (q122 : Probe) (q123 : NSA.Obj.El q122.obj → NSA.Obj.El (Sea A)) (q124 : Plot q123) => have q125 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q122 :); have q126 := (@legal_auto _ _ _
                            (NSA.instAllLegalEl (HFinset A)) a q122 :); have q127 := (Plot.app (Plot.app (@Bins.legal_loss G κ C g q122) q125) (Plot.app (Plot.app (l q122) q126) q124) :); have q128 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                            (HFinset A)) c q122 :); have q129 := (Plot.app q127 (Plot.app (Plot.app (l q122) q128) q124) :); have q130 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) s q122 :); (Plot.app q129 (Plot.app (Plot.app
                            (l q122) q130) q124) :)
                          have q133 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q38 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Bins.loss g (X a i) (X c i) (X s i)) q132
                          have q134 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q51) (fun i => Bins.loss g (X a i) (X c i) (X s i)) q133
                          have q135 := Sums.add _ (Sums.sub _ (Sums.sub _ q99 q110) q121) q134
                          have q146 := fun (q136 : Probe) (q137 : NSA.Obj.El q136.obj → NSA.Obj.El (Sea A)) (q138 : Plot q137) => have q139 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q136 :); have q140 := (@legal_auto _ _ _
                            (NSA.instAllLegalEl (HFinset A)) b q136 :); have q141 := (Plot.app (Plot.app (@Bins.legal_loss G κ C g q136) q139) (Plot.app (Plot.app (l q136) q140) q138) :); have q142 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                            (HFinset A)) d q136 :); have q143 := (Plot.app q141 (Plot.app (Plot.app (l q136) q142) q138) :); have q144 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) s q136 :); (Plot.app q143 (Plot.app (Plot.app
                            (l q136) q144) q138) :)
                          have q147 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q38 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Bins.loss g (X b i) (X d i) (X s i)) q146
                          have q148 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q51) (fun i => Bins.loss g (X b i) (X d i) (X s i)) q147
                          have q149 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q52 q53 _ (@instSupportSupp (Sea A) q51)
                          have q150 := @Scale.instIsStrictOrderedRingR G
                          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q54 (Sums.add _ q135 q148) True.intro q0)); intro; exact row_bill ..

set_option maxHeartbeats 4000000 in
theorem rotor_tick (k : Pick σ g j) (b : Ground X) {i} (off : i ∉ s) :
    ravg (fun x => σ.hit (X {i} x) (X s x)) ≤
    10^8 * ravg (fun z => tick X i (rotor X s g j z)) := by
  have l : Legal X := h.legal
  conv_rhs => rw [ravg_pair (hf := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_tick J) (l J)) (legal_auto i J)) (Plot.app (legal_rotor (fun I => l I) J) ‹Plot x›)) _]
  have oi : Off s {i} := by unfold Off; (suffices q0 : ∀ {A : Type} {s : Finset A} {i : A}, i ∉ s → ∀ (i_1 : A), Membership.mem (γ := Finset A) {i} i_1 → i_1 ∉ s from (by
                                            set_option backward.isDefEq.respectTransparency false in
                                            have q42 := fun (q1 : ShelfModel.Stage) => have q40 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q38 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2
                                              (q4.run i))) (q6 : Rep q4.stage s q5) => have q36 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run i))) (q9 : Rep q7.stage i q8) =>
                                              have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx
                                              (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset A) _ s _ (fun i => q5 (q7.run i)) q10 (Rep.reidx q6 q7) :);
                                              have q12 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) A _ i _ q8 q11 q9 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q12 :); have q34 := (fun
                                              (q14 : Reidx q7.stage) (q15 : ∀ (i : ShelfModel.Sample), q8 (q14.run i) ∉ q5 (q7.run (q14.run i))) => have q30 := (fun (q16 : NSA.Obj.El A) (q17 : Reidx q14.stage)
                                              (q18 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run (q14.run (q17.run i))))) (q19 : Rep q17.stage q16 q18) => have q20 := (Transfer.Prog.rep_read _ _ _ _ _
                                              (@HFinset.instSingletonEl._proof_1 A i) _ (@Transfer.Prog.models_push _ _ _ A _ i _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ A _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ A _
                                              (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q14) q17)) (@Rep.reidx _ A _ i _ (@Rep.reidx _ A _ i q8 q9 q14) q17)) :); have q21 := (Rep.reidx (Rep.reidx (Rep.reidx
                                              (Rep.reidx q3 q4) q7) q14) q17 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run (q7.run (q14.run (q17.run i)))))
                                              (@Transfer.Prog.models_empty q17.stage) q21 :); have q23 := (@Transfer.Prog.models_push q17.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset A)
                                              (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) ({i}) (fun i => ⟨PUnit.unit, q2 (q4.run (q7.run (q14.run (q17.run i))))⟩) (fun i => {q8 (q14.run
                                              (q17.run i))}) q22 q20 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) A _ q16 _ q18 q23 q19 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q24 :);
                                              have q26 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset A) _ s _ (fun i => q5 (q7.run (q14.run (q17.run i)))) q22 (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s _
                                              (Rep.reidx q6 q7) q14) q17) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) A _ q16 _ q18 q26 q19 :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q27 :);
                                              (Transfer.tr_arrow _ _ _ _ q25 (Transfer.tr_not _ _ q28) :) :); have q31 := (Transfer.tr_all _ _ (fun (i_1 : NSA.Obj.El A) => Membership.mem (γ := NSA.Obj.El (HFinset A)) {i} i_1 → i_1 ∉ s) (fun
                                              (i : ShelfModel.Sample) (i_1 : q2 (q4.run (q7.run (q14.run i)))) => Membership.mem (γ := Finset (q2 (q4.run (q7.run (q14.run i))))) {q8 (q14.run i)} i_1 → i_1 ∉ q5 (q7.run (q14.run i)))
                                              (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q14) q30 :); have q33 := (Transfer.finish _ _ q31 (fun (q32 : ShelfModel.Sample) => q0 (q15 q32)) :); (Transfer.doneBase q14.stage _ q33 :) :);
                                              (Transfer.dischargeProof _ _ _ off _ (Transfer.tr_not _ _ q13) q34 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q4) q36 :) :); (Transfer.discharge _ _ (HFinset A) _ _
                                              (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ A _ q2 (@Transfer.Prog.models_empty q1) q3)) q38 :) :);
                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q40 :)
                                            exact Transfer.doneClose _ _ q42); rename_i qc0; clear A qc0 X f h s rotor_tick b i off l; intro A s i off); simp [off]
  have oe : Off s ∅ := by unfold Off; (suffices q0 : ∀ {A : Type} {s : Finset A} (i : A), Membership.mem (γ := Finset A) ∅ i → i ∉ s from (by
                                          set_option backward.isDefEq.respectTransparency false in
                                          have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q25 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2
                                            (q4.run i))) (q6 : Rep q4.stage s q5) => have q20 := (fun (q7 : NSA.Obj.El A) (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → q2 (q4.run (q8.run i))) (q10 : Rep q8.stage q7 q9) =>
                                            have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx
                                            (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instEmptyCollectionEl._proof_1 A) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2)
                                            (HFinset A) _ ∅ _ (fun i => ∅) q11 q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) A _ q7 _ q9 q13 q10 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                            ρ.2 ∈ ρ.1.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset A) _ s _ (fun i => q5 (q8.run i)) q11 (Rep.reidx q6 q8) :);
                                            have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) A _ q7 _ q9 q16 q10 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q17 :); (Transfer.tr_arrow _ _ _ _ q15
                                            (Transfer.tr_not _ _ q18) :) :); have q21 := (Transfer.tr_all _ _ (fun (i : NSA.Obj.El A) => Membership.mem (γ := NSA.Obj.El (HFinset A)) ∅ i → i ∉ s) (fun (i : ShelfModel.Sample) (i_1 : q2
                                            (q4.run i)) => Membership.mem (γ := Finset (q2 (q4.run i))) ∅ i_1 → i_1 ∉ q5 i) (Rep.reidx q3 q4) q20 :); have q23 := (fun (q22 : ShelfModel.Sample) => @q0 (q2 (q4.run q22)) (q5 q22) :);
                                            (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q21 q23) :) :); (Transfer.discharge _ _ (HFinset A) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                            (PUnit.{1}) _ _ _ A _ q2 (@Transfer.Prog.models_empty q1) q3)) q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q27 :)
                                          exact Transfer.doneClose _ _ q29); rename_i qc0; clear A qc0 X f h s rotor_tick b i off l oi; intro A s); simp
  apply le_trans (le_of_eq (show _ = ravg (fun _ : g.Shift =>
    ravg (fun x => σ.hit (X {i} x) (X s x))) by simp))
  (suffices q0 : ∀ (x22 : NSA.Obj.El (Bins.Shift g)), @LE.le (Scale.R G) _ (ravg fun x => Side.hit σ (X {i} x) (X s x)) (@HMul.hMul (Scale.R G) (Scale.R G) (Scale.R G) _ (10 ^ 8) (@ravg G (Sea A) instHFiniteOfTestable _ (fun j_1 => tick X i
     (rotor X s g j (ipair x22 j_1))))) from (by
      rename_i qi1
      set_option backward.isDefEq.respectTransparency false in
      let q3 := Bins.Shift g
      have q5 := @instHFiniteProdObj _ _ (instHFiniteHFin chunks) (instHFiniteHFin height)
      have q6 := @instHFiniteProdObj _ _ q5 (instHFiniteHFin extent)
      have q7 := @instAirOfSmallRoot _ (@instSmallRootOfLocTier _ qi1)
      have q8 := @instHFiniteOfTestable _ (@instTestableOfAir _ q7)
      have q9 := @instHFiniteArr _ _ q8 (@instHFiniteFixedOfFinite _ Bool.instFinite)
      have q10 := @instHFiniteArr _ _ q6 q9
      have q11 := @tape_nonempty A Reed
      have q13 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => @legal_auto _ _ _ (Scale.instAllLegalR G) (ravg fun x => Side.hit σ (X {i} x) (X s x)) q1
      let q14 : (Space.{1}) := Space.witness (internalSpace Dyn)
      have q15 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q14 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => ravg fun x => Side.hit σ (X {i} x) (X s x)) q13
      have q16 := instHFiniteHFin g.k
      have q17 := @Bins.instNonemptyElShift G g
      let q18 := HDist.measure (HDist.unif q3)
      have q19 := @Scale.Small.testable _ _ (@Bins.instSmallShift G g)
      have q20 := @HMeasure.slim_of_testable _ q18 q19
      have q21 := @instModMassMeasure q3 G (HDist.unif q3)
      have q22 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q18) (fun i_1 => ravg fun x => Side.hit σ (X {i} x) (X s x)) q15
      have q28 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
      have q29 := @Scale.instSmallProdObj _ _ _ q28 instSmallRootSheet
      have q30 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
      have q31 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qi1) (@instAirOfSmallRoot _ q30)
      have q32 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q29 q31)
      have q51 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
      have q59 := fun (q23 : Probe) (q24 : NSA.Obj.El q23.obj → NSA.Obj.El q3) (q25 : Plot q24) => have q26 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Sea A) q23 :); have q33 := (plot_proof (fun
        (q27 : NSA.Obj.El q23.obj) => q32) :); have q34 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q23) q26) (fun (q27 : NSA.Obj.El q23.obj) => q32) q33 :); have q36 := (fun (q35 : NSA.Obj.El q23.obj) =>
        @instHFiniteOfTestable _ q32 :); have q37 := (@Plot.app _ _ _ _ _ _ _ _ q34 q36 (plot_proof q36) :); have q39 := (plot_proof (fun (q38 : NSA.Obj.El q23.obj) => q11) :); have q40 := (@Plot.app _ _ _ _ _ _ _ _ q37 (fun
        (q38 : NSA.Obj.El q23.obj) => q11) q39 :); have q57 := (fun (q41 : Probe) (q42 : NSA.Obj.El (Arr q41.obj q23.obj)) (q43 : NSA.Obj.El q41.obj → NSA.Obj.El (Sea A)) (q44 : Plot q43) => have q45 := (Plot.app (Plot.app
        (@legal_tick G κ C V _ qi1 q41) (l q41)) (@legal_auto _ _ _ (NSA.instAllLegalEl A) i q41) :); have q47 := (@legal_rotor _ _ _ _ _ _ s g j (fun (q46 : Probe) => l q46) q41 :); have q50 := (fun (q48 : NSA.Obj.El q41.obj) =>
        @ipair._proof_1 q3 (Sea A) (q24 (ieval q42 q48)) (q43 q48) :); have q52 := (@legal_auto _ _ _ q51 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty q3) (Sea A)) q41 :); have q53 := (Plot.app (@legal_ieval_const q41.obj q23.obj q42 q41) (plot_id q41) :); have q54 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q52 (Plot.app
        (Plot.asLegal q25 q41) q53) :); have q55 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q54 q44 :); have q56 := (@Plot.app _ _ _ _ _ _ _ _ q47 (fun i => ipair (q24 (ieval q42 i)) (q43 i))
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q50 q55) :); (Plot.app q45 q56 :) :); have q58 := (@plot_fun q23 (fun i => NSA.Obj.El (Sea A)) (fun i x => Scale.R G) (internalSpace Dyn) q14 (fun i => instLawElInternalSpaceDyn (Sea A))
        (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 j_1 => tick X i (rotor X s g j (ipair (q24 i_1) j_1))) q57 :); (Plot.app q40 q58 :)
      have q60 := @instHFiniteOfTestable _ q32
      have q61 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q14 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => ravg fun j_1 => tick X i (rotor X s g j
        (ipair i_1 j_1))) q59
      have q62 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q18) (fun i_1 => ravg fun j_1 => tick X i (rotor X s g j (ipair i_1 j_1))) q61
      have q63 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
      have q64 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q20 q21 _ (@instSupportSupp q3 q18)
      have q65 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q22 (Sums.mul_left _ ((10 ^ 8 : (Scale.R G)) :) q62) True.intro q0)); intro q
  simp only [rotor_pair]
  unfold tick
  rw [diagonal (l := by exact fun I => plot_fun (α := fun i => NSA.Obj.El (Sea A)) (β := fun i x => NSA.Obj.El (Sea A) → Scale.R G) fun J r x a => plot_fun (α := fun i => NSA.Obj.El (Sea A)) (β := fun i x => Scale.R G) fun J_1 r x_1 a =>
                          Plot.app (α := fun i => Obj.Flag (Sector.obj (Bins.part g q (X s (x (ieval r i))) j))) (β := fun i x => Scale.R G) (f := fun i_1 => e (Sector.see (Bins.part g q (X s (x (ieval r i_1))) j) (X {i} (x_1 i_1))))
                          (Plot.app (α := fun i => Obj.Flag (Sector.obj (Bins.part g q (X s (x (ieval r i))) j))) (β := fun i x_2 => Obj.Flag (Sector.obj (Bins.part g q (X s (x (ieval r i))) j)) → Scale.R G) (Plot.app (α := fun i =>
    HX.Obj C) (β := fun i x => Obj.Flag x → Obj.Flag x → Scale.R G) (legal_e J_1) (x := fun i => Sector.obj (Bins.part g q (X s (x (ieval r i))) j)) (Plot.app (α := fun i => Sector V) (β := fun i x => HX.Obj C) (Plot.app (α := fun i =>
    HX.Obj C) (β := fun i x => Sector x → HX.Obj C) (Sector.legal_obj J_1) (legal_auto V J_1)) (x := fun i => Bins.part g q (X s (x (ieval r i))) j) (Plot.app (α := fun i => NSA.Obj.El (Bins.Row g)) (β := fun i x => Sector V) (f := fun i =>
    Bins.part g q (X s (x (ieval r i)))) (Plot.app (α := fun i => Obj.Flag V) (β := fun i x => NSA.Obj.El (Bins.Row g) → Sector V) (Plot.app (α := fun i => NSA.Obj.El (Bins.Shift g)) (β := fun i x => Obj.Flag V → NSA.Obj.El
    (Bins.Row g) → Sector V) (Plot.app (α := fun i => HX.Obj C) (β := fun i x => NSA.Obj.El (Bins.Shift g) → Obj.Flag x → NSA.Obj.El (Bins.Row g) → Sector x) (Bins.legal_part g J_1) (legal_auto V J_1)) (legal_auto q J_1)) (x := fun i => X s
    (x (ieval r i))) (Plot.app (α := fun i => NSA.Obj.El (Sea A)) (β := fun i x => Obj.Flag V) (Plot.app (α := fun i => NSA.Obj.El (HFinset A)) (β := fun i x => NSA.Obj.El (Sea A) → Obj.Flag V) (l J_1) (legal_auto s J_1)) (x := fun i => x
    (ieval r i)) (Plot.app (α := fun i => NSA.Obj.El ↑J) (β := fun i x => NSA.Obj.El (Sea A)) (T := internalSpace Dyn) (f := fun x_2 => x) (Plot.asLegal (α := fun i => NSA.Obj.El (Sea A)) ‹Plot (α := fun i => NSA.Obj.El (Sea A))
    (S := internalSpace Dyn) x› J_1) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El ↑J) (legal_ieval_const r J_1) (plot_id J_1))))) (legal_auto j J_1)))) (x := fun i_1 => Sector.see (Bins.part g q (X s (x
    (ieval r i_1))) j) (X {i} (x_1 i_1))) (Plot.app (α := fun i => Obj.Flag V) (β := fun i x_2 => Obj.Flag (Sector.obj (Bins.part g q (X s (x (ieval r i))) j))) (Plot.app (α := fun i => Sector V) (β := fun i x => Obj.Flag V → Obj.Flag
    (Sector.obj x)) (Plot.app (α := fun i => HX.Obj C) (β := fun i x => (s : Sector x) → Obj.Flag x → Obj.Flag (Sector.obj s)) (Sector.legal_see J_1) (legal_auto V J_1)) (x := fun i => Bins.part g q (X s (x (ieval r i))) j) (Plot.app
    (α := fun i => NSA.Obj.El (Bins.Row g)) (β := fun i x => Sector V) (f := fun i => Bins.part g q (X s (x (ieval r i)))) (Plot.app (α := fun i => Obj.Flag V) (β := fun i x => NSA.Obj.El (Bins.Row g) → Sector V) (Plot.app (α := fun i =>
    NSA.Obj.El (Bins.Shift g))
                          (β := fun i x => Obj.Flag V → NSA.Obj.El (Bins.Row g) → Sector V) (Plot.app (α := fun i => HX.Obj C) (β := fun i x => NSA.Obj.El (Bins.Shift g) → Obj.Flag x → NSA.Obj.El (Bins.Row g) → Sector x)
                            (Bins.legal_part g J_1) (legal_auto V J_1))
                            (legal_auto q J_1)) (x := fun i => X s (x (ieval r i))) (Plot.app (α := fun i => NSA.Obj.El (Sea A)) (β := fun i x => Obj.Flag V) (Plot.app (α := fun i => NSA.Obj.El (HFinset A)) (β := fun i x => NSA.Obj.El (Sea A) → Obj.Flag V) (l J_1) (legal_auto s J_1)) (x := fun i => x (ieval r i)) (Plot.app (α := fun i => NSA.Obj.El ↑J) (β := fun i x => NSA.Obj.El (Sea A)) (T := internalSpace Dyn) (f := fun x_2 => x) (Plot.asLegal (α := fun i => NSA.Obj.El (Sea A)) ‹Plot (α := fun i => NSA.Obj.El (Sea A)) (S := internalSpace Dyn) x› J_1) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El ↑J) (legal_ieval_const r J_1) (plot_id J_1))))) (legal_auto j J_1))) (x := fun i_1 => X {i} (x_1 i_1)) (Plot.app (α := fun i => NSA.Obj.El (Sea A)) (β := fun i x => Obj.Flag V) (f := fun i_1 => X {i}) (Plot.app (α := fun i => NSA.Obj.El (HFinset A)) (β := fun i x => NSA.Obj.El (Sea A) → Obj.Flag V) (l J_1) (x := fun i_1 => {i}) (legal_auto {i} J_1)) (x := fun i => x_1 i) ‹Plot (α := fun i => NSA.Obj.El (Sea A)) (S := internalSpace Dyn) x_1›))) (x := fun i => Sector.see (Bins.part g q (X s (x (ieval r i))) j) (X ∅ (x_1 i))) (Plot.app (α := fun i => Obj.Flag V) (β := fun i x_2 => Obj.Flag (Sector.obj (Bins.part g q (X s (x (ieval r i))) j))) (Plot.app (α := fun i => Sector V) (β := fun i x => Obj.Flag V → Obj.Flag (Sector.obj x)) (Plot.app (α := fun i => HX.Obj C) (β := fun i x => (s : Sector x) → Obj.Flag x → Obj.Flag (Sector.obj s)) (Sector.legal_see J_1) (legal_auto V J_1)) (x := fun i => Bins.part g q (X s (x (ieval r i))) j) (Plot.app (α := fun i => NSA.Obj.El (Bins.Row g)) (β := fun i x => Sector V) (f := fun i => Bins.part g q (X s (x (ieval r i)))) (Plot.app (α := fun i => Obj.Flag V) (β := fun i x => NSA.Obj.El (Bins.Row g) → Sector V) (Plot.app (α := fun i => NSA.Obj.El (Bins.Shift g)) (β := fun i x => Obj.Flag V → NSA.Obj.El (Bins.Row g) → Sector V) (Plot.app (α := fun i => HX.Obj C) (β := fun i x => NSA.Obj.El (Bins.Shift g) → Obj.Flag x → NSA.Obj.El (Bins.Row g) → Sector x) (Bins.legal_part g J_1) (legal_auto V J_1)) (legal_auto q J_1)) (x := fun i => X s (x (ieval r i))) (Plot.app (α := fun i => NSA.Obj.El (Sea A)) (β := fun i x => Obj.Flag V) (Plot.app (α := fun i => NSA.Obj.El (HFinset A)) (β := fun i x => NSA.Obj.El (Sea A) → Obj.Flag V) (l J_1) (legal_auto s J_1)) (x := fun i => x (ieval r i)) (Plot.app (α := fun i => NSA.Obj.El ↑J) (β := fun i x => NSA.Obj.El (Sea A)) (T := internalSpace Dyn) (f := fun x_2 => x) (Plot.asLegal (α := fun i => NSA.Obj.El (Sea A)) ‹Plot (α := fun i => NSA.Obj.El (Sea A)) (S := internalSpace Dyn) x› J_1) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El ↑J) (legal_ieval_const r J_1) (plot_id J_1))))) (legal_auto j J_1)))
    (x := fun i => X ∅ (x_1 i)) (Plot.app (α := fun i => NSA.Obj.El (Sea A)) (β := fun i x => Obj.Flag V) (f := fun i => X ∅) (Plot.app (α := fun i => NSA.Obj.El (HFinset A)) (β := fun i x => NSA.Obj.El (Sea A) → Obj.Flag V) (l J_1)
      (x := fun i => ∅) (legal_auto ∅ J_1)) (x := fun i => x_1 i) ‹Plot (α := fun i => NSA.Obj.El (Sea A)) (S := internalSpace Dyn) x_1›))) s _ (by intros; rw [h.splice_on,h.splice_off oi,h.splice_off oe])]
  (suffices qqq0 : ∀ (i_1 : NSA.Obj.El (Sea A)), Side.hit σ (X {i} i_1) (X s i_1) ≤ 10 ^ 8 * e (Sector.see (Bins.part g q (X s i_1) j) (X {i} i_1)) (Sector.see (Bins.part g q (X s i_1) j) (X ∅ i_1)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qqi1
      have qq8 := fun (qq1 : Probe) (qq2 : NSA.Obj.El qq1.obj → NSA.Obj.El (Sea A)) (qq3 : Plot qq2) => have qq4 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) ({i}) qq1 :); have qq5 := (Plot.app (@Side.legal_hit G κ C V σ qq1)
        (Plot.app (Plot.app (l qq1) qq4) qq3) :); have qq6 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) s qq1 :); (Plot.app qq5 (Plot.app (Plot.app (l qq1) qq6) qq3) :)
      have qq9 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => Side.hit σ
        (X {i} i_1) (X s i_1)) qq8
      have qq10 := @instHFiniteProdObj _ _ (instHFiniteHFin chunks) (instHFiniteHFin height)
      have qq11 := @instHFiniteProdObj _ _ qq10 (instHFiniteHFin extent)
      have qq12 := @instAirOfSmallRoot _ (@instSmallRootOfLocTier _ qqi1)
      have qq13 := @instHFiniteOfTestable _ (@instTestableOfAir _ qq12)
      have qq14 := @instHFiniteArr _ _ qq13 (@instHFiniteFixedOfFinite _ Bool.instFinite)
      have qq15 := @instHFiniteArr _ _ qq11 qq14
      have qq16 := @tape_nonempty A Reed
      let qq17 := HDist.measure (HDist.unif (Sea A))
      have qq18 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
      have qq19 := @Scale.instSmallProdObj _ _ _ qq18 instSmallRootSheet
      have qq20 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
      have qq21 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qqi1) (@instAirOfSmallRoot _ qq20)
      have qq22 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ qq19 qq21)
      have qq23 := @HMeasure.slim_of_testable _ qq17 qq22
      have qq24 := @instModMassMeasure (Sea A) G (HDist.unif (Sea A))
      have qq25 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval qq17) (fun i_1 => Side.hit σ (X {i} i_1) (X s i_1)) qq9
      have qq42 := fun (qq26 : Probe) (qq27 : NSA.Obj.El qq26.obj → NSA.Obj.El (Sea A)) (qq28 : Plot qq27) => have qq29 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V qq26 :); have qq30 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (Bins.Shift g)) q qq26 :); have qq31 := (Plot.app (Plot.app (@Bins.legal_part G κ C g qq26) qq29) qq30 :); have qq32 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) s qq26 :); have qq33 := (Plot.app qq31 (Plot.app (Plot.app
        (l qq26) qq32) qq28) :); have qq34 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Bins.Row g)) j qq26 :); have qq35 := (Plot.app (Plot.app (@Sector.legal_obj G κ C qq26) qq29) (Plot.app qq33 qq34) :); have qq36 := (Plot.app (Plot.app
        (@Sector.legal_see G κ C qq26) qq29) (Plot.app qq33 qq34) :); have qq37 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) ({i}) qq26 :); have qq38 := (Plot.app qq36 (Plot.app (Plot.app (l qq26) qq37) qq28) :);
        have qq39 := (Plot.app (Plot.app (@legal_e G κ C qq26) qq35) qq38 :); have qq40 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) ∅ qq26 :); have qq41 := (Plot.app qq36 (Plot.app (Plot.app (l qq26) qq40) qq28) :);
        (Plot.app qq39 qq41 :)
      have qq43 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => e (Sector.see
        (Bins.part g q (X s i_1) j) (X {i} i_1)) (Sector.see (Bins.part g q (X s i_1) j) (X ∅ i_1))) qq42
      have qq44 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval qq17) (fun i_1 => e (Sector.see (Bins.part g q (X s i_1) j) (X {i} i_1)) (Sector.see (Bins.part g q (X s i_1) j) (X ∅ i_1))) qq43
      have qq45 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
      have qq46 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq23 qq24 _ (@instSupportSupp (Sea A) qq17)
      have qq47 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ qq25 (Sums.mul_left _ ((10 ^ 8 : (Scale.R G)) :) qq44) True.intro qqq0)); intro; exact k.signal _ _ _ _ (b _)

theorem rotor_mass (k : Pick σ g j) (b : Ground X) (s) (i : A) :
    ravg (fun x => σ.hit (X {i} x) (X s x)) ≤ ravg (fun z => wt (rotor X s g j z)) ∧
    ravg (fun z => wt (rotor X s g j z)) ≤ 10^10 * ex (X s) (X ∅) (1/1000000) := by
  have l : Legal X := h.legal
  rw [ravg_pair (hf := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (legal_wt J) (legal_auto V J)) (Plot.app (legal_rotor (fun I => l I) J) ‹Plot x›)) (fun z => wt (rotor X s g j z))]
  have f (x : G.R) : x = ravg (fun _ : g.Shift => x) := by simp
  simp only [rotor_pair]
  constructor
  · refine le_trans (f _).le ?_
    (suffices q0 : ∀ (x20 : NSA.Obj.El (Bins.Shift g)), @LE.le (Scale.R G) _ (ravg fun x => Side.hit σ (X {i} x) (X s x)) (@ravg G (Sea A) instHFiniteOfTestable _ (fun j_1 => wt (Bins.part g x20 (X s j_1) j))) from (by
        rename_i qi1 _
        set_option backward.isDefEq.respectTransparency false in
        let q3 := Bins.Shift g
        have q5 := @instHFiniteProdObj _ _ (instHFiniteHFin chunks) (instHFiniteHFin height)
        have q6 := @instHFiniteProdObj _ _ q5 (instHFiniteHFin extent)
        have q7 := @instAirOfSmallRoot _ (@instSmallRootOfLocTier _ qi1)
        have q8 := @instHFiniteOfTestable _ (@instTestableOfAir _ q7)
        have q9 := @instHFiniteArr _ _ q8 (@instHFiniteFixedOfFinite _ Bool.instFinite)
        have q10 := @instHFiniteArr _ _ q6 q9
        have q11 := @tape_nonempty A Reed
        have q13 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => @legal_auto _ _ _ (Scale.instAllLegalR G) (ravg fun x => Side.hit σ (X {i} x) (X s x)) q1
        let q14 : (Space.{1}) := Space.witness (internalSpace Dyn)
        have q15 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q14 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => ravg fun x => Side.hit σ (X {i} x) (X s x)) q13
        have q16 := instHFiniteHFin g.k
        have q17 := @Bins.instNonemptyElShift G g
        let q18 := HDist.measure (HDist.unif q3)
        have q19 := @Scale.Small.testable _ _ (@Bins.instSmallShift G g)
        have q20 := @HMeasure.slim_of_testable _ q18 q19
        have q21 := @instModMassMeasure q3 G (HDist.unif q3)
        have q22 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q18) (fun i_1 => ravg fun x => Side.hit σ (X {i} x) (X s x)) q15
        have q28 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
        have q29 := @Scale.instSmallProdObj _ _ _ q28 instSmallRootSheet
        have q30 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
        have q31 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qi1) (@instAirOfSmallRoot _ q30)
        have q32 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q29 q31)
        have q54 := fun (q23 : Probe) (q24 : NSA.Obj.El q23.obj → NSA.Obj.El q3) (q25 : Plot q24) => have q26 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Sea A) q23 :); have q33 := (plot_proof (fun
          (q27 : NSA.Obj.El q23.obj) => q32) :); have q34 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q23) q26) (fun (q27 : NSA.Obj.El q23.obj) => q32) q33 :); have q36 := (fun (q35 : NSA.Obj.El q23.obj) =>
          @instHFiniteOfTestable _ q32 :); have q37 := (@Plot.app _ _ _ _ _ _ _ _ q34 q36 (plot_proof q36) :); have q39 := (plot_proof (fun (q38 : NSA.Obj.El q23.obj) => q11) :); have q40 := (@Plot.app _ _ _ _ _ _ _ _ q37 (fun
          (q38 : NSA.Obj.El q23.obj) => q11) q39 :); have q52 := (fun (q41 : Probe) (q42 : NSA.Obj.El (Arr q41.obj q23.obj)) (q43 : NSA.Obj.El q41.obj → NSA.Obj.El (Sea A)) (q44 : Plot q43) => have q45 := (@legal_auto _ _ _
          (@Obj.instAllLegal G κ C) V q41 :); have q46 := (Plot.app (@legal_ieval_const q41.obj q23.obj q42 q41) (plot_id q41) :); have q47 := (Plot.app (Plot.app (@Bins.legal_part G κ C g q41) q45) (Plot.app (Plot.asLegal q25 q41) q46) :);
          have q48 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) s q41 :); have q49 := (Plot.app q47 (Plot.app (Plot.app (l q41) q48) q44) :); have q50 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Bins.Row g)) j q41 :); (Plot.app
          (Plot.app (@legal_wt G κ C q41) q45) (Plot.app q49 q50) :) :); have q53 := (@plot_fun q23 (fun i => NSA.Obj.El (Sea A)) (fun i x => Scale.R G) (internalSpace Dyn) q14 (fun i => instLawElInternalSpaceDyn (Sea A)) (fun i x =>
          Scale.instLawRWitnessInternalSpaceDyn G) (fun i j_1 => wt (Bins.part g (q24 i) (X s j_1) j)) q52 :); (Plot.app q40 q53 :)
        have q55 := @instHFiniteOfTestable _ q32
        have q56 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q14 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun j_1 => wt (Bins.part g i (X s j_1) j)) q54
        have q57 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q18) (fun i => ravg fun j_1 => wt (Bins.part g i (X s j_1) j)) q56
        have q58 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q20 q21 _ (@instSupportSupp q3 q18)
        have q59 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q22 q57 True.intro q0)); intro; 
                      (suffices q0 : (by rename_i qi1 _ qi2; exact (∀ (i_1 : NSA.Obj.El (Sea A)), Side.hit σ (X {i} i_1) (X s i_1) ≤ wt (Bins.part g qi2 (X s i_1) j)) : Prop) from (by
                          rename_i qi1 _ qi2
                          set_option backward.isDefEq.respectTransparency false in
                          have q7 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (Sea A)) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) ({i}) q1 :); have q5 := (Plot.app
                            (@Side.legal_hit G κ C V σ q1) (Plot.app (Plot.app (l q1) q4) q3) :); have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) s q1 :); (Plot.app q5 (Plot.app (Plot.app (l q1) q6) q3) :)
                          have q8 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G)
                            (fun i_1 => Side.hit σ (X {i} i_1) (X s i_1)) q7
                          have q9 := @instHFiniteProdObj _ _ (instHFiniteHFin chunks) (instHFiniteHFin height)
                          have q10 := @instHFiniteProdObj _ _ q9 (instHFiniteHFin extent)
                          have q11 := @instAirOfSmallRoot _ (@instSmallRootOfLocTier _ qi1)
                          have q12 := @instHFiniteOfTestable _ (@instTestableOfAir _ q11)
                          have q13 := @instHFiniteArr _ _ q12 (@instHFiniteFixedOfFinite _ Bool.instFinite)
                          have q14 := @instHFiniteArr _ _ q10 q13
                          have q15 := @tape_nonempty A Reed
                          let q16 := HDist.measure (HDist.unif (Sea A))
                          have q17 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                          have q18 := @Scale.instSmallProdObj _ _ _ q17 instSmallRootSheet
                          have q19 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                          have q20 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qi1) (@instAirOfSmallRoot _ q19)
                          have q21 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q18 q20)
                          have q22 := @HMeasure.slim_of_testable _ q16 q21
                          have q23 := @instModMassMeasure (Sea A) G (HDist.unif (Sea A))
                          have q24 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q16) (fun i_1 => Side.hit σ (X {i} i_1) (X s i_1)) q8
                          have q35 := fun (q25 : Probe) (q26 : NSA.Obj.El q25.obj → NSA.Obj.El (Sea A)) (q27 : Plot q26) => have q28 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q25 :); have q29 := (@legal_auto _ _ _
                            (NSA.instAllLegalEl (Bins.Shift g)) qi2 q25 :); have q30 := (Plot.app (Plot.app (@Bins.legal_part G κ C g q25) q28) q29 :); have q31 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) s q25 :);
                            have q32 := (Plot.app q30 (Plot.app (Plot.app (l q25) q31) q27) :); have q33 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Bins.Row g)) j q25 :); (Plot.app (Plot.app (@legal_wt G κ C q25) q28) (Plot.app q32 q33) :)
                          have q36 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G)
                            (fun i => wt (Bins.part g qi2 (X s i) j)) q35
                          have q37 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q16) (fun i => wt (Bins.part g qi2 (X s i) j)) q36
                          have q38 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q22 q23 _ (@instSupportSupp (Sea A) q16)
                          have q39 := @Scale.instIsStrictOrderedRingR G
                          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q24 q37 True.intro q0)); intro; exact k.mass_low ..
  · refine le_trans ?_ (f _).ge
    (suffices q0 : ∀ (x20 : NSA.Obj.El (Bins.Shift g)), @LE.le (Scale.R G) _ (@ravg G (Sea A) instHFiniteOfTestable _ (fun j_1 => wt (Bins.part g x20 (X s j_1) j))) (10 ^ 10 * ex (X s) (X ∅) (1 / 1000000)) from (by
        rename_i qi1 _
        set_option backward.isDefEq.respectTransparency false in
        let q3 := Bins.Shift g
        have q7 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
        have q8 := @Scale.instSmallProdObj _ _ _ q7 instSmallRootSheet
        have q9 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
        have q10 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qi1) (@instAirOfSmallRoot _ q9)
        have q11 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q8 q10)
        let q31 : (Space.{1}) := Space.witness (internalSpace Dyn)
        have q33 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Sea A) q1 :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
          (@legal_ravg.{0} G q1) q5) (fun (q6 : NSA.Obj.El q1.obj) => q11) (plot_proof (fun (q6 : NSA.Obj.El q1.obj) => q11)) :); have q14 := (fun (q13 : NSA.Obj.El q1.obj) => @instHFiniteOfTestable _ q11 :);
          have q15 := (@Plot.app _ _ _ _ _ _ _ _ q12 q14 (plot_proof q14) :); have q17 := (fun (q16 : NSA.Obj.El q1.obj) => @tape_nonempty A Reed :); have q18 := (@Plot.app _ _ _ _ _ _ _ _ q15 q17 (plot_proof q17) :); have q30 := (fun
          (q19 : Probe) (q20 : NSA.Obj.El (Arr q19.obj q1.obj)) (q21 : NSA.Obj.El q19.obj → NSA.Obj.El (Sea A)) (q22 : Plot q21) => have q23 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q19 :); have q24 := (Plot.app
          (@legal_ieval_const q19.obj q1.obj q20 q19) (plot_id q19) :); have q25 := (Plot.app (Plot.app (@Bins.legal_part G κ C g q19) q23) (Plot.app (Plot.asLegal q4 q19) q24) :); have q26 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (HFinset A)) s q19 :); have q27 := (Plot.app q25 (Plot.app (Plot.app (l q19) q26) q22) :); have q28 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Bins.Row g)) j q19 :); (Plot.app (Plot.app (@legal_wt G κ C q19) q23)
          (Plot.app q27 q28) :) :); have q32 := (@plot_fun q1 (fun i => NSA.Obj.El (Sea A)) (fun i x => Scale.R G) (internalSpace Dyn) q31 (fun i => instLawElInternalSpaceDyn (Sea A)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G)
          (fun i j_1 => wt (Bins.part g (q2 i) (X s j_1) j)) q30 :); (Plot.app q18 q32 :)
        have q34 := @instHFiniteOfTestable _ q11
        have q35 := @tape_nonempty A Reed
        have q36 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q31 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun j_1 => wt (Bins.part g i (X s j_1) j)) q33
        have q37 := @Scale.Small.testable _ _ (@Bins.instSmallShift G g)
        have q38 := @instHFiniteOfTestable _ q37
        have q39 := @Bins.instNonemptyElShift G g
        let q40 := HDist.measure (HDist.unif q3)
        have q41 := @HMeasure.slim_of_testable _ q40 q37
        have q42 := @instModMassMeasure q3 G (HDist.unif q3)
        have q43 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q40) (fun i => ravg fun j_1 => wt (Bins.part g i (X s j_1) j)) q36
        have q47 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
        have q48 := @instHFiniteProdObj _ _ (instHFiniteHFin chunks) (instHFiniteHFin height)
        have q49 := @instHFiniteProdObj _ _ q48 (instHFiniteHFin extent)
        have q50 := @instAirOfSmallRoot _ (@instSmallRootOfLocTier _ qi1)
        have q51 := @instHFiniteOfTestable _ (@instTestableOfAir _ q50)
        have q52 := @instHFiniteArr _ _ q51 (@instHFiniteFixedOfFinite _ Bool.instFinite)
        have q53 := @instHFiniteArr _ _ q49 q52
        have q54 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
        have q56 := fun (q44 : Probe) (q45 : NSA.Obj.El q44.obj → NSA.Obj.El q3) (q46 : Plot q45) => @legal_auto _ _ _ (Scale.instAllLegalR G) (10 ^ 10 * ex (X s) (X ∅) (1 / 1000000) :) q44
        have q57 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q31 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) ((fun i => 10 ^ 10 * ex (X s) (X ∅)
          (1 / 1000000) : (NSA.Obj.El q3 → Scale.R G)) :) q56
        have q58 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q40) ((fun i => 10 ^ 10 * ex (X s) (X ∅) (1 / 1000000) : (NSA.Obj.El q3 → Scale.R G)) :) q57
        have q59 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q41 q42 _ (@instSupportSupp q3 q40)
        have q60 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q43 q58 True.intro q0)); intro; unfold ex; 
                                 (suffices q0 : (by rename_i qi1 _ qi2; exact (∀ (i : NSA.Obj.El (Sea A)), wt (Bins.part g qi2 (X s i) j) ≤ 10 ^ 10 * Flag.excess (X s i) (X ∅ i) (1 / 1000000)) : Prop) from (by
                                     rename_i qi1 _ qi2
                                     set_option backward.isDefEq.respectTransparency false in
                                     have q10 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (Sea A)) (q3 : Plot q2) => have q4 := (Plot.app (@legal_wt G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :);
                                       have q5 := (Plot.app (@Bins.legal_part G κ C g q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Bins.Shift g)) qi2 q1 :);
                                       have q7 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) s q1 :); have q8 := (Plot.app (Plot.app q5 q6) (Plot.app (Plot.app (l q1) q7) q3) :); have q9 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                       (Bins.Row g)) j q1 :); (Plot.app q4 (Plot.app q8 q9) :)
                                     have q11 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Sea A)) (fun x =>
                                       Scale.instLawRWitnessInternalSpaceDyn G) (fun i => wt (Bins.part g qi2 (X s i) j)) q10
                                     have q12 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                                     have q13 := @Scale.instSmallProdObj _ _ _ q12 instSmallRootSheet
                                     have q14 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                                     have q15 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qi1) (@instAirOfSmallRoot _ q14)
                                     have q16 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q13 q15)
                                     have q17 := @instHFiniteOfTestable _ q16
                                     have q18 := @tape_nonempty A Reed
                                     let q19 := HDist.measure (HDist.unif (Sea A))
                                     have q20 := @HMeasure.slim_of_testable _ q19 q16
                                     have q21 := @instModMassMeasure (Sea A) G (HDist.unif (Sea A))
                                     have q22 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q19) (fun i => wt (Bins.part g qi2 (X s i) j)) q11
                                     have q31 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                     have q33 := fun (q23 : Probe) (q24 : NSA.Obj.El q23.obj → NSA.Obj.El (Sea A)) (q25 : Plot q24) => have q26 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q23 :); have q27 := (@legal_auto _ _ _
                                       (NSA.instAllLegalEl (HFinset A)) s q23 :); have q28 := (Plot.app (Plot.app (@Flag.legal_excess G κ C q23) q26) (Plot.app (Plot.app (l q23) q27) q25) :); have q29 := (@legal_auto _ _ _
                                       (NSA.instAllLegalEl (HFinset A)) ∅ q23 :); have q30 := (Plot.app q28 (Plot.app (Plot.app (l q23) q29) q25) :); have q32 := (@legal_auto _ _ _ (Scale.instAllLegalR G) (1 / 1000000) q23 :);
                                       (Plot.app q30 q32 :)
                                     have q34 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Sea A)) (fun x =>
                                       Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.excess (X s i) (X ∅ i) (1 / 1000000)) q33
                                     have q35 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q19) (fun i => Flag.excess (X s i) (X ∅ i) (1 / 1000000)) q34
                                     have q36 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                     have q37 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q20 q21 _ (@instSupportSupp (Sea A) q19)
                                     have q38 := @Scale.instIsStrictOrderedRingR G
                                     exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q22 (Sums.mul_left _ ((10 ^ 10 : (Scale.R G)) :) q35) True.intro q0)); intro; exact k.mass_high _ _ _ (b _)

set_option maxHeartbeats 4000000 in
theorem pivot (flat : Smooth wave X m) (ground : Ground X)
    {i : A} (off : i ∉ s) (card : pebble.Mod (HFinset.card s)) (no : ¬ Quiet m (X {i}) (X s)) :
    ∃ (J : NSA.Obj.{0}) (_ : Testable J) (_ : Nonempty J) (t : J → V.Sector),
      Roll X m s i t := by
  have lx : Legal X := h.legal
  obtain ⟨d,nd⟩ : ∃ d : Side, ¬ Small pebble m (ravg fun x => d.hit (X {i} x) (X s x)) := by
    by_contra! a; exact no ⟨a .plus,a .minus⟩
  have r : Ridge wave 509999930 := ⟨by decide,by unfold locTier; (set_option backward.isDefEq.respectTransparency false in
                                                                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                  let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                  let q5 := Q 5
                                                                  have q7 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _
                                                                    (@Q_large _)) (Tropic.Step.of_zero q4 q5 true q2)
                                                                  have q8 := Tropic.Step.cmp_link q4 (Scale.v pebble) q5 (Tropic.Step.one q4) (@And.right _ _ (@QS_cmp _)) q7
                                                                  have q9 := @Nat.le_of_ble_eq_true (Nat.succ 509999900) 509999930 rfl
                                                                  have q10 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 509999900) (Q 509999930) (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap q9)
                                                                  have q11 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Q 509999930) fun h => Scale.v
                                                                    (QS 509999900)) }) 1 (Q 509999930) 5 rfl rfl
                                                                  have q12 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Q 509999930) fun h => Scale.v
                                                                    (QS 509999900)) }) 0 (Tropic.Step.one q4) 5 rfl rfl
                                                                  have q13 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Q 509999900) (Scale.v (QS 509999930)))
                                                                  have q14 := Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q12 (And.right (QS_cmp 509999930)) (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.rightMark _ _ _ _ q13)
                                                                  have q15 := Tropic.checked q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Q 509999930) fun h => Scale.v (QS 509999900)) })
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0))
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
                                                                  have q16 := Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q11 q10 q8 _ q14 q15
                                                                  have q19 := fun (q1 : ¬QS 509999900 ≤ QS 509999930) => have q17 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ (@Tropic.spot_intro q4 _ 2 _ 5 rfl rfl) q1 q8 _
                                                                    (@Tropic.Mag.weak q4 _ _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 5 rfl rfl) _ _ q12 (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_z q4 _ _ _ q1)
                                                                    (@Tropic.Mag.leftMark q4 _ _ _ q13)) (@Tropic.checked q4 _ _ 5 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q16 q17) :)
                                                                  exact Classical.byContradiction q19),by (set_option backward.isDefEq.respectTransparency false in
                                                                                                           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                           let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                                           let q5 := Q 5
                                                                                                           have q7 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4
                                                                                                             (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q5 true q2)
                                                                                                           have q8 := Tropic.Step.cmp_link q4 (Scale.v pebble) q5 (Tropic.Step.one q4) (@And.right _ _ (@QS_cmp _)) q7
                                                                                                           have q9 := @Nat.le_of_ble_eq_true (Nat.succ (509999930 + 2)) 509999960 rfl
                                                                                                           have q10 := @Iff.mp _ (¬Tropic.Cmp q4 (Q (509999930 + 2)) (Q 509999960) (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap q9)
                                                                                                           have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h =>
                                                                                                                                                 Q 509999960) (Tropic.fork q4 2 (fun h => Q (509999930 + 2)) fun h => Tropic.Step.cost q4 (Q
                                                                                                             (509999930 + 2))) }) 1 (Q 509999960) 7 rfl rfl
                                                                                                           have q12 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h =>
                                                                                                                                                 Q 509999960) (Tropic.fork q4 2 (fun h => Q (509999930 + 2)) fun h => Tropic.Step.cost q4 (Q
                                                                                                             (509999930 + 2))) }) 0 (Tropic.Step.one q4) 7 rfl rfl
                                                                                                           have q13 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Q (509999930 + 2)) (Scale.v wave))
                                                                                                           have q14 := Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q12 (And.right (QS_cmp 509999960)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                                                                             (Tropic.Mag.rightMark _ _ _ _ q13)
                                                                                                           have q15 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h =>
                                                                                                                                              Q 509999960) (Tropic.fork q4 2 (fun h => Q (509999930 + 2)) fun h => Tropic.Step.cost q4 (Q
                                                                                                             (509999930 + 2))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                             (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                                                                                                           have q16 := Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q11 q10 q8 _ q14 q15
                                                                                                           have q17 := @Nat.le_of_ble_eq_true (Nat.succ 5) (509999930 + 2) rfl
                                                                                                           have q18 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Q (509999930 + 2)) (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap q17)
                                                                                                           have q19 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h =>
                                                                                                                                                 Q 509999960) (Tropic.fork q4 2 (fun h => Q (509999930 + 2)) fun h => Tropic.Step.cost q4 (Q
                                                                                                             (509999930 + 2))) }) 2 (Q (509999930 + 2)) 7 rfl rfl
                                                                                                           have q20 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h =>
                                                                                                                                                 Q 509999960) (Tropic.fork q4 2 (fun h => Q (509999930 + 2)) fun h => Tropic.Step.cost q4 (Q
                                                                                                             (509999930 + 2))) }) 3 (Tropic.Step.cost q4 (Q (509999930 + 2))) 7 rfl rfl
                                                                                                           have q21 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Q (509999930 + 2)) (Scale.v wave))
                                                                                                           have q22 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _ q19 _ _ q20 (Tropic.Step.cost_lb q4 (Q (509999930 + 2)))
                                                                                                             (Tropic.Step.cmp_z _ _ _ _ q18) q21
                                                                                                           have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl)
                                                                                                             (@Tropic.Mag.leftMark q4 _ _ _ q13)) _ q22
                                                                                                           have q24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q12)) _ q23
                                                                                                           have q27 := fun (q1 : ¬Scale.Mod wave (Q (509999930 + 2))) => have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _
                                                                                                             (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) q1 q8 _ q24 (@Tropic.checked q4 _ _ 7 rfl rfl) :);
                                                                                                             (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q16 q25) :)
                                                                                                           exact Classical.byContradiction q27),by 
                                                                                                          (set_option backward.isDefEq.respectTransparency false in
                                                                                                           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                           let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                                           let q5 := Q 5
                                                                                                           have q7 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4
                                                                                                             (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q5 true q2)
                                                                                                           let q8 := Tropic.Step.one q4
                                                                                                           have q9 := Tropic.Step.cmp_link q4 (Scale.v pebble) q5 q8 (@And.right _ _ (@QS_cmp _)) q7
                                                                                                           have q10 := @Nat.le_of_ble_eq_true (Nat.succ 509999960) 510000000 rfl
                                                                                                           have q11 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 509999960) (Q 510000000) q8) (@Iff.refl _) (Q_gap q10)
                                                                                                           let q12 := Tropic.Step.cost q4 (Scale.v wave)
                                                                                                           let q13 := Tropic.Step.cost q4 (Scale.v ledgerD)
                                                                                                           have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                           let q15 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q12) fun h => q8)
                                                                                                                                              (Tropic.fork q4 2 (fun h => Scale.v wave) (Tropic.fork q4 3 (fun h => q13) fun h =>
                                                                                                                                              Scale.v ledgerD))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Q 510000000) (Tropic.fork q4 6
                                                                                                             (fun h => Q 509999960) fun h => 2)) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 2 (Scale.v wave)) (Tropic.fork q4 9 (fun h =>
                                                                                                             Tropic.Op.sub q4 2 (Scale.v ledgerD)) fun h => Tropic.Step.cost q4 (Q 510000000)))) }
                                                                                                           have q16 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q15 1 q8 11 rfl rfl)
                                                                                                           have q17 := Tropic.Mag.ofUnit _ _ (Q 509999960) _ (Tropic.Mag.negUnit _ _ _ q16)
                                                                                                           have q18 := Tropic.spot_intro q4 q15 4 (Scale.v ledgerD) 11 rfl rfl
                                                                                                           have q22 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q4 q15 _ (@Tropic.Lin.rscale q4 q15 _ _
                                                                                                             (@Tropic.spot_intro q4 q15 7 _ 11 rfl rfl) q8 _ (Tropic.spot_intro q4 q15 1 q8 11 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2)) _
                                                                                                             (@Tropic.Lin.radd q4 q15 _ _ (@Tropic.spot_intro q4 q15 9 _ 11 rfl rfl) _ _ q18 _ _ (@Tropic.spot_intro q4 q15 7 _ 11 rfl rfl)
                                                                                                             (@Tropic.Op.subRow q4 _ _)))
                                                                                                           have q23 := Tropic.spot_intro q4 q15 9 (Tropic.Op.sub q4 2 (Scale.v ledgerD)) 11 rfl rfl
                                                                                                           have q24 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v ledgerD))) (Tropic.Op.leSub q4 2 (Scale.v ledgerD))
                                                                                                             (Scale.two_le (QS 510000000))
                                                                                                           have q27 := fun (q21 : ¬Tropic.Promo q4 true q8 (Scale.v ledgerD)) => have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                                             (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q18 q21) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9)))
                                                                                                             (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q23 q24) :);
                                                                                                             (Tropic.Lin.finish q4 q15 true q8 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q4 q15 1 q8 11 rfl rfl)
                                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 7)) 1) (Tropic.Pack.swap
                                                                                                                (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9))
                                                                                                                (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9)))))
                                                                                                                (Tropic.Lin.plus _ _ _ _ _ q22 _ q25) 1 (@Tropic.checked q4 q15 _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
                                                                                                           have q28 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q27)
                                                                                                           let q29 := Tropic.Step.two q4
                                                                                                           have q30 := Tropic.spot_intro q4 q15 2 (Scale.v wave) 11 rfl rfl
                                                                                                           have q32 := Tropic.spot_intro q4 q15 6 (Q 509999960) 11 rfl rfl
                                                                                                           have q33 := @Nat.le_of_ble_eq_true (Nat.succ 5) 509999960 rfl
                                                                                                           have q34 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Q 509999960) q8) (@Iff.refl _) (Q_gap q33)
                                                                                                           have q35 := Tropic.Mag.ofUnit _ _ q5 _ (Tropic.Mag.negUnit _ _ _ q16)
                                                                                                           have q38 := fun (q36 : Tropic.Good q4 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q36)
                                                                                                           have q42 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap
                                                                                                             (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                             (Nat.pow 11 6))))) 11 rfl rfl
                                                                                                           have q44 := fun (q31 : Tropic.Cmp q4 q29 q12 q8) => have q39 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                             (Tropic.spot_intro q4 q15 0 q12 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q8 11 rfl rfl) q31 q38 (Tropic.Mag.twoMark q4 q5) :);
                                                                                                             have q40 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q12 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q35 _ q39)
                                                                                                             (@Tropic.checked q4 q15 _ 11 rfl rfl) :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _ q32 _ _
                                                                                                             (Tropic.spot_intro q4 q15 1 q8 11 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q34) q40 :);
                                                                                                             have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q8 11 rfl rfl) _ _ q32 q34 q9 _ q41 q42 :);
                                                                                                             (Tropic.Mag.finish _ _ q43 :)
                                                                                                           have q45 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q4 q15 0 q12 11 rfl rfl) _ _ q30 (Tropic.Step.cost_ub _ _ q44) q38
                                                                                                             (Tropic.Mag.twoMark q4 (Q 509999960))
                                                                                                           have q47 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q4 q15 _ (@Tropic.Lin.rscale q4 q15 _ _
                                                                                                             (@Tropic.spot_intro q4 q15 7 _ 11 rfl rfl) q8 _ (Tropic.spot_intro q4 q15 1 q8 11 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2)) _
                                                                                                             (@Tropic.Lin.radd q4 q15 _ _ (@Tropic.spot_intro q4 q15 8 _ 11 rfl rfl) _ _ q30 _ _ (@Tropic.spot_intro q4 q15 7 _ 11 rfl rfl)
                                                                                                             (@Tropic.Op.subRow q4 _ _)))
                                                                                                           have q48 := Tropic.spot_intro q4 q15 8 (Tropic.Op.sub q4 2 (Scale.v wave)) 11 rfl rfl
                                                                                                           have q49 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v wave))) (Tropic.Op.leSub q4 2 (Scale.v wave))
                                                                                                             (Scale.two_le (QS 509999960))
                                                                                                           have q52 := fun (q46 : ¬Tropic.Promo q4 true q8 (Scale.v wave)) => have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                                             (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q30 q46) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8)))
                                                                                                             (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q48 q49) :);
                                                                                                             (Tropic.Lin.finish q4 q15 true q8 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q4 q15 1 q8 11 rfl rfl)
                                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 7)) 1) (Tropic.Pack.swap
                                                                                                                (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8))
                                                                                                                (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8)))))
                                                                                                                (Tropic.Lin.plus _ _ _ _ _ q47 _ q50) 1 (@Tropic.checked q4 q15 _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
                                                                                                           have q53 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q52)
                                                                                                           have q54 := Tropic.Mag.weak _ _ _ _ _ _ q30 _ _ (Tropic.spot_intro q4 q15 1 q8 11 rfl rfl) (@And.left _ _ (@QS_cmp _))
                                                                                                             (Tropic.Step.cmp_link _ q29 _ _ q53 q9) (Tropic.Mag.rootMark q4 (Q 509999960))
                                                                                                           have q55 := Tropic.Mag.plus _ _ _ _ q17 _ (Tropic.Mag.plus _ _ _ _ q45 _ q54)
                                                                                                           have q56 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q12 11 rfl rfl) _ q55 (@Tropic.checked q4 q15 _ 11 rfl rfl)
                                                                                                           have q59 := Tropic.spot_intro q4 q15 5 (Q 510000000) 11 rfl rfl
                                                                                                           have q65 := Tropic.Mag.ofUnit _ _ (Q 509999960) _ q16
                                                                                                           have q67 := fun (q60 : Tropic.Cmp q4 q29 (Tropic.Step.cost q4 (Q 510000000)) q8) => have q61 := (Tropic.Mag.plus _ _ _ _ q17 _
                                                                                                             (@Tropic.Mag.weak q4 q15 _ q29 _ _ (@Tropic.spot_intro q4 q15 10 _ 11 rfl rfl) q8 _ (Tropic.spot_intro q4 q15 1 q8 11 rfl rfl) q60
                                                                                                             (@Tropic.Step.cmp_link q4 q29 _ _ (@Tropic.Step.cost_lb q4 _) (Tropic.Step.cmp_z _ _ _ _ q11)) (Tropic.Mag.twoMark q4
                                                                                                             (Q 509999960))) :); have q62 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 q15 10 _ 11 rfl rfl) _ q61
                                                                                                             (@Tropic.checked q4 q15 _ 11 rfl rfl) :); have q63 := (Tropic.Mag.marked _ _ _ _ _
                                                                                                             (@Tropic.spot_intro q4 q15 10 _ 11 rfl rfl) q62 :); have q64 := (Tropic.Mag.plus _ _ _ _ q63 _
                                                                                                             (@Tropic.Mag.weak q4 q15 _ q29 _ _ q59 _ _ (@Tropic.spot_intro q4 q15 10 _ 11 rfl rfl) (@Tropic.Step.cost_lb q4 _)
                                                                                                             (Tropic.Step.cmp_z _ _ _ _ q11) (Tropic.Mag.twoMark q4 (Q 509999960))) :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                             (Tropic.spot_intro q4 q15 1 q8 11 rfl rfl) _ _ q59 q11 q9 _ (Tropic.Mag.plus _ _ _ _ q65 _ q64)
                                                                                                             (@Tropic.checked q4 q15 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q66 :)
                                                                                                           have q68 := Tropic.Mag.weak _ _ _ q29 _ _ (@Tropic.spot_intro q4 q15 10 _ 11 rfl rfl) _ _ q59 (Tropic.Step.cost_ub _ _ q67)
                                                                                                             (@Tropic.Step.cmp_link q4 q29 _ _ (@Tropic.Step.cost_lb q4 _) (Tropic.Step.cmp_z _ _ _ _ q11)) (Tropic.Mag.twoMark q4
                                                                                                             (Q 509999960))
                                                                                                           have q71 := fun (q69 : Tropic.Good q4 false false q13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q69)
                                                                                                           have q80 := fun (q58 : Tropic.Cmp q4 q29 q13 q8) => have q72 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                             (Tropic.spot_intro q4 q15 3 q13 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q8 11 rfl rfl) q58 q71 (Tropic.Mag.twoMark q4
                                                                                                             (Q 509999960)) :); have q73 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q15 3 q13 11 rfl rfl) _
                                                                                                             (Tropic.Mag.plus _ _ _ _ q17 _ q72) (@Tropic.checked q4 q15 _ 11 rfl rfl) :); have q74 := (Tropic.Mag.weak _ _ _ _ _ _ q59 _ _
                                                                                                             (Tropic.spot_intro q4 q15 1 q8 11 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q11) q73 :);
                                                                                                             have q75 := (Tropic.Mag.plus _ _ _ _ q17 _ (Tropic.Mag.plus _ _ _ _ q68 _ q74) :); have q76 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                                                             (@Tropic.spot_intro q4 q15 10 _ 11 rfl rfl) _ q75 (@Tropic.checked q4 q15 _ 11 rfl rfl) :);
                                                                                                             have q77 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q15 10 _ 11 rfl rfl) q76 :);
                                                                                                             have q78 := (Tropic.Mag.plus _ _ _ _ q77 _ (@Tropic.Mag.weak q4 q15 _ q29 _ _ q59 _ _ (@Tropic.spot_intro q4 q15 10 _ 11 rfl rfl)
                                                                                                             (@Tropic.Step.cost_lb q4 _) (Tropic.Step.cmp_z _ _ _ _ q11) (Tropic.Mag.twoMark q4 (Q 509999960))) :);
                                                                                                             have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q8 11 rfl rfl) _ _ q59 q11 q9 _
                                                                                                             (Tropic.Mag.plus _ _ _ _ q65 _ q78) (@Tropic.checked q4 q15 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q79 :)
                                                                                                           have q81 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q4 q15 3 q13 11 rfl rfl) _ _ q18 (Tropic.Step.cost_ub _ _ q80) q71
                                                                                                             (Tropic.Mag.twoMark q4 (Q 509999960))
                                                                                                           have q85 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap
                                                                                                             (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                             (Nat.pow 11 5))))) 11 rfl rfl
                                                                                                           have q87 := fun (q1 : ¬wave < ledgerD) => have q20 := (fun (q19 : ¬Tropic.Cmp q4 (Scale.v wave) (Scale.v ledgerD) q8) => q1
                                                                                                             (@Iff.mpr _ _ (@Iff.refl _) q19) :); have q57 := (Tropic.Mag.weak _ _ _ _ _ _ q18 _ _ (Tropic.spot_intro q4 q15 1 q8 11 rfl rfl)
                                                                                                             (Classical.byContradiction q20) (Tropic.Step.cmp_link _ q29 _ _ q28 q9) q56 :); have q82 := (Tropic.Mag.plus _ _ _ _ q17 _
                                                                                                             (Tropic.Mag.plus _ _ _ _ q57 _ q81) :); have q83 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl) _ q82
                                                                                                             (@Tropic.checked q4 q15 _ 11 rfl rfl) :); have q84 := (Tropic.Mag.weak _ _ _ _ _ _ q59 _ _
                                                                                                             (Tropic.spot_intro q4 q15 1 q8 11 rfl rfl) (And.right (QS_cmp 510000000)) (Tropic.Step.cmp_z _ _ _ _ q11) q83 :);
                                                                                                             have q86 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q8 11 rfl rfl) _ _ q59 q11 q9 _ q84 q85 :);
                                                                                                             (Tropic.Mag.finish _ _ q86 :)
                                                                                                           exact Classical.byContradiction q87)⟩
  obtain ⟨g,n,a,q,w⟩ := arch h flat r 1 d.start (1/10000) (by push_cast; (set_option backward.isDefEq.respectTransparency false in
                                                                          have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                          let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                          let q4 := Tropic.Step.one q3
                                                                          let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
                                                                          let q7 := Q 5
                                                                          have q9 := fun (q6 : Tropic.Good q3 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q3 true true q7) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q7) (@And.left _ _
                                                                            (@Q_large _)) (Tropic.Step.of_zero q3 q7 true q6)
                                                                          have q10 := Tropic.Step.cmp_link q3 (Scale.v pebble) q7 q4 (@And.right _ _ (@QS_cmp _)) q9
                                                                          have q12 := fun (q1 : ¬Scale.Mod ledgerD 1) => have q11 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _
                                                                            (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q1 q10 _ (Tropic.Mag.zero q3 q5 (Scale.v ledgerD)) (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q11 :)
                                                                          exact Classical.byContradiction q12))
    (by cases d <;> simp only [Side.start] <;> (first
                                                | (set_option backward.isDefEq.respectTransparency false in
                                                   let q2 : (NSA.Obj.El (fixed ℝ)) := 1 / 10000
                                                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                   let q6 := Q 5
                                                   have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _))
                                                     (Tropic.Step.of_zero q5 q6 true q3)
                                                   let q9 := Tropic.Step.one q5
                                                   have q10 := Tropic.Step.cmp_link q5 (Scale.v pebble) q6 q9 (@And.right _ _ (@QS_cmp _)) q8
                                                   have q12 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q5 10000)
                                                   have q13 := Tropic.spot_intro q5 ({ base := 40003, env := Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.inv q5 10000) }) 2
                                                     (Tropic.Op.inv q5 10000) 40003 rfl rfl
                                                   have q14 := Tropic.spot_intro q5 ({ base := 40003, env := Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.inv q5 10000) }) 0 q9 40003 rfl rfl
                                                   have q15 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q13 _ _ q14 _ _ q12)
                                                   have q16 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q5 _ q2 _ (@Tropic.spot_intro q5 _ 1 q2 40003 rfl rfl) _ _ q13 1 1 (@Tropic.Op.scaleMul q5 q9 _ q2 1 1 (@Tropic.Op.divRow q5 q9 _)
                                                     (@Tropic.Op.oneRow q5)))
                                                   have q17 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzTimes _ _ _ q16 10000)
                                                   have q19 := Tropic.Op.scaleMul _ _ _ q2 _ _ (Tropic.Op.divRow q5 q9 10000) (Tropic.Op.oneRow q5)
                                                   have q20 := Tropic.Op.scalePos q5 q2 9999 0 (Tropic.Op.chain _ q2 _ 1 1 _ _ q19 q12)
                                                   have q22 := fun (q11 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 q9) => have q18 := (Tropic.Lin.plus q5 ({ base := 40003, env := Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q2)
                                                     fun h => Tropic.Op.inv q5 10000) }) true q2 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40003 2)) 10000) (Tropic.Pack.swap
                                                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40003 0)) 1)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40003 1)) 1)
                                                     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40003 2)) 1)))) 10000)) (Tropic.Lin.ofZero _ _ true q2 _ q17) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40003 0)))
                                                     (Tropic.Lin.ofSmall _ _ true _ true _ _ q14 q11) :); (Tropic.Lin.finish q5 ({ base := 40003, env := Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q2) fun h =>
                                                                                                             Tropic.Op.inv q5 10000) }) true q2 true (Tropic.Pack.spot (Nat.pow 40003 1)) (@Tropic.spot_intro q5 _ 1 q2 40003 rfl rfl)
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                             (Nat.pow 40003 2)) 10000) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40003 0)) 1)))) (Tropic.Pack.times
                                                                                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40003 1)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                             (Tropic.Pack.spot (Nat.pow 40003 2)) 1)))) 10000)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40003 0)))) q18 9999
                                                                                                             (@Tropic.checked q5 _ _ 40003 rfl rfl) q20 :)
                                                   have q23 := Tropic.spot_intro q5 ({ base := 40003, env := Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.inv q5 10000) }) 1 q2 40003 rfl rfl
                                                   have q25 := Tropic.checked q5 ({ base := 40003, env := Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.inv q5 10000) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 40003 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40003 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 40003 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 40003 1))))) 40003 rfl rfl
                                                   have q27 := fun (q1 : ¬Scale.Mod ledgerD q2) => have q24 := (Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ q14 (Classical.byContradiction q22) (Tropic.Step.cmp_z q5 (Scale.v ledgerD) q2 q9 q1)
                                                     (Tropic.Mag.twoMark q5 (Scale.v ledgerD)) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q23 q1 q10 _ q24 q25 :); (Tropic.Mag.finish _ _ q26 :)
                                                   exact Classical.byContradiction q27)
                                                | (set_option backward.isDefEq.respectTransparency false in
                                                   let q2 : (NSA.Obj.El (fixed ℝ)) := -2 / 10000
                                                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                   let q6 := Q 5
                                                   have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _))
                                                     (Tropic.Step.of_zero q5 q6 true q3)
                                                   let q9 := Tropic.Step.one q5
                                                   have q10 := Tropic.Step.cmp_link q5 (Scale.v pebble) q6 q9 (@And.right _ _ (@QS_cmp _)) q8
                                                   have q12 := Tropic.Op.flipMul _ _ _ _ (Tropic.Op.divRow q5 (-2) 10000)
                                                   have q13 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q5 10000)
                                                   have q14 := Tropic.spot_intro q5 ({ base := 20011, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => 2) (Tropic.fork q5 3 (fun h => -2)
                                                     fun h => Tropic.Step.zero q5)) }) 1 q2 20011 rfl rfl
                                                   have q15 := Tropic.spot_intro q5 ({ base := 20011, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => 2) (Tropic.fork q5 3 (fun h => -2)
                                                     fun h => Tropic.Step.zero q5)) }) 3 (-2) 20011 rfl rfl
                                                   have q16 := Tropic.Lin.rscale _ _ _ _ q14 _ _ q15 _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q12 q13)
                                                   have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 20011 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 2 _ 20011 rfl rfl) _ _
                                                     (@Tropic.spot_intro q5 _ 4 _ 20011 rfl rfl) (@Tropic.Op.negRow q5 _))) _ (Tropic.Lin.rzNeg _ _ _ q16)
                                                   have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q5 _ _ _ (@Tropic.spot_intro q5 _ 2 _ 20011 rfl rfl) q9 _ (@Tropic.spot_intro q5 _ 0 q9 20011 rfl rfl) 1 2
                                                     (@Tropic.Op.castRow q5 2)) _ q17
                                                   have q19 := Tropic.spot_intro q5 ({ base := 20011, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => 2) (Tropic.fork q5 3 (fun h => -2)
                                                     fun h => Tropic.Step.zero q5)) }) 4 (Tropic.Step.zero q5) 20011 rfl rfl
                                                   have q20 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q5)
                                                   have q21 := Tropic.spot_intro q5 ({ base := 20011, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => 2) (Tropic.fork q5 3 (fun h => -2)
                                                     fun h => Tropic.Step.zero q5)) }) 0 q9 20011 rfl rfl
                                                   have q28 := Tropic.checked q5 ({ base := 20011, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => 2) (Tropic.fork q5 3 (fun h => -2) fun h =>
                                                     Tropic.Step.zero q5)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 20011 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 20011 0)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 20011 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 20011 1))))) 20011 rfl rfl
                                                   have q30 := fun (q1 : ¬Scale.Mod ledgerD q2) => have q26 := (fun (q11 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 q9) => have q22 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
                                                     (Nat.pow 20011 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q21 q11) 2 :); have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 20011 4)))
                                                     (Tropic.Lin.ofGood _ _ false q2 true _ _ q19 q20) _ q22 :); have q24 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q2 _ q18) _ q23 :); (Tropic.Lin.finish q5
                                                     ({ base := 20011, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => 2) (Tropic.fork q5 3 (fun h => -2) fun h =>
                                                     Tropic.Step.zero q5)) }) false q2 true (Tropic.Pack.spot (Nat.pow 20011 1)) (@Tropic.spot_intro q5 _ 1 q2 20011 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 20011 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 20011 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 20011 3)) (Tropic.Pack.spot (Nat.pow 20011 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 20011 4))))) (Tropic.Pack.swap
                                                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 20011 1)) 10000) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 20011 3)) 1)))))) (Tropic.Pack.plus
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 20011 4))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 20011 0)) 2))) q24 9999 (@Tropic.checked q5 _ _ 20011 rfl rfl) (Tropic.Step.cmp_z q5
                                                     (Scale.v ledgerD) q2 q9 q1) :) :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ q21 (Classical.byContradiction q26) (Tropic.Step.cmp_z q5 (Scale.v ledgerD) q2 q9 q1)
                                                     (Tropic.Mag.twoMark q5 (Scale.v ledgerD)) :); have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ q14 q1 q10 _ q27 q28 :); (Tropic.Mag.finish _ _ q29 :)
                                                   exact Classical.byContradiction q30))) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9998)
                                                                                               let q3 : (NSA.Obj.El (fixed ℝ)) := 1 / 10000
                                                                                               have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                               let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                                               let q7 := Q 5
                                                                                               have q9 := fun (q4 : Tropic.Good q6 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6
                                                                                                 (Tropic.Step.zero q6) q7) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q7 true q4)
                                                                                               let q10 := Tropic.Step.one q6
                                                                                               have q11 := Tropic.Step.cmp_link q6 (Scale.v pebble) q7 q10 (@And.right _ _ (@QS_cmp _)) q9
                                                                                               have q13 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 10000)
                                                                                               have q14 := Tropic.spot_intro q6 ({ base := 40003, env := Tropic.fork q6 0 (fun h => q10) (Tropic.fork q6 1 (fun h => q3) fun h =>
                                                                                                 Tropic.Op.inv q6 10000) }) 2 (Tropic.Op.inv q6 10000) 40003 rfl rfl
                                                                                               have q15 := Tropic.spot_intro q6 ({ base := 40003, env := Tropic.fork q6 0 (fun h => q10) (Tropic.fork q6 1 (fun h => q3) fun h =>
                                                                                                 Tropic.Op.inv q6 10000) }) 0 q10 40003 rfl rfl
                                                                                               have q16 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q14 _ _ q15 _ _ q13)
                                                                                               have q17 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q6 _ q3 _ (@Tropic.spot_intro q6 _ 1 q3 40003 rfl rfl) _ _ q14 1 1
                                                                                                 (@Tropic.Op.scaleMul q6 q10 _ q3 1 1 (@Tropic.Op.divRow q6 q10 _) (@Tropic.Op.oneRow q6)))
                                                                                               have q18 := Tropic.Lin.rzPlus _ _ _ q16 _ (Tropic.Lin.rzTimes _ _ _ q17 10000)
                                                                                               have q20 := Tropic.Op.scaleMul _ _ _ q3 _ _ (Tropic.Op.divRow q6 q10 10000) (Tropic.Op.oneRow q6)
                                                                                               have q21 := Tropic.Op.scalePos q6 q3 9999 0 (Tropic.Op.chain _ q3 _ 1 1 _ _ q20 q13)
                                                                                               have q23 := fun (q12 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) q3 q10) => have q19 := (Tropic.Lin.plus q6
                                                                                                 ({ base := 40003, env := Tropic.fork q6 0 (fun h => q10) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Op.inv q6 10000) }) true q3
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40003 2)) 10000) (Tropic.Pack.swap
                                                                                                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40003 0)) 1)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                 (Tropic.Pack.spot (Nat.pow 40003 1)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40003 2)) 1)))) 10000))
                                                                                                 (Tropic.Lin.ofZero _ _ true q3 _ q18) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40003 0)))
                                                                                                 (Tropic.Lin.ofSmall _ _ true _ true _ _ q15 q12) :);
                                                                                                 (Tropic.Lin.finish q6 ({ base := 40003, env := Tropic.fork q6 0 (fun h => q10) (Tropic.fork q6 1 (fun h => q3) fun h =>
                                                                                                    Tropic.Op.inv q6 10000) }) true q3 true (Tropic.Pack.spot (Nat.pow 40003 1)) (@Tropic.spot_intro q6 _ 1 q3 40003 rfl rfl) (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40003 2)) 10000) (Tropic.Pack.swap
                                                                                                    (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40003 0)) 1)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                    (Tropic.Pack.spot (Nat.pow 40003 1)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40003 2)) 1)))) 10000))
                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40003 0)))) q19 9999 (@Tropic.checked q6 _ _ 40003 rfl rfl) q21 :)
                                                                                               have q24 := Tropic.spot_intro q6 ({ base := 40003, env := Tropic.fork q6 0 (fun h => q10) (Tropic.fork q6 1 (fun h => q3) fun h =>
                                                                                                 Tropic.Op.inv q6 10000) }) 1 q3 40003 rfl rfl
                                                                                               have q26 := Tropic.checked q6 ({ base := 40003, env := Tropic.fork q6 0 (fun h => q10) (Tropic.fork q6 1 (fun h => q3) fun h =>
                                                                                                 Tropic.Op.inv q6 10000) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 40003 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 40003 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 40003 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 40003 1))))) 40003 rfl rfl
                                                                                               have q28 := fun (q1 : ¬Scale.Mod wave q3) => have q25 := (Tropic.Mag.weak _ _ _ _ _ _ q24 _ _ q15 (Classical.byContradiction q23)
                                                                                                 (Tropic.Step.cmp_z q6 (Scale.v wave) q3 q10 q1) (Tropic.Mag.twoMark q6 (Scale.v wave)) :);
                                                                                                 have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ q24 q1 q11 _ q25 q26 :); (Tropic.Mag.finish _ _ q27 :)
                                                                                               exact Classical.byContradiction q28)) (by norm_num) (by 
                                                                                 (set_option backward.isDefEq.respectTransparency false in
                                                                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9998)
                                                                                  let q3 : (NSA.Obj.El (fixed ℝ)) := 1 / 10000
                                                                                  have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                  let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                                  let q8 := Tropic.Step.one q7
                                                                                  have q11 := Tropic.Op.scaleMul _ _ _ q3 _ _ (Tropic.Op.divRow q7 q8 10000) (Tropic.Op.oneRow q7)
                                                                                  have q12 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 10000)
                                                                                  have q14 := fun (q10 : Tropic.Good q7 false false q3) => Tropic.Op.scalePos q7 q3 9999 0 (Tropic.Op.chain _ q3 _ 1 1 _ _ q11 q12)
                                                                                    (Tropic.Step.of_zero q7 q3 true q10)
                                                                                  have q16 := Tropic.spot_intro q7 ({ base := 40003, env := Tropic.fork q7 0 (fun h => q3) (Tropic.fork q7 1 (fun h => q8) fun h => Tropic.Op.inv q7 10000) }) 2
                                                                                    (Tropic.Op.inv q7 10000) 40003 rfl rfl
                                                                                  have q17 := Tropic.spot_intro q7 ({ base := 40003, env := Tropic.fork q7 0 (fun h => q3) (Tropic.fork q7 1 (fun h => q8) fun h =>
                                                                                    Tropic.Op.inv q7 10000) }) 1 q8 40003 rfl rfl
                                                                                  have q18 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rscale q7 _ q3 _ (@Tropic.spot_intro q7 _ 0 q3 40003 rfl rfl) _ _ q16 1 1 q11) 10000
                                                                                  have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rscale _ _ _ _ q16 _ _ q17 _ _ q12) _ q18
                                                                                  have q20 := Tropic.spot_intro q7 ({ base := 40003, env := Tropic.fork q7 0 (fun h => q3) (Tropic.fork q7 1 (fun h => q8) fun h =>
                                                                                    Tropic.Op.inv q7 10000) }) 0 q3 40003 rfl rfl
                                                                                  have q24 := fun (q15 : ¬Tropic.Cmp q7 (Tropic.Step.two q7) q8 q3) => have q21 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                    (Nat.pow 40003 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q20 q15) 10000 :); have q22 := (Tropic.Lin.plus _ _ _ _ _
                                                                                    (Tropic.Lin.ofZero _ _ true q8 _ q19) _ q21 :); (Tropic.Lin.finish q7 ({ base := 40003, env := Tropic.fork q7 0 (fun h => q3) (Tropic.fork q7 1 (fun h =>
                                                                                                                                       q8) fun h => Tropic.Op.inv q7 10000) }) true q8 true (Tropic.Pack.spot (Nat.pow 40003 1))
                                                                                                                                       (@Tropic.spot_intro q7 _ 1 q8 40003 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 40003 2)) 10000) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                                                       (Tropic.Pack.spot (Nat.pow 40003 1)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                                                       (Tropic.Pack.spot (Nat.pow 40003 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                                                       (Nat.pow 40003 2)) 1))) 10000)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                       (Nat.pow 40003 0))) 10000)) q22 0 (@Tropic.checked q7 _ _ 40003 rfl rfl) (Tropic.Step.pos_one q7) :)
                                                                                  let q26 := Q 5
                                                                                  have q28 := fun (q25 : Tropic.Good q7 false false q26) => @Iff.mp (0 < q26) (¬Tropic.Good q7 true true q26) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q26)
                                                                                    (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q7 q26 true q25)
                                                                                  have q29 := Tropic.Step.cmp_link q7 (Scale.v pebble) q26 q8 (@And.right _ _ (@QS_cmp _)) q28
                                                                                  have q30 := Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ q20 (Classical.byContradiction q24) q29 (Tropic.Mag.twoMark q7 (Scale.v wave))
                                                                                  have q31 := Tropic.checked q7 ({ base := 40003, env := Tropic.fork q7 0 (fun h => q3) (Tropic.fork q7 1 (fun h => q8) fun h => Tropic.Op.inv q7 10000) })
                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 40003 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40003 0)))) (Tropic.Pack.plus
                                                                                    (Tropic.Pack.spot (Nat.pow 40003 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 40003 1))))) 40003 rfl rfl
                                                                                  have q33 := fun (q1 : ¬¬Scale.Tiny wave q3) => have q5 := (fun (q4 : ¬¬Grow (Scale.v wave) 1 q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q4) :);
                                                                                    have q9 := (@Iff.mp _ (¬Tropic.Cmp q7 (Scale.v wave) q8 q3) (@Iff.refl _) (Classical.byContradiction q5) :);
                                                                                    have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ q20 _ _ q17 q9 q14 _ q30 q31 :); (Tropic.Mag.finish _ _ q32 :)
                                                                                  exact Classical.byContradiction q33))
  have n' : d.label < g.n+1 := by cases d <;> simp [Side.label,n]
  obtain ⟨j,v⟩ : ∃ j : g.Row, hval j = d.label := by
    generalize d.label = u at n' ⊢
    (suffices qqq0 : ∀ (x29 : ℕ), ∀ (capture : ℕ), (@LT.lt ℕ _ x29 (@HAdd.hAdd ℕ ℕ ℕ _ capture (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) → @Exists (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ capture (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (fun j =>
       j.val = x29) from (by
        set_option backward.isDefEq.respectTransparency false in
        let qq8 := g.n + 1
        have qq37 := fun (qq1 : ShelfModel.Stage) => have qq35 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 u qq2) => have qq6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ u _ qq2
          (@Transfer.Prog.models_empty qq1) qq3 :); have qq33 := (fun (qq4 : ShelfModel.Sample → ℕ) (qq5 : Rep qq1 g.n qq4) => have qq7 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat g.n 1) _
          (@Transfer.Prog.models_push qq1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ _ _ qq4 (@Transfer.Prog.models_empty qq1) qq5) (@Transfer.tr_std qq1 ℕ _)) :); have qq9 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ qq8 _ (fun i => qq4 i + 1) qq6 qq7 :); have qq10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ qq9 :); have qq32 := (fun (qq11 : Reidx qq1) (qq12 : ∀ (i : ShelfModel.Sample), qq2 (qq11.run i) < qq4
          (qq11.run i) + 1) => have qq13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat g.n 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty qq11.stage) (@Rep.reidx qq1 _ _ g.n qq4 qq5 qq11)) (@Transfer.tr_std _ ℕ _)) :); have qq14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq8 _ (fun i => qq4 (qq11.run i) + 1)
          (@Transfer.Prog.models_empty qq11.stage) qq13 :); have qq15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq14 :); have qq27 := (fun (qq16 : NSA.Obj.El (Bins.Row g)) (qq17 : Reidx qq11.stage)
          (qq18 : (i : ShelfModel.Sample) → Fin (qq4 (qq11.run (qq17.run i)) + 1)) (qq19 : Rep qq17.stage qq16 qq18) => have qq20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.n _ (fun i => qq4 (qq11.run (qq17.run i)))
          (@Transfer.Prog.models_empty qq17.stage) (Rep.reidx (Rep.reidx qq5 qq11) qq17) :); have qq21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) qq20 (@Transfer.tr_std qq17.stage ℕ 1) :);
          have qq22 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat g.n 1) _ qq21 :); have qq23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq8 _ (fun i => qq4 (qq11.run (qq17.run i)) + 1)
          (@Transfer.Prog.models_empty qq17.stage) qq22 :); have qq24 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin qq8) _ qq16 _ qq18 qq23 qq19 :); have qq25 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hval._proof_1 qq8 qq16) _ qq24 :); (Transfer.tr_eq _ _ (hval qq16) _ _ _ qq25 (Rep.reidx (Rep.reidx qq3 qq11) qq17) :) :); have qq28 := (Transfer.tr_ex (Bins.Row g) _ (fun j => hval j = u) (fun i j => j.val = qq2
          (qq11.run i)) qq15 qq27 :); have qq30 := (fun (qq29 : ShelfModel.Sample) => qqq0 _ _ (qq12 qq29) :); (Transfer.doneBase qq11.stage _ (Transfer.finish _ _ qq28 qq30) :) :); (Transfer.dischargeProof _ _ _ n' _ qq10 qq32 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq35 :)
        exact Transfer.doneClose _ _ qq37); clear u n'; intro u capture n'); exact ⟨⟨u,n'⟩,rfl⟩
  have k : Pick d g j := ⟨n,a,q,v⟩
  have nn : 0 ≤ ravg (fun x => d.hit (X {i} x) (X s x)) := by
    (suffices qqq0 : ∀ (i_1 : NSA.Obj.El (Sea A)), 0 ≤ Side.hit d (X {i} i_1) (X s i_1) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qqi1
        have qq1 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
        have qq2 := @Scale.instSmallProdObj _ _ _ qq1 instSmallRootSheet
        have qq3 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
        have qq4 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qqi1) (@instAirOfSmallRoot _ qq3)
        have qq5 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ qq2 qq4)
        have qq6 := @instHFiniteProdObj _ _ (instHFiniteHFin chunks) (instHFiniteHFin height)
        have qq7 := @instHFiniteProdObj _ _ qq6 (instHFiniteHFin extent)
        have qq8 := @instAirOfSmallRoot _ (@instSmallRootOfLocTier _ qqi1)
        have qq9 := @instHFiniteOfTestable _ (@instTestableOfAir _ qq8)
        have qq10 := @instHFiniteArr _ _ qq9 (@instHFiniteFixedOfFinite _ Bool.instFinite)
        have qq11 := @instHFiniteArr _ _ qq7 qq10
        have qq12 := @tape_nonempty A Reed
        let qq13 := HDist.measure (HDist.unif (Sea A))
        have qq14 := @instDisplayRElRexpectOfNat _ G _ (@HMeasure.slim_of_testable _ qq13 qq5)
        have qq22 := fun (qq15 : Probe) (qq16 : NSA.Obj.El qq15.obj → NSA.Obj.El (Sea A)) (qq17 : Plot qq16) => have qq18 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) ({i}) qq15 :); have qq19 := (Plot.app
          (@Side.legal_hit G κ C V d qq15) (Plot.app (Plot.app (lx qq15) qq18) qq17) :); have qq20 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) s qq15 :); (Plot.app qq19 (Plot.app (Plot.app (lx qq15) qq20) qq17) :)
        have qq23 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => Side.hit d
          (X {i} i_1) (X s i_1)) qq22
        have qq24 := @HMeasure.slim_of_testable _ qq13 qq5
        have qq25 := @instModMassMeasure (Sea A) G (HDist.unif (Sea A))
        have qq26 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval qq13) (fun i_1 => Side.hit d (X {i} i_1) (X s i_1)) qq23
        have qq27 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq24 qq25 _ (@instSupportSupp (Sea A) qq13)
        have qq28 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ (@Display.probability _ _ _ _ _ _ qq14 0 rfl) qq26 True.intro qqq0)); intro; exact d.nn ..

  have b := rotor_mass h k ground s i
  refine ⟨_,inferInstance,inferInstance,rotor X s g j,by exact fun I => legal_rotor (fun I => lx I) I,fun _ => row_tight _ _ _ _,?_,?_,?_,?_⟩
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1
     have qq2 := @Scale.Small.testable _ _ (@Bins.instSmallShift G g)
     have qq3 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
     have qq4 := @Scale.instSmallProdObj _ _ _ qq3 instSmallRootSheet
     have qq5 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
     have qq6 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qqi1) (@instAirOfSmallRoot _ qq5)
     have qq7 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ qq4 qq6)
     have qq8 := @instHFiniteOfTestable _ (@inferInstance _ (@testable_prod _ _ qq2 qq7))
     have qq9 := @instNonemptyElProdObj _ _ (@Bins.instNonemptyElShift G g) (@tape_nonempty A Reed)
     have qq10 := @inferInstance _ qq9
     have qq11 := @instHFiniteProdObj _ _ (instHFiniteHFin chunks) (instHFiniteHFin height)
     have qq12 := @instHFiniteProdObj _ _ qq11 (instHFiniteHFin extent)
     have qq13 := @instAirOfSmallRoot _ (@instSmallRootOfLocTier _ qqi1)
     have qq14 := @instHFiniteOfTestable _ (@instTestableOfAir _ qq13)
     have qq15 := @instHFiniteArr _ _ qq14 (@instHFiniteFixedOfFinite _ Bool.instFinite)
     have qq16 := @instHFiniteArr _ _ qq12 qq15
     have qq17 := @tape_nonempty A Reed
     let qq18 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val (ravg fun x => Side.hit d (X {i} x) (X s x)))
     have qq19 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let qq20 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq19 }
     let qq21 := Tropic.Step.zero qq20
     let qq22 := Scale.R.val (ravg fun j_1 => wt (rotor X s g j j_1))
     have qq23 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have qq24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
     let qq25 := ex (X s) (X ∅) (1 / 1000000)
     let qq26 := Scale.R.val qq25
     let qq27 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G (10 ^ 10)) qq26
     let qq28 := Tropic.Op.sub qq20 qq22 qq27
     let qq29 := Tropic.Step.one qq20
     let qq30 := Scale.R.val (qq25 / m) ^ 2
     let qq31 : (Hy ℝ) := hnatCast (HFinset.card s) + 1
     let qq32 := @Tropic.Basis.mk qq20 (nat_lit 131) (@Tropic.fork qq20 (nat_lit 8) (Tropic.fork qq20 3 (Tropic.fork qq20 1 (Tropic.fork qq20 0 (fun h => qq18) fun h => Scale.R.val (ravg fun x => Side.hit d (X {i} x) (X s x)))
       (Tropic.fork qq20 2 (fun h => qq21) fun h => Tropic.Op.sub qq20 (Scale.R.val (ravg fun x => Side.hit d (X {i} x) (X s x))) qq22)) (Tropic.fork qq20 5 (Tropic.fork qq20 4 (fun h => qq22) fun h => qq28) (Tropic.fork qq20 6 (fun h =>
       qq27) (Tropic.fork qq20 7 (fun h => 10) fun h => qq29)))) (@Tropic.fork qq20 (nat_lit 12) (@Tropic.fork qq20 (nat_lit 10) (Tropic.fork qq20 9 (fun h => qq22 / Scale.R.val m) fun h => Tropic.Op.inv qq20 (Scale.R.val m))
       (@Tropic.fork qq20 (nat_lit 11) (fun (x63 : ℕ) => @HPow.hPow (NSA.Obj.El (fixed ℝ)) ℕ (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 10) 10) (fun h => qq26))) (Tropic.fork qq20 14 (Tropic.fork qq20 13 (fun h => qq26 / Scale.R.val m)
       fun h => qq30) (Tropic.fork qq20 15 (fun h => qq31) (Tropic.fork qq20 16 (fun h => qq31 ^ 3) fun h => hnatCast (HFinset.card s))))))
     have qq33 := Tropic.spot_intro qq20 qq32 1 (Scale.R.val (ravg fun x => Side.hit d (X {i} x) (X s x))) 131 rfl rfl
     have qq34 := Tropic.Op.subRow qq20 qq21 (Scale.R.val (ravg fun x => Side.hit d (X {i} x) (X s x)))
     have qq35 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq20 qq32 0 qq18 131 rfl rfl) _ _ qq33 _ _ (Tropic.spot_intro qq20 qq32 2 qq21 131 rfl rfl) qq34
     have qq36 := Tropic.Lin.ofZero _ _ true qq18 _ (Tropic.Lin.rzNeg _ _ _ qq35)
     have qq37 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) qq21)
     have qq38 := Tropic.Lin.ofGood _ _ _ qq18 _ _ _ (Tropic.spot_intro qq20 qq32 2 qq21 131 rfl rfl) qq37
     have qq39 := @Iff.mp _ (Tropic.Good qq20 true false (Scale.R.val (ravg fun x => Side.hit d (X {i} x) (X s x)))) (@RTrop.le G _ _) nn
     have qq40 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 2))) qq38 (Tropic.Pack.spot (Nat.pow 131 1)) (Tropic.Lin.ofGood _ _ _ qq18 _ _ _ qq33 qq39)
     have qq42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq20 qq32 _ _ (@Tropic.spot_intro qq20 qq32 3 _ 131 rfl rfl) qq22 _ (@Tropic.spot_intro qq20 qq32 4 qq22 131 rfl rfl) _ _ qq33 (@Tropic.Op.subRow qq20 _ qq22)) _
       (@Tropic.Lin.rzPlus qq20 qq32 _ (@Tropic.Lin.radd qq20 qq32 qq28 _ (Tropic.spot_intro qq20 qq32 5 qq28 131 rfl rfl) qq27 _ (@Tropic.spot_intro qq20 qq32 6 qq27 131 rfl rfl) qq22 _ (@Tropic.spot_intro qq20 qq32 4 qq22 131 rfl rfl)
       (@Tropic.Op.subRow qq20 qq22 qq27)) _ qq35)
     have qq43 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) qq21)
     have qq44 := Tropic.Lin.ofGood _ _ _ qq28 _ _ _ (Tropic.spot_intro qq20 qq32 2 qq21 131 rfl rfl) qq43
     have qq45 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq28 _ qq42) (Tropic.Pack.spot (Nat.pow 131 2)) qq44
     have qq46 := Tropic.spot_intro qq20 qq32 3 (Tropic.Op.sub qq20 (Scale.R.val (ravg fun x => Side.hit d (X {i} x) (X s x))) qq22) 131 rfl rfl
     have qq47 := @Iff.mp _ (Tropic.Good qq20 true true (Tropic.Op.sub qq20 (Scale.R.val (ravg fun x => Side.hit d (X {i} x) (X s x))) qq22)) (@Tropic.Op.leSub qq20 _ qq22) (@Iff.mp _ _ (@RTrop.le G _ _) (@And.left _ _ b))
     let qq50 := Tropic.Step.two qq20
     let qq52 := Q 5
     have qq54 := fun (qq51 : Tropic.Good qq20 false false qq52) => @Iff.mp (0 < qq52) (¬Tropic.Good qq20 true true qq52) (Tropic.Op.ltNot qq20 qq21 qq52) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero qq20 qq52 true qq51)
     let qq55 := Scale.v pebble
     have qq56 := Tropic.Step.cmp_link qq20 qq55 qq52 qq29 (@And.right _ _ (@QS_cmp _)) qq54
     have qq57 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq20 qq32 8 qq29 131 rfl rfl)
     have qq58 := Tropic.Mag.ofUnit _ _ qq55 _ (Tropic.Mag.negUnit _ _ _ qq57)
     have qq62 := Tropic.spot_intro qq20 qq32 11 (@HPow.hPow (NSA.Obj.El (fixed ℝ)) ℕ (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 10) 10) 131 rfl rfl
     have qq65 := fun (qq63 : Tropic.Good qq20 false false 10) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow qq20 10) (Tropic.Step.of_zero _ _ true qq63)
     have qq66 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro qq20 qq32 7 10 131 rfl rfl) _ _ qq62 _ rfl qq65
     have qq67 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ qq55 _ qq66) 2
     have qq73 := Tropic.spot_intro qq20 qq32 10 (Tropic.Op.inv qq20 (Scale.R.val m)) 131 rfl rfl
     have qq78 := Iff.mp (@RTrop.lt G 0 m) (@Surf.pos _ _ _ _ _ qqi1 _ _ _ _ h)
     have qq80 := fun (qq77 : Tropic.Good qq20 false false (Tropic.Op.inv qq20 (Scale.R.val m))) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val m)) (¬Tropic.Good qq20 true true (Scale.R.val m))
       (Tropic.Op.ltNot qq20 qq21 (Scale.R.val m)) qq78 (@Iff.mp _ _ (@Tropic.Step.inv_good qq20 _ _ rfl _ _) (@Tropic.Step.of_zero qq20 _ _ qq77))
     have qq98 := Tropic.spot_intro qq20 qq32 17 (hnatCast (HFinset.card s)) 131 rfl rfl
     have qq105 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow qq20 10)
     have qq107 := fun (qq101 : ¬Tropic.Cmp qq20 qq50 10 qq29) => have qq102 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq20 qq32 8 qq29 131 rfl rfl) qq101 :); have qq103 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 131 8))) qq102 10 :); have qq104 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq20 qq32 _ _ _ (@Tropic.Lin.rzNeg qq20 qq32 _ (@Tropic.Lin.rscale qq20 qq32 _ _
       (Tropic.spot_intro qq20 qq32 7 10 131 rfl rfl) qq29 _ (Tropic.spot_intro qq20 qq32 8 qq29 131 rfl rfl) 1 10 (Tropic.Op.castRow qq20 10)))) _ qq103 :);
       (Tropic.Lin.finish qq20 qq32 true 10 true (Tropic.Pack.spot (Nat.pow 131 7)) (Tropic.spot_intro qq20 qq32 7 10 131 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
          (Nat.pow 131 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 131 8)) 10)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 8))) 10)) qq104 0
          (@Tropic.checked qq20 qq32 _ 131 rfl rfl) qq105 :)
     have qq108 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq20 qq32 7 10 131 rfl rfl) _ _ (Tropic.spot_intro qq20 qq32 8 qq29 131 rfl rfl) (Classical.byContradiction qq107) qq65 (Tropic.Mag.twoMark qq20 qq55)
     have qq150 := fun (qq1 : ¬Mild pebble m (ravg fun j_1 => wt (rotor X s g j j_1))) => have qq59 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit qq20 qq32 qq55 _ (@Tropic.Mag.ofMul qq20 qq32 qq22 _
       (Tropic.spot_intro qq20 qq32 4 qq22 131 rfl rfl) _ _ (@Tropic.spot_intro qq20 qq32 10 _ 131 rfl rfl) _ _ (@Tropic.spot_intro qq20 qq32 9 _ 131 rfl rfl) (@Tropic.Op.divRow qq20 qq22 _) (@Tropic.Step.cmp_z qq20 qq55 _ qq29 qq1))) 2 :);
       have qq60 := (Tropic.Mag.plus _ _ _ _ qq59 _ (@Tropic.Mag.strong qq20 qq32 qq55 qq55 qq29 _ (Tropic.spot_intro qq20 qq32 8 qq29 131 rfl rfl) _ _ (@Tropic.spot_intro qq20 qq32 9 _ 131 rfl rfl) qq1 qq56) :);
       have qq61 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq58 21) _ qq60 :); have qq70 := (fun (qq68 : Tropic.Good qq20 false false qq22) => Tropic.Step.cmp_z qq20 qq55 (qq22 / Scale.R.val m) qq29 qq1
       (@Tropic.Step.prod_left qq20 qq22 _ _ (@Tropic.Op.divRow qq20 qq22 _) qq68) :); have qq126 := (fun (qq49 : Tropic.Cmp qq20 qq50 qq22 qq27) => have qq71 := (Tropic.Mag.ofMul _ _ _ _ qq62 _ _
       (Tropic.spot_intro qq20 qq32 12 qq26 131 rfl rfl) _ _ (Tropic.spot_intro qq20 qq32 6 qq27 131 rfl rfl) rfl (Tropic.Step.cmp_link _ _ _ _ qq49 qq70) :); have qq72 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ qq55 _ qq71) 2 :);
       have qq76 := (fun (qq74 : Tropic.Good qq20 false false qq26) => have qq75 := (Tropic.Step.prod_right qq20 (@HPow.hPow (NSA.Obj.El (fixed ℝ)) ℕ (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 10) 10) qq26 qq27 rfl qq74 :);
       (Tropic.Step.cmp_link _ _ _ _ qq49 qq70 qq75 :) :); have qq81 := (Tropic.Step.prod_nz qq20 qq26 (Tropic.Op.inv qq20 (Scale.R.val m)) (qq26 / Scale.R.val m) (Tropic.Op.divRow qq20 qq26 (Scale.R.val m)) qq76 qq80 :);
       have qq82 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq20 qq32 12 qq26 131 rfl rfl) _ _ qq73 _ _ (@Tropic.spot_intro qq20 qq32 13 _ 131 rfl rfl) (Tropic.Op.divRow qq20 qq26 (Scale.R.val m)) qq81 :);
       have qq83 := (Tropic.Mag.ofUnit _ _ qq55 _ (Tropic.Mag.negUnit _ _ _ qq82) :); have qq84 := (Tropic.Mag.plus _ _ _ _ qq72 _ (Tropic.Mag.times _ _ _ _ qq83 2) :); have qq85 := (Tropic.Mag.plus _ _ _ _ qq61 _
       (Tropic.Mag.plus _ _ _ _ qq67 _ qq84) :); have qq86 := (Tropic.Mag.ofUnit _ _ qq55 _ (@Tropic.Mag.negUnit qq20 qq32 _ (@Tropic.Mag.ofPow qq20 qq32 _ _ (@Tropic.spot_intro qq20 qq32 13 _ 131 rfl rfl) qq30 _
       (@Tropic.spot_intro qq20 qq32 14 qq30 131 rfl rfl) 2 rfl qq81)) :); have qq91 := (fun (qq88 : Tropic.Good qq20 false false qq30) => have qq89 := (@Iff.mp (Tropic.Good qq20 false false qq30) (Tropic.Good qq20 false false
       (qq26 / Scale.R.val m)) (@Tropic.Step.pow_zero_link qq20 _ qq30 1 rfl) qq88 :); (Tropic.Step.prod_nz qq20 qq26 (Tropic.Op.inv qq20 (Scale.R.val m)) (qq26 / Scale.R.val m) (Tropic.Op.divRow qq20 qq26
       (Scale.R.val m)) qq76 qq80 qq89 :) :); have qq93 := (fun (qq87 : Tropic.Good qq20 false false qq31) => Tropic.Step.cmp_link qq20 qq55 qq30 (qq31 ^ 3 :) (@Surf.escape _ _ _ _ _ qqi1 _ _ _ _ h s) qq91 (@Iff.mpr _ _
       (@Tropic.Step.pow_zero_link qq20 qq31 _ 2 rfl) qq87) :); have qq94 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro qq20 qq32 15 qq31 131 rfl rfl) _ _ (@Tropic.spot_intro qq20 qq32 16 _ 131 rfl rfl) _ rfl qq93 :);
       have qq95 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq20 qq32 14 qq30 131 rfl rfl) _ _ (@Tropic.spot_intro qq20 qq32 16 _ 131 rfl rfl) (@Surf.escape _ _ _ _ _ qqi1 _ _ _ _ h s) qq91 (Tropic.Mag.rootMark qq20 qq55) :);
       have qq96 := (Tropic.Mag.ofUnit _ _ qq55 _ qq94 :); have qq97 := (Tropic.Mag.plus _ _ _ _ qq86 _ (Tropic.Mag.plus _ _ _ _ qq96 _ qq95) :); have qq113 := (fun (qq100 : Tropic.Cmp qq20 qq50 qq31 qq29) =>
       have qq109 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq108 20) _ (@Tropic.Mag.times qq20 qq32 qq55 _ (@Tropic.Mag.weak qq20 qq32 qq55 qq50 qq31 _ (Tropic.spot_intro qq20 qq32 15 qq31 131 rfl rfl) qq29 _
       (Tropic.spot_intro qq20 qq32 8 qq29 131 rfl rfl) qq100 qq93 (Tropic.Mag.twoMark qq20 qq55)) 3) :); have qq110 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times qq20 qq32 qq55 _ (@Tropic.Mag.weak qq20 qq32 qq55 qq50 qq22 _
       (Tropic.spot_intro qq20 qq32 4 qq22 131 rfl rfl) qq27 _ (Tropic.spot_intro qq20 qq32 6 qq27 131 rfl rfl) qq49 qq70 (@Tropic.Mag.twoMark qq20 qq55)) 2) _ qq109 :); have qq111 := (Tropic.Mag.plus _ _ _ _ qq85 _
       (Tropic.Mag.plus _ _ _ _ qq97 _ qq110) :); have qq112 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq20 qq32 8 qq29 131 rfl rfl) _ _ (@Tropic.spot_intro qq20 qq32 9 _ 131 rfl rfl) qq1 qq56 _ qq111
       (@Tropic.checked qq20 qq32 _ 131 rfl rfl) :); (Tropic.Mag.finish _ _ qq112 :) :); have qq114 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq20 qq32 8 qq29 131 rfl rfl) qq113 :); have qq119 := (fun
       (qq99 : ¬Tropic.Cmp qq20 qq50 qq31 (hnatCast (HFinset.card s))) => have qq115 := (Tropic.Lin.ofSmall _ _ false _ false _ _ qq98 qq99 :); have qq116 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 131 8)) qq114
       (Tropic.Pack.spot (Nat.pow 131 17)) qq115 :); have qq117 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq20 qq32 _ qq31 _ (@Tropic.Lin.rzNeg qq20 qq32 _ (@Tropic.Lin.radd qq20 qq32 _ _ qq98 qq29 _
       (Tropic.spot_intro qq20 qq32 8 qq29 131 rfl rfl) qq31 _ (Tropic.spot_intro qq20 qq32 15 qq31 131 rfl rfl) rfl))) _ qq116 :); (Tropic.Lin.finish qq20 qq32 false qq31 false (Tropic.Pack.spot (Nat.pow 131 15))
       (Tropic.spot_intro qq20 qq32 15 qq31 131 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 17)) (Tropic.Pack.spot (Nat.pow 131 8))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 131 15))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 8)) (Tropic.Pack.spot (Nat.pow 131 17)))) qq117 0 (@Tropic.checked qq20 qq32 _ 131 rfl rfl) qq93 :) :); have qq120 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction qq119) qq93 :); have qq121 := (Tropic.Mag.weak _ _ _ _ _ _ qq98 _ _ (Tropic.spot_intro qq20 qq32 8 qq29 131 rfl rfl) card qq120 (Tropic.Mag.rootMark qq20 qq55) :); have qq122 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.times _ _ _ _ qq121 3) _ (@Tropic.Mag.times qq20 qq32 qq55 _ (@Tropic.Mag.weak qq20 qq32 qq55 qq50 qq22 _ (Tropic.spot_intro qq20 qq32 4 qq22 131 rfl rfl) qq27 _ (Tropic.spot_intro qq20 qq32 6 qq27 131 rfl rfl) qq49 qq70
       (Tropic.Mag.twoMark qq20 qq55)) 2) :); have qq123 := (Tropic.Mag.plus _ _ _ _ qq122 _ (@Tropic.Mag.plus qq20 qq32 qq55 _ (Tropic.Mag.times _ _ _ _ qq108 20) _ (@Tropic.Mag.times qq20 qq32 qq55 _
       (@Tropic.Mag.weak qq20 qq32 qq55 qq50 qq31 _ (Tropic.spot_intro qq20 qq32 15 qq31 131 rfl rfl) _ _ qq98 (Classical.byContradiction qq119) qq93 (Tropic.Mag.twoMark qq20 qq55)) 3)) :); have qq124 := (Tropic.Mag.plus _ _ _ _ qq85 _
       (Tropic.Mag.plus _ _ _ _ qq97 _ qq123) :); have qq125 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq20 qq32 8 qq29 131 rfl rfl) _ _ (@Tropic.spot_intro qq20 qq32 9 _ 131 rfl rfl) qq1 qq56 _ qq124
       (@Tropic.checked qq20 qq32 _ 131 rfl rfl) :); (Tropic.Mag.finish _ _ qq125 :) :); have qq128 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq20 qq32 6 qq27 131 rfl rfl) qq126 :); have qq133 := (fun
       (qq127 : ¬Tropic.Cmp qq20 qq50 qq22 qq28) => have qq129 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq20 qq32 5 qq28 131 rfl rfl) qq127 :); have qq130 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 131 6))) qq128 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 5))) qq129 :); have qq131 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq20 qq32 _ qq22 _ (@Tropic.Lin.radd qq20 qq32 qq28 _
       (Tropic.spot_intro qq20 qq32 5 qq28 131 rfl rfl) qq27 _ (Tropic.spot_intro qq20 qq32 6 qq27 131 rfl rfl) qq22 _ (Tropic.spot_intro qq20 qq32 4 qq22 131 rfl rfl) (@Tropic.Op.subRow qq20 qq22 qq27))) _ qq130 :);
       (Tropic.Lin.finish qq20 qq32 false qq22 true (Tropic.Pack.spot (Nat.pow 131 4)) (Tropic.spot_intro qq20 qq32 4 qq22 131 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 5))
       (Tropic.Pack.spot (Nat.pow 131 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 5))))) qq131 0
       (@Tropic.checked qq20 qq32 _ 131 rfl rfl) qq70 :) :); have qq134 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq133) qq70 :); have qq137 := (fun (qq48 : Tropic.Promo qq20 true qq28 qq27) =>
       have qq135 := (Tropic.Step.cmp_link _ qq50 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq48) qq134 :); have qq136 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq20 qq32 6 qq27 131 rfl rfl) _ _
       (Tropic.spot_intro qq20 qq32 4 qq22 131 rfl rfl) qq126 qq135 _ (@Tropic.Mag.plus qq20 qq32 qq50 _ (@Tropic.Mag.weak qq20 qq32 qq50 qq50 qq22 _ (Tropic.spot_intro qq20 qq32 4 qq22 131 rfl rfl) qq28 _
       (Tropic.spot_intro qq20 qq32 5 qq28 131 rfl rfl) (Classical.byContradiction qq133) qq70 (@Tropic.Mag.rootMark qq20 qq50)) _ (@Tropic.Mag.weak qq20 qq32 qq50 qq50 qq28 _ (Tropic.spot_intro qq20 qq32 5 qq28 131 rfl rfl) qq27 _
       (Tropic.spot_intro qq20 qq32 6 qq27 131 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq48) qq134 (@Tropic.Mag.rootMark qq20 qq50))) (@Tropic.checked qq20 qq32 _ 131 rfl rfl) :); (Tropic.Mag.finish _ _ qq136 :) :);
       have qq138 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq20 qq32 6 qq27 131 rfl rfl) qq137 :); have qq145 := (fun (qq142 : Tropic.Good qq20 true false qq28) => have qq143 := (Tropic.Step.sign_zero _ _ qq142 (@Iff.mp _ _
       (@Tropic.Op.leSub qq20 qq22 qq27) (@Iff.mp _ _ (@RTrop.le G _ _) (@And.right _ _ b))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq133) qq70 qq143 :) :); have qq147 := (fun
       (qq41 : ¬Tropic.Promo qq20 true qq28 qq18) => have qq139 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq20 qq32 0 qq18 131 rfl rfl) qq41 :); have qq140 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 131 6))) qq138 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 0))) qq139 :); have qq141 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 3)))
       (Tropic.Lin.ofGood _ _ _ qq28 _ _ _ qq46 qq47) _ qq140 :); (Tropic.Lin.finish qq20 qq32 true qq28 false (Tropic.Pack.spot (Nat.pow 131 5)) (Tropic.spot_intro qq20 qq32 5 qq28 131 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 3)) (Tropic.Pack.spot (Nat.pow 131 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 131 5)) (Tropic.Pack.spot (Nat.pow 131 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 0)) (Tropic.Pack.spot (Nat.pow 131 1)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 2)))))) (Tropic.Pack.spot (Nat.pow 131 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 131 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 0)))))) (Tropic.Lin.plus _ _ _ _ _ qq45 _ qq141) 0 (@Tropic.checked qq20 qq32 _ 131 rfl rfl) qq145 :) :); have qq148 := (Tropic.Step.promo_sign _ _ _ _
       (Classical.byContradiction qq147) :); (Tropic.Lin.finish qq20 qq32 true qq18 true (Tropic.Pack.spot (Nat.pow 131 0)) (@Tropic.spot_intro _ _ 0 _ 131 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 131 0)) (Tropic.Pack.spot (Nat.pow 131 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 131 2))) (Tropic.Pack.spot (Nat.pow 131 1)))) (Tropic.Lin.plus _ _ _ _ _ qq36 _ qq40) 0 (@Tropic.checked qq20 qq32 _ 131 rfl rfl) qq148 :)
     exact Classical.byContradiction qq150)
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1
     have qq2 := @Scale.Small.testable _ _ (@Bins.instSmallShift G g)
     have qq3 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
     have qq4 := @Scale.instSmallProdObj _ _ _ qq3 instSmallRootSheet
     have qq5 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
     have qq6 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qqi1) (@instAirOfSmallRoot _ qq5)
     have qq7 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ qq4 qq6)
     have qq8 := @instHFiniteOfTestable _ (@inferInstance _ (@testable_prod _ _ qq2 qq7))
     have qq9 := @instNonemptyElProdObj _ _ (@Bins.instNonemptyElShift G g) (@tape_nonempty A Reed)
     have qq10 := @inferInstance _ qq9
     let qq11 := ravg fun j_1 => wt (rotor X s g j j_1)
     let qq13 := Scale.v pebble
     have qq15 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let qq16 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq15 }
     let qq17 := Tropic.Step.one qq16
     let qq18 := Scale.R.val qq11
     let qq19 := qq18 / Scale.R.val m
     have qq22 := @instHFiniteProdObj _ _ (instHFiniteHFin chunks) (instHFiniteHFin height)
     have qq23 := @instHFiniteProdObj _ _ qq22 (instHFiniteHFin extent)
     have qq24 := @instAirOfSmallRoot _ (@instSmallRootOfLocTier _ qqi1)
     have qq25 := @instHFiniteOfTestable _ (@instTestableOfAir _ qq24)
     have qq26 := @instHFiniteArr _ _ qq25 (@instHFiniteFixedOfFinite _ Bool.instFinite)
     have qq27 := @instHFiniteArr _ _ qq23 qq26
     have qq28 := @tape_nonempty A Reed
     let qq29 := ravg fun x => Side.hit d (X {i} x) (X s x)
     let qq30 := Scale.R.val qq29
     let qq31 := Tropic.Op.inv qq16 (Scale.R.val m)
     let qq32 := qq30 / Scale.R.val m
     have qq33 := Tropic.spot_intro qq16 ({ base := 13, env := Tropic.fork qq16 2 (Tropic.fork qq16 0 (fun h => qq19) (Tropic.fork qq16 1 (fun h => qq17) fun h => qq18)) (Tropic.fork qq16 4 (Tropic.fork qq16 3 (fun h => qq31) fun h => qq30)
       (Tropic.fork qq16 5 (fun h => qq32) fun h => Tropic.Op.sub qq16 qq30 qq18)) }) 6 (Tropic.Op.sub qq16 qq30 qq18) 13 rfl rfl
     have qq34 := @Iff.mp _ (Tropic.Good qq16 true true (Tropic.Op.sub qq16 qq30 qq18)) (Tropic.Op.leSub qq16 qq30 qq18) (@Iff.mp _ _ (@RTrop.le G qq29 _) (@And.left _ _ b))
     have qq40 := fun (qq38 : ¬Tropic.Cmp qq16 qq13 qq17 qq32) => @Iff.mp _ (¬¬Grow qq13 1 (Scale.R.val (qq29 / m))) (@Iff.refl _) nd (@Iff.mpr _ _ (@Iff.refl _) qq38)
     let qq42 := Q 5
     let qq43 := Tropic.Step.zero qq16
     have qq45 := fun (qq41 : Tropic.Good qq16 false false qq42) => @Iff.mp (0 < qq42) (¬Tropic.Good qq16 true true qq42) (Tropic.Op.ltNot qq16 qq43 qq42) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero qq16 qq42 true qq41)
     have qq46 := Tropic.Step.cmp_link qq16 qq13 qq42 qq17 (@And.right _ _ (@QS_cmp _)) qq45
     have qq48 := Iff.mp (@RTrop.lt G 0 m) (@Surf.pos _ _ _ _ _ qqi1 _ _ _ _ h)
     have qq50 := fun (qq47 : ¬Tropic.Good qq16 true false qq31) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val m)) (¬Tropic.Good qq16 true true (Scale.R.val m)) (Tropic.Op.ltNot qq16 qq43 (Scale.R.val m)) qq48
       (@Iff.mp _ _ (@Tropic.Step.inv_good qq16 _ qq31 rfl _ _) (@Tropic.Step.sign_cover qq16 qq31 qq47))
     have qq51 := Tropic.Step.prod_sign qq16 qq30 qq31 qq32 (Tropic.Op.divRow qq16 qq30 (Scale.R.val m)) false false (@Iff.mp _ _ (@RTrop.le G _ qq29) nn) (Classical.byContradiction qq50)
     have qq54 := fun (qq37 : Tropic.Good qq16 true true qq30) => have qq52 := (Tropic.Step.prod_sign qq16 qq30 qq31 qq32 (Tropic.Op.divRow qq16 qq30 (Scale.R.val m)) true false qq37 (Classical.byContradiction qq50) :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq40) qq46 (Tropic.Step.sign_zero _ _ qq51 qq52) :)
     have qq56 := fun (qq21 : ¬Tropic.Promo qq16 true qq30 qq18) => have qq35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (@Tropic.Lin.ofNotPromo qq16 _ qq30 _ qq18 _
       (@Tropic.spot_intro qq16 _ 2 qq18 13 rfl rfl) qq21) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Lin.ofGood _ _ _ qq30 _ _ _ qq33 qq34) :); have qq36 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq16 _ _ qq30 _
       (@Tropic.Lin.radd qq16 _ _ _ (@Tropic.spot_intro qq16 _ 6 _ 13 rfl rfl) qq18 _ (@Tropic.spot_intro qq16 _ 2 qq18 13 rfl rfl) qq30 _ (@Tropic.spot_intro qq16 _ 4 qq30 13 rfl rfl) (@Tropic.Op.subRow qq16 qq30 qq18))) _ qq35 :);
       (Tropic.Lin.finish qq16 ({ base := 13, env := Tropic.fork qq16 2 (Tropic.fork qq16 0 (fun h => qq19) (Tropic.fork qq16 1 (fun h => qq17) fun h => qq18)) (Tropic.fork qq16 4 (Tropic.fork qq16 3 (fun h => qq31) fun h => qq30)
          (Tropic.fork qq16 5 (fun h => qq32) fun h => Tropic.Op.sub qq16 qq30 qq18)) }) true qq30 true (Tropic.Pack.spot (Nat.pow 13 4)) (@Tropic.spot_intro qq16 _ 4 qq30 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 13 6))))) qq36 0 (@Tropic.checked qq16 _ _ 13 rfl rfl) qq54 :)
     have qq57 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq56)
     have qq61 := fun (qq58 : Tropic.Good qq16 false false qq30) => have qq59 := (Tropic.Step.prod_left qq16 qq30 qq31 qq32 (Tropic.Op.divRow qq16 qq30 (Scale.R.val m)) qq58 :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq40) qq46 qq59 :)
     have qq62 := Tropic.Step.cmp_link _ (Tropic.Step.two qq16) _ _ qq57 qq61
     have qq66 := fun (qq63 : Tropic.Good qq16 false false qq31) => have qq64 := (Tropic.Step.prod_right _ qq30 _ qq32 (Tropic.Op.divRow qq16 qq30 (Scale.R.val m)) qq63 :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq40) qq46 qq64 :)
     have qq67 := Tropic.Step.prod_nz _ qq18 _ qq19 (Tropic.Op.divRow qq16 qq18 (Scale.R.val m)) qq62 qq66
     have qq68 := Tropic.spot_intro qq16 ({ base := 13, env := Tropic.fork qq16 2 (Tropic.fork qq16 0 (fun h => qq19) (Tropic.fork qq16 1 (fun h => qq17) fun h => qq18)) (Tropic.fork qq16 4 (Tropic.fork qq16 3 (fun h => qq31) fun h => qq30)
       (Tropic.fork qq16 5 (fun h => qq32) fun h => Tropic.Op.sub qq16 qq30 qq18)) }) 2 qq18 13 rfl rfl
     have qq69 := Tropic.spot_intro qq16 ({ base := 13, env := Tropic.fork qq16 2 (Tropic.fork qq16 0 (fun h => qq19) (Tropic.fork qq16 1 (fun h => qq17) fun h => qq18)) (Tropic.fork qq16 4 (Tropic.fork qq16 3 (fun h => qq31) fun h => qq30)
       (Tropic.fork qq16 5 (fun h => qq32) fun h => Tropic.Op.sub qq16 qq30 qq18)) }) 3 qq31 13 rfl rfl
     have qq70 := Tropic.spot_intro qq16 ({ base := 13, env := Tropic.fork qq16 2 (Tropic.fork qq16 0 (fun h => qq19) (Tropic.fork qq16 1 (fun h => qq17) fun h => qq18)) (Tropic.fork qq16 4 (Tropic.fork qq16 3 (fun h => qq31) fun h => qq30)
       (Tropic.fork qq16 5 (fun h => qq32) fun h => Tropic.Op.sub qq16 qq30 qq18)) }) 0 qq19 13 rfl rfl
     have qq71 := Tropic.Mag.ofMul _ _ _ _ qq68 _ _ qq69 _ _ qq70 (Tropic.Op.divRow qq16 qq18 (Scale.R.val m)) qq67
     have qq72 := Tropic.Mag.ofUnit _ _ qq13 _ (Tropic.Mag.negUnit _ _ _ qq71)
     have qq73 := Tropic.Mag.plus _ _ _ _ qq72 _ (@Tropic.Mag.ofUnit qq16 _ qq13 _ (@Tropic.Mag.ofMul qq16 _ qq30 _ (@Tropic.spot_intro qq16 _ 4 qq30 13 rfl rfl) qq31 _ qq69 qq32 _ (@Tropic.spot_intro qq16 _ 5 qq32 13 rfl rfl)
       (Tropic.Op.divRow qq16 qq30 (Scale.R.val m)) (@Tropic.Step.cmp_link qq16 qq13 qq17 qq32 (Classical.byContradiction qq40) qq46)))
     have qq74 := Tropic.Mag.plus _ _ _ _ qq73 _ (@Tropic.Mag.plus qq16 _ qq13 _ (@Tropic.Mag.weak qq16 _ qq13 qq13 qq17 _ (@Tropic.spot_intro qq16 _ 1 qq17 13 rfl rfl) qq32 _ (@Tropic.spot_intro qq16 _ 5 qq32 13 rfl rfl)
       (Classical.byContradiction qq40) qq46 (@Tropic.Mag.rootMark qq16 qq13)) _ (@Tropic.Mag.weak qq16 _ qq13 _ qq30 _ (@Tropic.spot_intro qq16 _ 4 qq30 13 rfl rfl) qq18 _ qq68 qq57 qq61 (@Tropic.Mag.twoMark qq16 qq13)))
     have qq76 := fun (qq1 : ¬¬Small pebble m qq11) => have qq14 := (fun (qq12 : ¬¬Grow qq13 1 (Scale.R.val (qq11 / m))) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq12) :); have qq20 := (@Iff.mp _ (¬Tropic.Cmp qq16 qq13 qq17 qq19) (@Iff.refl _)
       (Classical.byContradiction qq14) :); have qq75 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) qq20 qq67 _ qq74 (@Tropic.checked qq16 _ _ 13 rfl rfl) :);
       (Tropic.Mag.finish _ _ qq75 :)
     exact Classical.byContradiction qq76)
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1
     have qq2 := @Scale.Small.testable _ _ (@Bins.instSmallShift G g)
     have qq3 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
     have qq4 := @Scale.instSmallProdObj _ _ _ qq3 instSmallRootSheet
     have qq5 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
     have qq6 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qqi1) (@instAirOfSmallRoot _ qq5)
     have qq7 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ qq4 qq6)
     have qq8 := @instHFiniteOfTestable _ (@inferInstance _ (@testable_prod _ _ qq2 qq7))
     have qq9 := @instNonemptyElProdObj _ _ (@Bins.instNonemptyElShift G g) (@tape_nonempty A Reed)
     have qq10 := @inferInstance _ qq9
     let qq11 := ravg fun j_1 => tick X i (rotor X s g j j_1)
     let qq13 := Scale.v pebble
     have qq15 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let qq16 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq15 }
     let qq17 := Tropic.Step.one qq16
     let qq18 := Scale.R.val qq11
     let qq19 := qq18 / Scale.R.val m
     have qq23 := @instHFiniteProdObj _ _ (instHFiniteHFin chunks) (instHFiniteHFin height)
     have qq24 := @instHFiniteProdObj _ _ qq23 (instHFiniteHFin extent)
     have qq25 := @instAirOfSmallRoot _ (@instSmallRootOfLocTier _ qqi1)
     have qq26 := @instHFiniteOfTestable _ (@instTestableOfAir _ qq25)
     have qq27 := @instHFiniteArr _ _ qq26 (@instHFiniteFixedOfFinite _ Bool.instFinite)
     have qq28 := @instHFiniteArr _ _ qq24 qq27
     have qq29 := @tape_nonempty A Reed
     let qq30 := ravg fun x => Side.hit d (X {i} x) (X s x)
     let qq31 := Scale.R.val qq30
     have qq32 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have qq33 := @instHFiniteProdObj _ _ (instHFiniteHFin g.k) qq28
     let qq34 := Tropic.Op.inv qq16 (Scale.R.val m)
     let qq35 := qq31 / Scale.R.val m
     let qq36 := @Tropic.Basis.mk qq16 (nat_lit 49) (@Tropic.fork qq16 (nat_lit 4) (Tropic.fork qq16 1 (Tropic.fork qq16 0 (fun h => qq19) fun h => qq17) (Tropic.fork qq16 2 (fun h => qq18) (Tropic.fork qq16 3 (fun h => qq34) fun h => 10)))
       (@Tropic.fork qq16 (nat_lit 6) (@Tropic.fork qq16 (nat_lit 5) (fun (x62 : ℕ) => @HPow.hPow (NSA.Obj.El (fixed ℝ)) ℕ (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 10) 8) (fun (x62 : ℕ) => @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
       (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G (10 ^ 8)) (Scale.R.val (ravg fun z => tick X i (rotor X s g j z))))) (@Tropic.fork qq16 (nat_lit 7) (fun h => qq31) (@Tropic.fork qq16 (nat_lit 8) (fun h => qq35) (fun (x62 : ℕ) =>
       @Tropic.Op.sub qq16 qq31 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G (10 ^ 8)) (Scale.R.val (ravg fun z => tick X i (rotor X s g j z)))))))))
     have qq37 := Tropic.spot_intro qq16 qq36 9 (@Tropic.Op.sub qq16 qq31 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G (10 ^ 8)) (Scale.R.val (ravg fun z => tick X i
       (rotor X s g j z)))) :) 49 rfl rfl
     have qq38 := @Iff.mp (qq31 ≤ Scale.R.val (10 ^ 8 * ravg fun z => tick X i (rotor X s g j z)) :) (@Tropic.Good qq16 true true (@Tropic.Op.sub qq16 qq31 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
       (@Scale.R.val G (10 ^ 8)) (Scale.R.val (ravg fun z => tick X i (rotor X s g j z))))) :) (@Tropic.Op.leSub qq16 qq31 _) (@Iff.mp _ _ (@RTrop.le G qq30 _) (@rotor_tick G κ C V A qqi1 X f m h g j d s k ground i off))
     have qq45 := fun (qq43 : ¬Tropic.Cmp qq16 qq13 qq17 qq35) => @Iff.mp _ (¬¬Grow qq13 1 (Scale.R.val (qq30 / m))) (@Iff.refl _) nd (@Iff.mpr _ _ (@Iff.refl _) qq43)
     let qq47 := Q 5
     let qq48 := Tropic.Step.zero qq16
     have qq50 := fun (qq46 : Tropic.Good qq16 false false qq47) => @Iff.mp (0 < qq47) (¬Tropic.Good qq16 true true qq47) (Tropic.Op.ltNot qq16 qq48 qq47) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero qq16 qq47 true qq46)
     have qq51 := Tropic.Step.cmp_link qq16 qq13 qq47 qq17 (@And.right _ _ (@QS_cmp _)) qq50
     have qq53 := Iff.mp (@RTrop.lt G 0 m) (@Surf.pos _ _ _ _ _ qqi1 _ _ _ _ h)
     have qq55 := fun (qq52 : ¬Tropic.Good qq16 true false qq34) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val m)) (¬Tropic.Good qq16 true true (Scale.R.val m)) (Tropic.Op.ltNot qq16 qq48 (Scale.R.val m)) qq53
       (@Iff.mp _ _ (@Tropic.Step.inv_good qq16 _ qq34 rfl _ _) (@Tropic.Step.sign_cover qq16 qq34 qq52))
     have qq56 := Tropic.Step.prod_sign qq16 qq31 qq34 qq35 (Tropic.Op.divRow qq16 qq31 (Scale.R.val m)) false false (@Iff.mp _ _ (@RTrop.le G _ qq30) nn) (Classical.byContradiction qq55)
     have qq59 := fun (qq42 : Tropic.Good qq16 true true qq31) => have qq57 := (Tropic.Step.prod_sign qq16 qq31 qq34 qq35 (Tropic.Op.divRow qq16 qq31 (Scale.R.val m)) true false qq42 (Classical.byContradiction qq55) :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq45) qq51 (Tropic.Step.sign_zero _ _ qq56 qq57) :)
     have qq61 := fun (qq22 : (@Not (@Tropic.Promo qq16 true qq31 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G (10 ^ 8)) (Scale.R.val (ravg fun z => tick X i (rotor X s g j z))))) :)) =>
       have qq39 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro qq16 qq36 6 _ 49 rfl rfl) qq22 :); have qq40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 6))) qq39 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 49 9))) (Tropic.Lin.ofGood _ _ _ qq31 _ _ _ qq37 qq38) :); have qq41 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq16 _ _ qq31 _ (@Tropic.Lin.radd qq16 _ _ _
       (@Tropic.spot_intro qq16 _ 9 _ 49 rfl rfl) _ _ (@Tropic.spot_intro qq16 _ 6 _ 49 rfl rfl) qq31 _ (@Tropic.spot_intro qq16 _ 7 qq31 49 rfl rfl) (@Tropic.Op.subRow qq16 qq31 _))) _ qq40 :);
       (Tropic.Lin.finish qq16 qq36 true qq31 true (Tropic.Pack.spot (Nat.pow 49 7)) (@Tropic.spot_intro qq16 _ 7 qq31 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 9)) (Tropic.Pack.spot
          (Nat.pow 49 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 9))))) qq41 0
          (@Tropic.checked qq16 qq36 _ 49 rfl rfl) qq59 :)
     have qq62 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq61)
     have qq66 := fun (qq63 : Tropic.Good qq16 false false qq31) => have qq64 := (Tropic.Step.prod_left qq16 qq31 qq34 qq35 (Tropic.Op.divRow qq16 qq31 (Scale.R.val m)) qq63 :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq45) qq51 qq64 :)
     let qq67 := Tropic.Step.two qq16
     have qq69 := fun (qq21 : Tropic.Good qq16 false false qq18) => Tropic.Step.cmp_link _ qq67 _ _ qq62 qq66 (@Tropic.Step.prod_right qq16 _ qq18 _ rfl qq21)
     have qq73 := fun (qq70 : Tropic.Good qq16 false false qq34) => have qq71 := (Tropic.Step.prod_right _ qq31 _ qq35 (Tropic.Op.divRow qq16 qq31 (Scale.R.val m)) qq70 :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq45) qq51 qq71 :)
     have qq74 := Tropic.Step.prod_nz qq16 qq18 qq34 qq19 (Tropic.Op.divRow qq16 qq18 (Scale.R.val m)) qq69 qq73
     have qq75 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq16 qq36 1 qq17 49 rfl rfl)
     have qq76 := Tropic.Mag.ofUnit _ _ qq13 _ (Tropic.Mag.negUnit _ _ _ qq75)
     have qq77 := Tropic.Mag.ofUnit _ _ qq13 _ (@Tropic.Mag.negUnit qq16 qq36 _ (@Tropic.Mag.ofMul qq16 qq36 qq18 _ (@Tropic.spot_intro qq16 qq36 2 qq18 49 rfl rfl) qq34 _ (@Tropic.spot_intro qq16 qq36 3 qq34 49 rfl rfl) qq19 _
       (@Tropic.spot_intro qq16 qq36 0 qq19 49 rfl rfl) (Tropic.Op.divRow qq16 qq18 (Scale.R.val m)) qq74))
     have qq78 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq76 8) _ qq77
     have qq79 := Tropic.spot_intro qq16 qq36 5 (@HPow.hPow (NSA.Obj.El (fixed ℝ)) ℕ (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 10) 8) 49 rfl rfl
     have qq82 := fun (qq80 : Tropic.Good qq16 false false 10) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow qq16 10) (Tropic.Step.of_zero _ _ true qq80)
     have qq83 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro qq16 qq36 4 10 49 rfl rfl) _ _ qq79 _ rfl qq82
     have qq84 := Tropic.Mag.ofUnit _ _ qq13 _ (@Tropic.Mag.ofMul qq16 qq36 _ _ qq79 qq18 _ (@Tropic.spot_intro qq16 qq36 2 qq18 49 rfl rfl) _ _ (@Tropic.spot_intro qq16 qq36 6 _ 49 rfl rfl) rfl
       (@Tropic.Step.cmp_link qq16 qq67 qq31 _ qq62 qq66))
     have qq85 := Tropic.Mag.ofUnit _ _ qq13 _ qq83
     have qq86 := Tropic.Mag.plus _ _ _ _ qq78 _ (Tropic.Mag.plus _ _ _ _ qq85 _ qq84)
     have qq87 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq16 qq36 1 qq17 49 rfl rfl) _ _ (Tropic.spot_intro qq16 qq36 8 qq35 49 rfl rfl) (Classical.byContradiction qq45) qq51 (Tropic.Mag.rootMark qq16 qq13)
     have qq88 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq16 qq36 qq13 _ (@Tropic.Mag.ofMul qq16 qq36 qq31 _ (@Tropic.spot_intro qq16 qq36 7 qq31 49 rfl rfl) qq34 _ (@Tropic.spot_intro qq16 qq36 3 qq34 49 rfl rfl) qq35 _
       (@Tropic.spot_intro qq16 qq36 8 qq35 49 rfl rfl) (Tropic.Op.divRow qq16 qq31 (Scale.R.val m)) (@Tropic.Step.cmp_link qq16 qq13 qq17 qq35 (Classical.byContradiction qq45) qq51))) _ qq87
     have qq93 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow qq16 10)
     have qq95 := fun (qq89 : ¬Tropic.Cmp qq16 qq67 10 qq17) => have qq90 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq16 qq36 1 qq17 49 rfl rfl) qq89 :); have qq91 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 49 1))) qq90 10 :); have qq92 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq16 qq36 _ _ _ (@Tropic.Lin.rzNeg qq16 qq36 _ (@Tropic.Lin.rscale qq16 qq36 _ _
       (Tropic.spot_intro qq16 qq36 4 10 49 rfl rfl) qq17 _ (Tropic.spot_intro qq16 qq36 1 qq17 49 rfl rfl) 1 10 (Tropic.Op.castRow qq16 10)))) _ qq91 :);
       (Tropic.Lin.finish qq16 qq36 true 10 true (Tropic.Pack.spot (Nat.pow 49 4)) (Tropic.spot_intro qq16 qq36 4 10 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 49 4)) 1)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 49 1)) 10)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1))) 10)) qq92 0 (@Tropic.checked qq16 qq36 _ 49 rfl rfl) qq93 :)
     have qq96 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq16 qq36 4 10 49 rfl rfl) _ _ (Tropic.spot_intro qq16 qq36 1 qq17 49 rfl rfl) (Classical.byContradiction qq95) qq82 (Tropic.Mag.twoMark qq16 qq13)
     have qq97 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak qq16 qq36 qq13 qq67 qq31 _ (@Tropic.spot_intro qq16 qq36 7 qq31 49 rfl rfl) _ _ (@Tropic.spot_intro qq16 qq36 6 _ 49 rfl rfl) qq62 qq66 (@Tropic.Mag.twoMark qq16 qq13)) _
       (Tropic.Mag.times _ _ _ _ qq96 8)
     have qq98 := Tropic.Mag.plus _ _ _ _ qq86 _ (Tropic.Mag.plus _ _ _ _ qq88 _ qq97)
     have qq100 := fun (qq1 : ¬¬Small pebble m qq11) => have qq14 := (fun (qq12 : ¬¬Grow qq13 1 (Scale.R.val (qq11 / m))) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq12) :); have qq20 := (@Iff.mp _ (¬Tropic.Cmp qq16 qq13 qq17 qq19) (@Iff.refl _)
       (Classical.byContradiction qq14) :); have qq99 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 49 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 49 rfl rfl) qq20 qq74 _ qq98 (@Tropic.checked qq16 qq36 _ 49 rfl rfl) :);
       (Tropic.Mag.finish _ _ qq99 :)
     exact Classical.byContradiction qq100)
  intro u v y z away
  have nb : 0 ≤ ravg (fun t => rock X u v y z (rotor X s g j t)) := by
    (suffices qqq0 : ∀ (i : NSA.Obj.El (ProdObj (Bins.Shift g) (Sea A))), 0 ≤ rock X u v y z (rotor X s g j i) from (by
        rename_i qqi1 _
        set_option backward.isDefEq.respectTransparency false in
        have qq1 := @Scale.Small.testable _ _ (@Bins.instSmallShift G g)
        have qq2 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
        have qq3 := @Scale.instSmallProdObj _ _ _ qq2 instSmallRootSheet
        have qq4 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
        have qq5 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qqi1) (@instAirOfSmallRoot _ qq4)
        have qq6 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ qq3 qq5)
        let qq7 := ProdObj (Bins.Shift g) (Sea A)
        have qq8 := @instHFiniteProdObj _ _ (instHFiniteHFin chunks) (instHFiniteHFin height)
        have qq9 := @instHFiniteProdObj _ _ qq8 (instHFiniteHFin extent)
        have qq10 := @instAirOfSmallRoot _ (@instSmallRootOfLocTier _ qqi1)
        have qq11 := @instHFiniteOfTestable _ (@instTestableOfAir _ qq10)
        have qq12 := @instHFiniteArr _ _ qq11 (@instHFiniteFixedOfFinite _ Bool.instFinite)
        have qq13 := @instHFiniteProdObj _ _ (instHFiniteHFin g.k) (@instHFiniteArr _ _ qq9 qq12)
        have qq14 := @instNonemptyElProdObj _ _ (@Bins.instNonemptyElShift G g) (@tape_nonempty A Reed)
        let qq15 := HDist.unif qq7
        have qq16 := @HMeasure.slim_of_testable _ (HDist.measure qq15) (@testable_prod _ _ qq1 qq6)
        have qq17 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ qq16) 0 rfl
        have qq30 := fun (qq18 : Probe) (qq19 : NSA.Obj.El qq18.obj → NSA.Obj.El qq7) (qq20 : Plot qq19) => have qq21 := (Plot.app (@legal_rock G κ C V _ qqi1 qq18) (lx qq18) :); have qq22 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (HFinset A)) u qq18 :); have qq23 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) v qq18 :); have qq24 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) y qq18 :); have qq25 := (Plot.app (Plot.app
          (Plot.app qq21 qq22) qq23) qq24 :); have qq26 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) z qq18 :); have qq28 := (@legal_rotor _ _ _ _ _ _ s g j (fun (qq27 : Probe) => lx qq27) qq18 :);
          (Plot.app (Plot.app qq25 qq26) (Plot.app qq28 qq20) :)
        have qq31 := @legal_fun (NSA.Obj.El qq7) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn qq7) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => rock X u v y z
          (rotor X s g j i)) qq30
        have qq32 := @instModMassMeasure qq7 G qq15
        have qq33 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El qq7) ravg (instSummatorRElReval (HDist.measure qq15)) (fun i => rock X u v y z (rotor X s g j i)) qq31
        have qq34 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq16 qq32 _ (@instSupportSupp qq7 _)
        have qq35 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ qq17 qq33 True.intro qqq0)); intro; exact rock_nn (lx := by exact fun I => lx I) _ _ _ _ _
  have loss := w.loss s (fun _ => k.near _ _ (ground _))
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1 _
   have qq2 := @Scale.Small.testable _ _ (@Bins.instSmallShift G g)
   have qq3 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
   have qq4 := @Scale.instSmallProdObj _ _ _ qq3 instSmallRootSheet
   have qq5 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
   have qq6 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qqi1) (@instAirOfSmallRoot _ qq5)
   have qq7 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ qq4 qq6)
   have qq8 := @instHFiniteOfTestable _ (@inferInstance _ (@testable_prod _ _ qq2 qq7))
   have qq9 := @instNonemptyElProdObj _ _ (@Bins.instNonemptyElShift G g) (@tape_nonempty A Reed)
   have qq10 := @inferInstance _ qq9
   let qq11 := ravg fun j_1 => rock X u v y z (rotor X s g j j_1)
   have qq12 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let qq13 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq12 }
   let qq14 := Scale.v beach
   let qq15 := Tropic.Step.one qq13
   let qq16 := Scale.R.val (bill g X s v z)
   have qq17 := @Iff.mp _ (¬Tropic.Cmp qq13 qq14 qq15 (qq16 / Scale.R.val m)) (@Iff.refl _) (loss v z)
   let qq19 := Scale.R.val qq11
   let qq20 := Tropic.Op.inv qq13 (Scale.R.val m)
   let qq21 := qq19 / Scale.R.val m
   have qq22 := @tape_nonempty A Reed
   let qq23 := Scale.R.val (gap (X u) (X v) (X y) (X z))
   let qq24 := Scale.R.val (bill g X s u y)
   let qq25 := Tropic.Step.cost qq13 qq14
   have qq26 := @Smooth._proof_1 _ qqi1
   let qq27 := Scale.R.val (gap (X u) (X v) (X y) (X z)) / Scale.R.val m
   have qq28 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let qq29 : (Tropic.Basis qq13) := { base := 15, env := Tropic.fork qq13 8 (Tropic.fork qq13 3 (Tropic.fork qq13 1 (Tropic.fork qq13 0 (fun h => qq16 / Scale.R.val m) fun h => qq15) (Tropic.fork qq13 2 (fun h => qq19) fun h => qq20))
                                         (Tropic.fork qq13 5 (Tropic.fork qq13 4 (fun h => qq21) fun h => qq16) (Tropic.fork qq13 6 (fun h => qq23) (Tropic.fork qq13 7 (fun h => qq24) fun h => qq23 + qq24)))) (Tropic.fork qq13 12
     (Tropic.fork qq13 10 (Tropic.fork qq13 9 (fun h => Scale.R.val (gap (X u) (X v) (X y) (X z) + bill g X s u y) + qq16) fun h => Tropic.Op.sub qq13 qq19 (Scale.R.val (gap (X u) (X v) (X y) (X z) + bill g X s u y) + qq16))
     (Tropic.fork qq13 11 (fun h => qq25) fun h => qq27)) (Tropic.fork qq13 14 (Tropic.fork qq13 13 (fun h => qq14) fun h => Q 509999960) (Tropic.fork qq13 15 (fun h => 2) (Tropic.fork qq13 16 (fun h => Tropic.Op.sub qq13 2 qq14) fun h =>
     qq24 / Scale.R.val m)))) }
   have qq30 := Tropic.spot_intro qq13 qq29 8 (qq23 + qq24) 15 rfl rfl
   have qq31 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq13 qq29 6 qq23 15 rfl rfl) _ _ (Tropic.spot_intro qq13 qq29 7 qq24 15 rfl rfl) _ _ qq30 (@Eq.refl (Hy ℝ) (qq23 + qq24))
   have qq32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq13 qq29 _ _ qq30 qq16 _ (@Tropic.spot_intro qq13 qq29 5 qq16 15 rfl rfl) _ _ (@Tropic.spot_intro qq13 qq29 9 _ 15 rfl rfl) rfl) _ (@Tropic.Lin.radd qq13 qq29 _ _
     (@Tropic.spot_intro qq13 qq29 10 _ 15 rfl rfl) _ _ (@Tropic.spot_intro qq13 qq29 9 _ 15 rfl rfl) qq19 _ (@Tropic.spot_intro qq13 qq29 2 qq19 15 rfl rfl) (@Tropic.Op.subRow qq13 qq19 _))
   have qq33 := Tropic.Lin.ofZero _ _ true qq19 _ (Tropic.Lin.rzPlus _ _ _ qq31 _ qq32)
   have qq35 := Tropic.spot_intro qq13 qq29 14 (Q 509999960) 15 rfl rfl
   have qq36 := @Nat.le_of_ble_eq_true (Nat.succ 509999930) 509999960 rfl
   have qq37 := @Iff.mp _ (¬Tropic.Cmp qq13 (Q 509999930) (Q 509999960) qq15) (@Iff.refl _) (Q_gap qq36)
   have qq38 := Tropic.Step.cmp_link qq13 (Scale.v wave) (Q 509999960) qq15 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ qq37)
   let qq39 := Tropic.Mag.join qq13 (Q 509999930) (Scale.v wave)
   have qq40 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark qq13 qq39)
   have qq41 := Tropic.Mag.weak _ _ _ _ _ _ qq35 _ _ (Tropic.spot_intro qq13 qq29 1 qq15 15 rfl rfl) (And.right (QS_cmp 509999960)) (Tropic.Step.cmp_z _ _ _ _ qq37) qq40
   have qq42 := Tropic.checked qq13 qq29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 14))))) 15 rfl rfl
   have qq43 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq29 1 qq15 15 rfl rfl) _ _ qq35 qq37 qq38 _ qq41 qq42
   have qq44 := @Iff.mp _ (¬Tropic.Cmp qq13 (Scale.v wave) qq15 qq27) (@Iff.refl _) (flat _ _ _ _ (@And.left _ _ away))
   let qq51 := Tropic.Step.two qq13
   have qq54 := Tropic.Op.ltNot qq13 (Tropic.Step.zero qq13) (Scale.R.val m)
   have qq55 := Iff.mp (@RTrop.lt G 0 m) (@Surf.pos _ _ _ _ _ qqi1 _ _ _ _ h)
   have qq57 := fun (qq53 : Tropic.Good qq13 false false qq20) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val m)) (¬Tropic.Good qq13 true true (Scale.R.val m)) qq54 qq55 (@Iff.mp _ _
     (@Tropic.Step.inv_good qq13 _ qq20 rfl _ _) (@Tropic.Step.of_zero qq13 qq20 _ qq53))
   have qq59 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq13 qq29 1 qq15 15 rfl rfl)
   have qq60 := Tropic.Mag.ofUnit _ _ qq39 _ (Tropic.Mag.negUnit _ _ _ qq59)
   have qq62 := Tropic.Mag.ofUnit _ _ (Scale.v wave) _ (Tropic.Mag.negUnit _ _ _ qq59)
   have qq65 := fun (qq63 : Tropic.Good qq13 false false qq25) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq63)
   have qq77 := Tropic.Lin.ofZero _ _ true qq15 _ (@Tropic.Lin.rzPlus qq13 qq29 _ (@Tropic.Lin.rscale qq13 qq29 _ _ (@Tropic.spot_intro qq13 qq29 15 _ 15 rfl rfl) qq15 _ (Tropic.spot_intro qq13 qq29 1 qq15 15 rfl rfl) 1 2
     (@Tropic.Op.castRow qq13 2)) _ (@Tropic.Lin.radd qq13 qq29 _ _ (@Tropic.spot_intro qq13 qq29 16 _ 15 rfl rfl) qq14 _ (Tropic.spot_intro qq13 qq29 13 qq14 15 rfl rfl) _ _ (@Tropic.spot_intro qq13 qq29 15 _ 15 rfl rfl)
     (@Tropic.Op.subRow qq13 _ qq14)))
   have qq79 := Tropic.spot_intro qq13 qq29 16 (Tropic.Op.sub qq13 2 qq14) 15 rfl rfl
   have qq80 := @Iff.mp _ (Tropic.Good qq13 true true (Tropic.Op.sub qq13 2 qq14)) (Tropic.Op.leSub qq13 2 qq14) (Scale.two_le (QS 509999930))
   have qq83 := fun (qq76 : ¬Tropic.Promo qq13 true qq15 qq14) => have qq78 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq29 13 qq14 15 rfl rfl) qq76 :); have qq81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 13))) qq78 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16))) (Tropic.Lin.ofGood _ _ _ qq15 _ _ _ qq79 qq80) :);
     (Tropic.Lin.finish qq13 qq29 true qq15 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro qq13 qq29 1 qq15 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 15 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 16)) (Tropic.Pack.spot (Nat.pow 15 13))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 15 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16))))) (Tropic.Lin.plus _ _ _ _ _ qq77 _ qq81) 1
        (@Tropic.checked qq13 qq29 _ 15 rfl rfl) (Tropic.Step.pos_one qq13) :)
   have qq84 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq83)
   have qq85 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark qq13 qq39)
   have qq86 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq29 13 qq14 15 rfl rfl) _ _ (Tropic.spot_intro qq13 qq29 1 qq15 15 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ qq51 _ _ qq84 qq38) qq85
   have qq100 := Tropic.spot_intro qq13 qq29 17 (qq24 / Scale.R.val m) 15 rfl rfl
   have qq101 := @Iff.mp _ (¬Tropic.Cmp qq13 qq14 qq15 (qq24 / Scale.R.val m)) (@Iff.refl _) (loss u y)
   have qq113 := Tropic.spot_intro qq13 qq29 10 (Tropic.Op.sub qq13 qq19 (Scale.R.val (gap (X u) (X v) (X y) (X z) + bill g X s u y) + qq16)) 15 rfl rfl
   have qq114 := @instHFiniteProdObj _ _ (instHFiniteHFin chunks) (instHFiniteHFin height)
   have qq115 := @instHFiniteProdObj _ _ qq114 (instHFiniteHFin extent)
   have qq116 := @instAirOfSmallRoot _ (@instSmallRootOfLocTier _ qqi1)
   have qq117 := @instHFiniteOfTestable _ (@instTestableOfAir _ qq116)
   have qq118 := @instHFiniteArr _ _ qq117 (@instHFiniteFixedOfFinite _ Bool.instFinite)
   have qq119 := @instHFiniteProdObj _ _ (instHFiniteHFin g.k) (@instHFiniteArr _ _ qq115 qq118)
   have qq120 := @Iff.mp (Scale.R.val (ravg fun z_1 => rock X u v y z (rotor X s g j z_1)) ≤ Scale.R.val (gap (X u) (X v) (X y) (X z) + bill g X s u y + bill g X s v z)) (Tropic.Good qq13 true true (Tropic.Op.sub qq13 qq19 (Scale.R.val (gap
     (X u) (X v) (X y) (X z) + bill g X s u y) + qq16))) (@Tropic.Op.leSub qq13 qq19 _) (@Iff.mp _ _ (@RTrop.le G _ _) (@rotor_bound G κ C V A qqi1 X f m h g j s u v y z away))
   have qq124 := @Iff.mp _ (Tropic.Good qq13 true false qq19) (@RTrop.le G _ _) nb
   have qq136 := fun (qq1 : ¬Small beach m qq11) => have qq47 := (fun (qq46 : ¬Tropic.Cmp qq13 qq14 qq15 qq21) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq46) :); have qq50 := (fun (qq45 : Tropic.Good qq13 false false qq19) =>
     have qq48 := (Tropic.Step.prod_left qq13 qq19 qq20 qq21 (Tropic.Op.divRow qq13 qq19 (Scale.R.val m)) qq45 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq47) qq38 qq48 :) :); have qq96 := (fun
     (qq34 : Tropic.Promo qq13 true qq19 qq23) => have qq52 := (Tropic.Step.cmp_link _ qq51 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq34) qq50 :); have qq58 := (Tropic.Step.prod_nz _ qq23 _ qq27 (Tropic.Op.divRow qq13 qq23
     (Scale.R.val m)) qq52 qq57 :); have qq70 := (Tropic.Mag.ofUnit _ _ (Scale.v wave) _ (@Tropic.Mag.negUnit qq13 qq29 _ (@Tropic.Mag.ofMul qq13 qq29 qq23 _ (Tropic.spot_intro qq13 qq29 6 qq23 15 rfl rfl) qq20 _
     (@Tropic.spot_intro qq13 qq29 3 qq20 15 rfl rfl) qq27 _ (Tropic.spot_intro qq13 qq29 12 qq27 15 rfl rfl) (Tropic.Op.divRow qq13 qq23 (Scale.R.val m)) qq58)) :); have qq71 := (Tropic.Mag.weak _ _ _ qq51 _ _
     (Tropic.spot_intro qq13 qq29 2 qq19 15 rfl rfl) _ _ (Tropic.spot_intro qq13 qq29 6 qq23 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq34) qq50 (Tropic.Mag.twoMark qq13 (Scale.v wave)) :); have qq74 := (fun
     (qq61 : Tropic.Cmp qq13 qq51 qq25 qq15) => have qq66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq29 11 qq25 15 rfl rfl) _ _ (Tropic.spot_intro qq13 qq29 1 qq15 15 rfl rfl) qq61 qq65 (Tropic.Mag.twoMark qq13
     (Scale.v wave)) :); have qq67 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq13 qq29 11 qq25 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq62 _ qq66) (@Tropic.checked qq13 qq29 _ 15 rfl rfl) :);
     have qq68 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq29 1 qq15 15 rfl rfl) _ _ (Tropic.spot_intro qq13 qq29 4 qq21 15 rfl rfl) (Classical.byContradiction qq47) qq38 qq67 :); have qq69 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit qq13 qq29 _ _ (@Tropic.Mag.ofMul qq13 qq29 qq19 _ (@Tropic.spot_intro qq13 qq29 2 qq19 15 rfl rfl) qq20 _ (@Tropic.spot_intro qq13 qq29 3 qq20 15 rfl rfl) qq21 _ (Tropic.spot_intro qq13 qq29 4 qq21 15 rfl rfl)
     (Tropic.Op.divRow qq13 qq19 (Scale.R.val m)) (@Tropic.Step.cmp_link qq13 qq14 qq15 qq21 (Classical.byContradiction qq47) qq38))) _ qq68 :); have qq72 := (Tropic.Mag.plus _ _ _ _ qq69 _ (Tropic.Mag.plus _ _ _ _ qq70 _ qq71) :);
     have qq73 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq29 12 qq27 15 rfl rfl) _ _ (Tropic.spot_intro qq13 qq29 1 qq15 15 rfl rfl) qq44 qq58 _ qq72 (@Tropic.checked qq13 qq29 _ 15 rfl rfl) :);
     (Tropic.Mag.finish _ _ qq73 :) :); have qq75 := (Tropic.Mag.weak _ _ _ qq51 _ _ (Tropic.spot_intro qq13 qq29 11 qq25 15 rfl rfl) _ _ (Tropic.spot_intro qq13 qq29 13 qq14 15 rfl rfl) (Tropic.Step.cost_ub _ _ qq74) qq65
     (Tropic.Mag.twoMark qq13 qq39) :); have qq87 := (Tropic.Mag.plus _ _ _ _ qq60 _ (Tropic.Mag.plus _ _ _ _ qq75 _ qq86) :); have qq88 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq13 qq29 11 qq25 15 rfl rfl) _ qq87
     (@Tropic.checked qq13 qq29 _ 15 rfl rfl) :); have qq89 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq29 1 qq15 15 rfl rfl) _ _ (Tropic.spot_intro qq13 qq29 4 qq21 15 rfl rfl) (Classical.byContradiction qq47) qq38 qq88 :);
     have qq90 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq13 qq29 qq39 _ (@Tropic.Mag.ofMul qq13 qq29 qq19 _ (@Tropic.spot_intro qq13 qq29 2 qq19 15 rfl rfl) qq20 _ (@Tropic.spot_intro qq13 qq29 3 qq20 15 rfl rfl) qq21 _
     (@Tropic.spot_intro qq13 qq29 4 qq21 15 rfl rfl) (Tropic.Op.divRow qq13 qq19 (Scale.R.val m)) (@Tropic.Step.cmp_link qq13 qq14 qq15 qq21 (Classical.byContradiction qq47) qq38))) _ qq89 :); have qq91 := (Tropic.Mag.ofUnit _ _ qq39 _
     (@Tropic.Mag.negUnit qq13 qq29 _ (@Tropic.Mag.ofMul qq13 qq29 qq23 _ (Tropic.spot_intro qq13 qq29 6 qq23 15 rfl rfl) qq20 _ (@Tropic.spot_intro qq13 qq29 3 qq20 15 rfl rfl) qq27 _ (Tropic.spot_intro qq13 qq29 12 qq27 15 rfl rfl)
     (Tropic.Op.divRow qq13 qq23 (Scale.R.val m)) qq58)) :); have qq92 := (Tropic.Mag.weak _ _ _ qq51 _ _ (Tropic.spot_intro qq13 qq29 2 qq19 15 rfl rfl) _ _ (Tropic.spot_intro qq13 qq29 6 qq23 15 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ qq34) qq50 (Tropic.Mag.twoMark qq13 qq39) :); have qq93 := (Tropic.Mag.plus _ _ _ _ qq90 _ (Tropic.Mag.plus _ _ _ _ qq91 _ qq92) :); have qq94 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro qq13 qq29 12 qq27 15 rfl rfl) _ _ (Tropic.spot_intro qq13 qq29 1 qq15 15 rfl rfl) qq44 qq58 _ qq93 (@Tropic.checked qq13 qq29 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq43 qq94) :) :);
     have qq97 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq29 6 qq23 15 rfl rfl) qq96 :); have qq98 := (Tropic.Lin.plus _ _ _ _ _ qq33 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) qq97 :);
     have qq104 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq29 1 qq15 15 rfl rfl) _ _ (Tropic.spot_intro qq13 qq29 4 qq21 15 rfl rfl) (Classical.byContradiction qq47) qq38 (Tropic.Mag.rootMark qq13 qq14) :);
     have qq105 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq13 qq29 qq14 _ (@Tropic.Mag.ofMul qq13 qq29 qq19 _ (Tropic.spot_intro qq13 qq29 2 qq19 15 rfl rfl) qq20 _ (@Tropic.spot_intro qq13 qq29 3 qq20 15 rfl rfl) qq21 _
     (Tropic.spot_intro qq13 qq29 4 qq21 15 rfl rfl) (Tropic.Op.divRow qq13 qq19 (Scale.R.val m)) (@Tropic.Step.cmp_link qq13 qq14 qq15 qq21 (Classical.byContradiction qq47) qq38))) _ qq104 :); have qq110 := (fun
     (qq99 : Tropic.Promo qq13 true qq19 qq24) => have qq102 := (Tropic.Step.cmp_link _ qq51 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq99) qq50 :); have qq103 := (Tropic.Step.prod_nz _ qq24 _ (qq24 / Scale.R.val m) (Tropic.Op.divRow qq13 qq24
     (Scale.R.val m)) qq102 qq57 :); have qq106 := (Tropic.Mag.ofUnit _ _ qq14 _ (@Tropic.Mag.negUnit qq13 qq29 _ (@Tropic.Mag.ofMul qq13 qq29 qq24 _ (Tropic.spot_intro qq13 qq29 7 qq24 15 rfl rfl) qq20 _
     (@Tropic.spot_intro qq13 qq29 3 qq20 15 rfl rfl) _ _ qq100 (Tropic.Op.divRow qq13 qq24 (Scale.R.val m)) qq103)) :); have qq107 := (Tropic.Mag.weak _ _ _ qq51 _ _ (Tropic.spot_intro qq13 qq29 2 qq19 15 rfl rfl) _ _
     (Tropic.spot_intro qq13 qq29 7 qq24 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq99) qq50 (Tropic.Mag.twoMark qq13 qq14) :); have qq108 := (Tropic.Mag.plus _ _ _ _ qq105 _ (Tropic.Mag.plus _ _ _ _ qq106 _ qq107) :);
     have qq109 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq100 _ _ (Tropic.spot_intro qq13 qq29 1 qq15 15 rfl rfl) qq101 qq103 _ qq108 (@Tropic.checked qq13 qq29 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ qq109 :) :);
     have qq111 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq29 7 qq24 15 rfl rfl) qq110 :); have qq127 := (fun (qq123 : Tropic.Good qq13 true true qq19) => have qq125 := (Tropic.Step.prod_left qq13 qq19 qq20 qq21
     (Tropic.Op.divRow qq13 qq19 (Scale.R.val m)) (Tropic.Step.sign_zero _ _ qq124 qq123) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq47) qq38 qq125 :) :); have qq129 := (fun (qq18 : ¬Tropic.Promo qq13 true qq19 qq16) =>
     have qq112 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq29 5 qq16 15 rfl rfl) qq18 :); have qq121 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) qq112 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Lin.ofGood _ _ _ qq19 _ _ _ qq113 qq120) :); have qq122 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) qq111 _ qq121 :);
     (Tropic.Lin.finish qq13 qq29 true qq19 true (Tropic.Pack.spot (Nat.pow 15 2)) (@Tropic.spot_intro qq13 _ 2 qq19 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))))))
     (Tropic.Lin.plus _ _ _ _ _ qq98 _ qq122) 0 (@Tropic.checked qq13 qq29 _ 15 rfl rfl) qq127 :) :); have qq130 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq129) :); have qq131 := (Tropic.Step.prod_nz qq13 qq16 qq20
     (qq16 / Scale.R.val m) (Tropic.Op.divRow qq13 qq16 (Scale.R.val m)) (Tropic.Step.cmp_link _ qq51 _ _ qq130 qq50) qq57 :); have qq132 := (Tropic.Mag.ofUnit _ _ qq14 _ (@Tropic.Mag.negUnit qq13 qq29 _ (@Tropic.Mag.ofMul qq13 qq29 qq16 _
     (Tropic.spot_intro qq13 qq29 5 qq16 15 rfl rfl) qq20 _ (@Tropic.spot_intro qq13 qq29 3 qq20 15 rfl rfl) _ _ (@Tropic.spot_intro qq13 qq29 0 _ 15 rfl rfl) (Tropic.Op.divRow qq13 qq16 (Scale.R.val m)) qq131)) :);
     have qq133 := (Tropic.Mag.weak _ _ _ qq51 _ _ (Tropic.spot_intro qq13 qq29 2 qq19 15 rfl rfl) _ _ (Tropic.spot_intro qq13 qq29 5 qq16 15 rfl rfl) qq130 qq50 (Tropic.Mag.twoMark qq13 qq14) :);
     have qq134 := (Tropic.Mag.plus _ _ _ _ qq105 _ (Tropic.Mag.plus _ _ _ _ qq132 _ qq133) :); have qq135 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _
     (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) qq17 qq131 _ qq134 (@Tropic.checked qq13 qq29 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ qq135 :)
   exact Classical.byContradiction qq136)
