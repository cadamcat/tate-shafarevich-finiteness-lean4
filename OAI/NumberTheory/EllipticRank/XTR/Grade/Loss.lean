-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Grade.Slices

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

namespace Slices
variable {n : ℕˢ} [G.Small (HFin n)] (s : Slices V n)
variable (X Y Z W : V.Flag)

/-- Squared distance loss during a grading. -/
def loss := X.d Y^2 - Scale.sum
    (fun i => ((s.slice i).see X).d ((s.slice i).see Y)^2)

theorem legal_loss : Legal (@loss G κ C) := by unfold loss; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun
                                                 fun J_5 r_4 x_5 a => Plot.app (Plot.app (Scale.legal_sub J_5) (Plot.app (Scale.legal_pow 2 J_5) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5)
                                                 (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
                                                 (plot_id J_5)))))))) (Plot.app (Plot.asLegal ‹Plot x_4› J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))) ‹Plot x_5›))) (Plot.app (Plot.app (Plot.app (Scale.legal_sum J_5)
  (Transfer.Prog.plot_readType ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_5) (Plot.app (Plot.asLegal ‹Plot x_1› J_5) (Plot.app (legal_ieval_const r_1 J_5)
  (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))))) (plot_proof fun i => x_2 (ieval r_2 (ieval r_3 (ieval r_4 i))))) (plot_fun fun J_6 r_5 x_6 a =>
  Plot.app (Scale.legal_pow 2 J_6) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_6) (Plot.app (Plot.app (Sector.legal_obj J_6) (Plot.app (Plot.asLegal ‹Plot x› J_6) (Plot.app (legal_ieval_const r J_6) (Plot.app (legal_ieval_const r_1 J_6)
  (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_slice J_6)
  (Plot.app (Plot.asLegal ‹Plot x› J_6) (Plot.app (legal_ieval_const r J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app
  (legal_ieval_const r_5 J_6) (plot_id J_6))))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app
  (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app
  (legal_ieval_const r_5 J_6) (plot_id J_6)))))) ‹Plot x_6›))) (Plot.app (Plot.app (Plot.app (Sector.legal_see J_6) (Plot.app (Plot.asLegal ‹Plot x› J_6) (Plot.app (legal_ieval_const r J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app
  (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_slice J_6) (Plot.app
  (Plot.asLegal ‹Plot x› J_6) (Plot.app (legal_ieval_const r J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6)
  (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6)
    (plot_id J_6))))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))) ‹Plot x_6›)) (Plot.app (Plot.asLegal ‹Plot x_4› J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))) (Plot.app (Plot.app (Plot.app (Sector.legal_see J_6) (Plot.app (Plot.asLegal ‹Plot x› J_6) (Plot.app (legal_ieval_const r J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_slice J_6) (Plot.app (Plot.asLegal ‹Plot x› J_6) (Plot.app (legal_ieval_const r J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))) ‹Plot x_6›)) (Plot.app (Plot.asLegal ‹Plot x_5› J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))))

theorem loss_nonneg : 0 ≤ s.loss X Y := sub_nonneg.mpr (s.d_sq X Y)

theorem sum_quadGap :
    Scale.sum (fun i => ((s.slice i).see X).quadGap ((s.slice i).see Y)
      ((s.slice i).see Z) ((s.slice i).see W)) =
    X.quadGap Y Z W + s.loss X Z + s.loss Y W -
      s.loss X Y - s.loss Y Z - s.loss Z W - s.loss W X := by
  unfold loss Flag.quadGap
  ring_nf
  (suffices q0 : ∀ (i : NSA.Obj.El (HFin n)), Flag.d (Sector.see (slice s i) X) (Sector.see (slice s i) Y) ^ 2 + Flag.d (Sector.see (slice s i) Y) (Sector.see (slice s i) Z) ^ 2 + Flag.d (Sector.see (slice s i) Z) (Sector.see
     (slice s i) W) ^ 2 + Flag.d (Sector.see (slice s i) W) (Sector.see (slice s i) X) ^ 2 - Flag.d (Sector.see (slice s i) X) (Sector.see (slice s i) Z) ^ 2 - Flag.d (Sector.see (slice s i) Y) (Sector.see (slice s i) W) ^ 2 = -Flag.d
     (Sector.see (slice s i) X) (Sector.see (slice s i) Z) ^ 2 - Flag.d (Sector.see (slice s i) Y) (Sector.see (slice s i) W) ^ 2 + Flag.d (Sector.see (slice s i) X) (Sector.see (slice s i) Y) ^ 2 + Flag.d (Sector.see (slice s i) Y)
     (Sector.see (slice s i) Z) ^ 2 + Flag.d (Sector.see (slice s i) Z) (Sector.see (slice s i) W) ^ 2 + Flag.d (Sector.see (slice s i) W) (Sector.see (slice s i) X) ^ 2 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 : (Space.{1}) := internalSpace Dyn
      have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q26 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (HFin n)) (q3 : Plot q2) => have q6 := (Plot.app (@Sector.legal_obj G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q7 := (Plot.app
        (@legal_slice G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q8 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) n q1 :); have q9 := (Plot.app (Plot.app q7 q8) (@legal_auto _ _ _
        (@instAllLegal G κ C V n) s q1) :); have q10 := (Plot.app (@Flag.legal_d G κ C q1) (Plot.app q6 (Plot.app q9 q3)) :); have q11 := (Plot.app (@Sector.legal_see G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :);
        have q12 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) X q1 :); have q13 := (Plot.app q10 (Plot.app (Plot.app q11 (Plot.app q9 q3)) q12) :); have q14 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) Y q1 :);
        have q15 := (Plot.app q13 (Plot.app (Plot.app q11 (Plot.app q9 q3)) q14) :); have q16 := (Plot.app (@Scale.legal_add G q1) (Plot.app (@Scale.legal_pow G 2 q1) q15) :); have q17 := (@legal_auto _ _ _
        (@Flag.instAllLegal G κ C V) Z q1 :); have q18 := (Plot.app (@Plot.app q1 _ _ _ _ _ _ _ q10 _ (Plot.app (Plot.app q11 (Plot.app q9 q3)) q14)) (Plot.app (Plot.app q11 (Plot.app q9 q3)) q17) :); have q19 := (Plot.app q16 (Plot.app
        (@Scale.legal_pow G 2 q1) q18) :); have q20 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) W q1 :); have q21 := (Plot.app (@Plot.app q1 _ _ _ _ _ _ _ q10 _ (Plot.app (Plot.app q11 (Plot.app q9 q3)) q17)) (Plot.app (Plot.app q11
        (Plot.app q9 q3)) q20) :); have q22 := (Plot.app (Plot.app (@Scale.legal_add G q1) q19) (Plot.app (@Scale.legal_pow G 2 q1) q21) :); have q23 := (Plot.app (Plot.app (@Scale.legal_add G q1) q22) (@Plot.app q1 _ _ _ _ _ _ _
        (@Scale.legal_pow G 2 q1) _ (@Plot.app q1 _ _ _ _ _ _ _ (@Plot.app q1 _ _ _ _ _ _ _ q10 _ (Plot.app (Plot.app q11 (Plot.app q9 q3)) q20)) _ (Plot.app (Plot.app q11 (Plot.app q9 q3)) q12))) :); have q24 := (Plot.app (Plot.app
        (@Scale.legal_sub G q1) q23) (@Plot.app q1 _ _ _ _ _ _ _ (@Scale.legal_pow G 2 q1) _ (@Plot.app q1 _ _ _ _ _ _ _ q13 _ (Plot.app (Plot.app q11 (Plot.app q9 q3)) q17))) :);
        (Plot.app (Plot.app (@Scale.legal_sub G q1) q24) (@Plot.app q1 _ _ _ _ _ _ _ (@Scale.legal_pow G 2 q1) _ (@Plot.app q1 _ _ _ _ _ _ _ (@Plot.app q1 _ _ _ _ _ _ _ q10 _ (Plot.app (Plot.app q11 (Plot.app q9 q3)) q14)) _ (Plot.app
        (Plot.app q11 (Plot.app q9 q3)) q20))) :)
      let q27 := Space.witness q4
      have q28 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) q4 q27 (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.d (Sector.see (slice s i) X) (Sector.see
        (slice s i) Y) ^ 2 + Flag.d (Sector.see (slice s i) Y) (Sector.see (slice s i) Z) ^ 2 + Flag.d (Sector.see (slice s i) Z) (Sector.see (slice s i) W) ^ 2 + Flag.d (Sector.see (slice s i) W) (Sector.see (slice s i) X) ^ 2 - Flag.d
        (Sector.see (slice s i) X) (Sector.see (slice s i) Z) ^ 2 - Flag.d (Sector.see (slice s i) Y) (Sector.see (slice s i) W) ^ 2 :) q26
      have q29 := @Scale.small_hFinite _ _ qi1
      let q30 := HMeasure.count (HFinset.univ (HFin n))
      have q31 := @testable_sub _ (HFinset.pred (HFinset.univ (HFin n))) (@Scale.Small.testable _ _ qi1)
      have q32 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q31
      have q33 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qi1)
      have q34 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) Scale.sum (instSummatorRElReval q30) (fun i => Flag.d (Sector.see (slice s i) X) (Sector.see (slice s i) Y) ^ 2 + Flag.d (Sector.see (slice s i) Y) (Sector.see
        (slice s i) Z) ^ 2 + Flag.d (Sector.see (slice s i) Z) (Sector.see (slice s i) W) ^ 2 + Flag.d (Sector.see (slice s i) W) (Sector.see (slice s i) X) ^ 2 - Flag.d (Sector.see (slice s i) X) (Sector.see (slice s i) Z) ^ 2 - Flag.d
        (Sector.see (slice s i) Y) (Sector.see (slice s i) W) ^ 2 :) q28
      have q48 := fun (q35 : Probe) (q36 : NSA.Obj.El q35.obj → NSA.Obj.El (HFin n)) (q37 : Plot q36) => have q38 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q35 :); have q39 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (fixed ℕ)) n q35 :); have q40 := (Plot.app (Plot.app (@legal_slice G κ C q35) q38) q39 :); have q41 := (@legal_auto _ _ _ (@instAllLegal G κ C V n) s q35 :); have q42 := (Plot.app (Plot.app (@Sector.legal_obj G κ C q35) q38)
        (Plot.app (Plot.app q40 q41) q37) :); have q43 := (Plot.app (Plot.app (@Sector.legal_see G κ C q35) q38) (Plot.app (Plot.app q40 q41) q37) :); have q44 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) X q35 :);
        have q45 := (Plot.app (Plot.app (@Flag.legal_d G κ C q35) q42) (Plot.app q43 q44) :); have q46 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) Z q35 :); (Plot.app (@Scale.legal_pow G 2 q35) (Plot.app q45 (Plot.app q43 q46)) :)
      have q49 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) q4 q27 (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.d (Sector.see (slice s i) X) (Sector.see
        (slice s i) Z) ^ 2 :) q48
      have q50 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) Scale.sum (instSummatorRElReval q30) (fun i => Flag.d (Sector.see (slice s i) X) (Sector.see (slice s i) Z) ^ 2 :) q49
      have q64 := fun (q51 : Probe) (q52 : NSA.Obj.El q51.obj → NSA.Obj.El (HFin n)) (q53 : Plot q52) => have q54 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q51 :); have q55 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (fixed ℕ)) n q51 :); have q56 := (Plot.app (Plot.app (@legal_slice G κ C q51) q54) q55 :); have q57 := (@legal_auto _ _ _ (@instAllLegal G κ C V n) s q51 :); have q58 := (Plot.app (Plot.app (@Sector.legal_obj G κ C q51) q54)
        (Plot.app (Plot.app q56 q57) q53) :); have q59 := (Plot.app (Plot.app (@Sector.legal_see G κ C q51) q54) (Plot.app (Plot.app q56 q57) q53) :); have q60 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) Y q51 :);
        have q61 := (Plot.app (Plot.app (@Flag.legal_d G κ C q51) q58) (Plot.app q59 q60) :); have q62 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) W q51 :); (Plot.app (@Scale.legal_pow G 2 q51) (Plot.app q61 (Plot.app q59 q62)) :)
      have q65 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) q4 q27 (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.d (Sector.see (slice s i) Y) (Sector.see
        (slice s i) W) ^ 2 :) q64
      have q66 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) Scale.sum (instSummatorRElReval q30) (fun i => Flag.d (Sector.see (slice s i) Y) (Sector.see (slice s i) W) ^ 2 :) q65
      have q80 := fun (q67 : Probe) (q68 : NSA.Obj.El q67.obj → NSA.Obj.El (HFin n)) (q69 : Plot q68) => have q70 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q67 :); have q71 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (fixed ℕ)) n q67 :); have q72 := (Plot.app (Plot.app (@legal_slice G κ C q67) q70) q71 :); have q73 := (@legal_auto _ _ _ (@instAllLegal G κ C V n) s q67 :); have q74 := (Plot.app (Plot.app (@Sector.legal_obj G κ C q67) q70)
        (Plot.app (Plot.app q72 q73) q69) :); have q75 := (Plot.app (Plot.app (@Sector.legal_see G κ C q67) q70) (Plot.app (Plot.app q72 q73) q69) :); have q76 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) X q67 :);
        have q77 := (Plot.app (Plot.app (@Flag.legal_d G κ C q67) q74) (Plot.app q75 q76) :); have q78 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) Y q67 :); (Plot.app (@Scale.legal_pow G 2 q67) (Plot.app q77 (Plot.app q75 q78)) :)
      have q81 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) q4 q27 (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.d (Sector.see (slice s i) X) (Sector.see
        (slice s i) Y) ^ 2 :) q80
      have q82 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) Scale.sum (instSummatorRElReval q30) (fun i => Flag.d (Sector.see (slice s i) X) (Sector.see (slice s i) Y) ^ 2 :) q81
      have q96 := fun (q83 : Probe) (q84 : NSA.Obj.El q83.obj → NSA.Obj.El (HFin n)) (q85 : Plot q84) => have q86 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q83 :); have q87 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (fixed ℕ)) n q83 :); have q88 := (Plot.app (Plot.app (@legal_slice G κ C q83) q86) q87 :); have q89 := (@legal_auto _ _ _ (@instAllLegal G κ C V n) s q83 :); have q90 := (Plot.app (Plot.app (@Sector.legal_obj G κ C q83) q86)
        (Plot.app (Plot.app q88 q89) q85) :); have q91 := (Plot.app (Plot.app (@Sector.legal_see G κ C q83) q86) (Plot.app (Plot.app q88 q89) q85) :); have q92 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) Y q83 :);
        have q93 := (Plot.app (Plot.app (@Flag.legal_d G κ C q83) q90) (Plot.app q91 q92) :); have q94 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) Z q83 :); (Plot.app (@Scale.legal_pow G 2 q83) (Plot.app q93 (Plot.app q91 q94)) :)
      have q97 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) q4 q27 (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.d (Sector.see (slice s i) Y) (Sector.see
        (slice s i) Z) ^ 2 :) q96
      have q98 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) Scale.sum (instSummatorRElReval q30) (fun i => Flag.d (Sector.see (slice s i) Y) (Sector.see (slice s i) Z) ^ 2 :) q97
      have q99 := Sums.add _ (Sums.add _ (Sums.sub _ (Sums.neg _ q50) q66) q82) q98
      have q113 := fun (q100 : Probe) (q101 : NSA.Obj.El q100.obj → NSA.Obj.El (HFin n)) (q102 : Plot q101) => have q103 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q100 :); have q104 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (fixed ℕ)) n q100 :); have q105 := (Plot.app (Plot.app (@legal_slice G κ C q100) q103) q104 :); have q106 := (@legal_auto _ _ _ (@instAllLegal G κ C V n) s q100 :); have q107 := (Plot.app (Plot.app
        (@Sector.legal_obj G κ C q100) q103) (Plot.app (Plot.app q105 q106) q102) :); have q108 := (Plot.app (Plot.app (@Sector.legal_see G κ C q100) q103) (Plot.app (Plot.app q105 q106) q102) :); have q109 := (@legal_auto _ _ _
        (@Flag.instAllLegal G κ C V) Z q100 :); have q110 := (Plot.app (Plot.app (@Flag.legal_d G κ C q100) q107) (Plot.app q108 q109) :); have q111 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) W q100 :);
        (Plot.app (@Scale.legal_pow G 2 q100) (Plot.app q110 (Plot.app q108 q111)) :)
      have q114 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) q4 q27 (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.d (Sector.see (slice s i) Z) (Sector.see
        (slice s i) W) ^ 2 :) q113
      have q115 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) Scale.sum (instSummatorRElReval q30) (fun i => Flag.d (Sector.see (slice s i) Z) (Sector.see (slice s i) W) ^ 2 :) q114
      have q129 := fun (q116 : Probe) (q117 : NSA.Obj.El q116.obj → NSA.Obj.El (HFin n)) (q118 : Plot q117) => have q119 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q116 :); have q120 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (fixed ℕ)) n q116 :); have q121 := (Plot.app (Plot.app (@legal_slice G κ C q116) q119) q120 :); have q122 := (@legal_auto _ _ _ (@instAllLegal G κ C V n) s q116 :); have q123 := (Plot.app (Plot.app
        (@Sector.legal_obj G κ C q116) q119) (Plot.app (Plot.app q121 q122) q118) :); have q124 := (Plot.app (Plot.app (@Sector.legal_see G κ C q116) q119) (Plot.app (Plot.app q121 q122) q118) :); have q125 := (@legal_auto _ _ _
        (@Flag.instAllLegal G κ C V) W q116 :); have q126 := (Plot.app (Plot.app (@Flag.legal_d G κ C q116) q123) (Plot.app q124 q125) :); have q127 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) X q116 :);
        (Plot.app (@Scale.legal_pow G 2 q116) (Plot.app q126 (Plot.app q124 q127)) :)
      have q130 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) q4 q27 (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.d (Sector.see (slice s i) W) (Sector.see
        (slice s i) X) ^ 2 :) q129
      have q131 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) Scale.sum (instSummatorRElReval q30) (fun i => Flag.d (Sector.see (slice s i) W) (Sector.see (slice s i) X) ^ 2 :) q130
      have q132 := @instSupportCount (HFin n) (HFinset.univ (HFin n))
      have q133 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q32 q33 _ q132
      have q134 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ q34 (Sums.add _ (Sums.add _ q99 q115) q131) True.intro q0)); intro; ring

theorem loss_edge :
    s.loss X Y ≤ X.quadGap Y Z W + s.loss X Z + s.loss Y W := by
  have h : 0 ≤ X.quadGap Y Z W + s.loss X Z + s.loss Y W -
      s.loss X Y - s.loss Y Z - s.loss Z W - s.loss W X := by
    rw [← sum_quadGap]; (suffices q0 : ∀ (i : NSA.Obj.El (HFin n)), 0 ≤ Flag.quadGap (Sector.see (slice s i) X) (Sector.see (slice s i) Y) (Sector.see (slice s i) Z) (Sector.see (slice s i) W) from (by
                            set_option backward.isDefEq.respectTransparency false in
                            rename_i qi1
                            have q1 := @Scale.small_hFinite _ _ qi1
                            have q2 := @testable_sub _ (HFinset.pred (HFinset.univ (HFin n))) (@Scale.Small.testable _ _ qi1)
                            have q3 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q2
                            have q4 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qi1)
                            have q5 := @Sums.zero (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (HFin n))))
                            have q23 := fun (q6 : Probe) (q7 : NSA.Obj.El q6.obj → NSA.Obj.El (HFin n)) (q8 : Plot q7) => have q9 := (Plot.app (@Sector.legal_obj G κ C q6) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q6) :);
                              have q10 := (Plot.app (@legal_slice G κ C q6) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q6) :); have q11 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) n q6 :); have q12 := (Plot.app
                              (Plot.app q10 q11) (@legal_auto _ _ _ (@instAllLegal G κ C V n) s q6) :); have q13 := (Plot.app (@Flag.legal_quadGap G κ C q6) (Plot.app q9 (Plot.app q12 q8)) :); have q14 := (Plot.app
                              (@Sector.legal_see G κ C q6) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q6) :); have q15 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) X q6 :); have q16 := (Plot.app q13 (Plot.app (Plot.app q14
                              (Plot.app q12 q8)) q15) :); have q17 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) Y q6 :); have q18 := (Plot.app q16 (Plot.app (Plot.app q14 (Plot.app q12 q8)) q17) :); have q19 := (@legal_auto _ _ _
                              (@Flag.instAllLegal G κ C V) Z q6 :); have q20 := (Plot.app q18 (Plot.app (Plot.app q14 (Plot.app q12 q8)) q19) :); have q21 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) W q6 :); (Plot.app q20 (Plot.app
                              (Plot.app q14 (Plot.app q12 q8)) q21) :)
                            have q24 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G)
                              (fun i => Flag.quadGap (Sector.see (slice s i) X) (Sector.see (slice s i) Y) (Sector.see (slice s i) Z) (Sector.see (slice s i) W)) q23
                            have q25 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (HFin n)))) (fun i => Flag.quadGap (Sector.see (slice s i) X) (Sector.see
                              (slice s i) Y) (Sector.see (slice s i) Z) (Sector.see (slice s i) W)) q24
                            have q26 := @instSupportCount (HFin n) (HFinset.univ (HFin n))
                            have q27 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q3 q4 _ q26
                            have q28 := @Scale.instIsStrictOrderedRingR G
                            exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ q5 q25 True.intro q0)); intro; exact Flag.quadGap_nonneg ..
  linarith only [h,s.loss_nonneg Y Z,s.loss_nonneg Z W,s.loss_nonneg W X]

theorem sum_gain :
    s.loss X Y = 4 * Scale.sum (fun i => (s.slice i).gain X Y) := by
  have d : X.d Y^2 =
      4 * ((X.norm^2 + Y.norm^2)/2 - (X.mid Y).norm^2) := by rw [Flag.mid_norm]; ring
  rw [loss,d,← s.norm_sq,← s.norm_sq Y,← s.norm_sq (X.mid Y)]
  (suffices q0 : ∀ (i : NSA.Obj.El (HFin n)), 4 * ((Flag.norm (Sector.see (slice s i) X) ^ 2 + Flag.norm (Sector.see (slice s i) Y) ^ 2) / 2 - Flag.norm (Sector.see (slice s i) (Flag.mid X Y)) ^ 2) - Flag.d (Sector.see (slice s i) X)
     (Sector.see (slice s i) Y) ^ 2 = 4 * Sector.gain (slice s i) X Y from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 : (Space.{1}) := internalSpace Dyn
      have q13 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (HFin n)) (q3 : Plot q2) => have q5 := (Plot.app (@Sector.legal_obj G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q6 := (Plot.app
        (@legal_slice G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q7 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) n q1 :); have q8 := (Plot.app (Plot.app q6 q7) (@legal_auto _ _ _
        (@instAllLegal G κ C V n) s q1) :); have q9 := (Plot.app (@Flag.legal_norm G κ C q1) (Plot.app q5 (Plot.app q8 q3)) :); have q10 := (Plot.app (@Sector.legal_see G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :);
        have q11 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) X q1 :); have q12 := (Plot.app q9 (Plot.app (Plot.app q10 (Plot.app q8 q3)) q11) :); (Plot.app (@Scale.legal_pow G 2 q1) q12 :)
      let q14 := Space.witness q4
      have q15 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) q4 q14 (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.norm (Sector.see (slice s i) X) ^ 2 :) q13
      have q16 := @Scale.small_hFinite _ _ qi1
      let q17 := HMeasure.count (HFinset.univ (HFin n))
      have q18 := @testable_sub _ (HFinset.pred (HFinset.univ (HFin n))) (@Scale.Small.testable _ _ qi1)
      have q19 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q18
      have q20 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qi1)
      have q21 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) Scale.sum (instSummatorRElReval q17) (fun i => Flag.norm (Sector.see (slice s i) X) ^ 2 :) q15
      have q33 := fun (q22 : Probe) (q23 : NSA.Obj.El q22.obj → NSA.Obj.El (HFin n)) (q24 : Plot q23) => have q25 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q22 :); have q26 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (fixed ℕ)) n q22 :); have q27 := (Plot.app (Plot.app (@legal_slice G κ C q22) q25) q26 :); have q28 := (@legal_auto _ _ _ (@instAllLegal G κ C V n) s q22 :); have q29 := (Plot.app (Plot.app (@Sector.legal_obj G κ C q22) q25)
        (Plot.app (Plot.app q27 q28) q24) :); have q30 := (Plot.app (Plot.app (@Sector.legal_see G κ C q22) q25) (Plot.app (Plot.app q27 q28) q24) :); have q31 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) Y q22 :);
        have q32 := (Plot.app (Plot.app (@Flag.legal_norm G κ C q22) q29) (Plot.app q30 q31) :); (Plot.app (@Scale.legal_pow G 2 q22) q32 :)
      have q34 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) q4 q14 (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.norm (Sector.see (slice s i) Y) ^ 2 :) q33
      have q35 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) Scale.sum (instSummatorRElReval q17) (fun i => Flag.norm (Sector.see (slice s i) Y) ^ 2 :) q34
      have q36 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q48 := fun (q37 : Probe) (q38 : NSA.Obj.El q37.obj → NSA.Obj.El (HFin n)) (q39 : Plot q38) => have q40 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q37 :); have q41 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (fixed ℕ)) n q37 :); have q42 := (Plot.app (Plot.app (@legal_slice G κ C q37) q40) q41 :); have q43 := (@legal_auto _ _ _ (@instAllLegal G κ C V n) s q37 :); have q44 := (Plot.app (Plot.app (@Sector.legal_obj G κ C q37) q40)
        (Plot.app (Plot.app q42 q43) q39) :); have q45 := (Plot.app (Plot.app (@Sector.legal_see G κ C q37) q40) (Plot.app (Plot.app q42 q43) q39) :); have q46 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) (Flag.mid X Y) q37 :);
        have q47 := (Plot.app (Plot.app (@Flag.legal_norm G κ C q37) q44) (Plot.app q45 q46) :); (Plot.app (@Scale.legal_pow G 2 q37) q47 :)
      have q49 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) q4 q14 (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.norm (Sector.see (slice s i) (Flag.mid X Y)) ^ 2 :) q48
      have q50 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) Scale.sum (instSummatorRElReval q17) (fun i => Flag.norm (Sector.see (slice s i) (Flag.mid X Y)) ^ 2 :) q49
      have q51 := Sums.sub _ (Sums.div _ 2 (Sums.add _ q21 q35)) q50
      have q52 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
      have q66 := fun (q53 : Probe) (q54 : NSA.Obj.El q53.obj → NSA.Obj.El (HFin n)) (q55 : Plot q54) => have q56 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q53 :); have q57 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (fixed ℕ)) n q53 :); have q58 := (Plot.app (Plot.app (@legal_slice G κ C q53) q56) q57 :); have q59 := (@legal_auto _ _ _ (@instAllLegal G κ C V n) s q53 :); have q60 := (Plot.app (Plot.app (@Sector.legal_obj G κ C q53) q56)
        (Plot.app (Plot.app q58 q59) q55) :); have q61 := (Plot.app (Plot.app (@Sector.legal_see G κ C q53) q56) (Plot.app (Plot.app q58 q59) q55) :); have q62 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) X q53 :);
        have q63 := (Plot.app (Plot.app (@Flag.legal_d G κ C q53) q60) (Plot.app q61 q62) :); have q64 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) Y q53 :); (Plot.app (@Scale.legal_pow G 2 q53) (Plot.app q63 (Plot.app q61 q64)) :)
      have q67 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) q4 q14 (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.d (Sector.see (slice s i) X) (Sector.see
        (slice s i) Y) ^ 2 :) q66
      have q68 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) Scale.sum (instSummatorRElReval q17) (fun i => Flag.d (Sector.see (slice s i) X) (Sector.see (slice s i) Y) ^ 2 :) q67
      have q79 := fun (q69 : Probe) (q70 : NSA.Obj.El q69.obj → NSA.Obj.El (HFin n)) (q71 : Plot q70) => have q72 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q69 :); have q73 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (fixed ℕ)) n q69 :); have q74 := (Plot.app (Plot.app (@legal_slice G κ C q69) q72) q73 :); have q75 := (@legal_auto _ _ _ (@instAllLegal G κ C V n) s q69 :); have q76 := (Plot.app (Plot.app (@Sector.legal_gain G κ C q69) q72)
        (Plot.app (Plot.app q74 q75) q71) :); have q77 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) X q69 :); have q78 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) Y q69 :); (Plot.app (Plot.app q76 q77) q78 :)
      have q80 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) q4 q14 (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sector.gain (slice s i) X Y) q79
      have q81 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) Scale.sum (instSummatorRElReval q17) (fun i => Sector.gain (slice s i) X Y) q80
      have q82 := @instSupportCount (HFin n) (HFinset.univ (HFin n))
      have q83 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q19 q20 _ q82
      have q84 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ (Sums.sub _ (Sums.mul_left _ 4 q51) q68) (Sums.mul_left _ 4 q81) True.intro q0)); intro; rw [Sector.gain,Flag.mid_norm]; ring

theorem loss_bound (c : ℕˢ → ℝˢ) (m : ∀ j, G.Mod (c j))
    (mc : ∀ j, c j ≤ c (j+1)) {r : G.R} (hr : 0 ≤ r) (lc : Legal c) :
    s.loss X Y ≤
      16 * r * Scale.sum (fun i => X.fat Y (s.slice i).lo) +
      2 * Scale.sum (fun i => (s.slice i).charge X _ (m (hval i)) r) +
      2 * Scale.sum (fun i => (s.slice i).charge Y _ (m (hval i)) r) := by
  let f j := 8 * (G.res' _ (m j) - r) * X.fat Y (s.U j)
  have lf : Legal f := by exact fun I => plot_fun fun J r_1 x a => Plot.app (Plot.app (Scale.legal_mul J) (Plot.app (Plot.app (Scale.legal_mul J) (legal_auto 8 J)) (Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (Plot.app
                            (Scale.legal_res' J) (Plot.app (lc J) ‹Plot x›)) (plot_proof fun i => m (x i)))) (legal_auto r J)))) (Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_fat J) (legal_auto V J)) (legal_auto X J))
    (legal_auto Y J)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_U J) (legal_auto V J)) (legal_auto n J)) (legal_auto s J)) ‹Plot x›))
  have e : f n - f 0 = 0 := by simp [f,s.start,s.stop]
  rw [← sub_zero (s.loss _ _), ← e, ← lf.sum_step, sum_gain]
  (suffices q0 : ∀ (i : NSA.Obj.El (HFin n)), 4 * Sector.gain (slice s i) X Y - (f (hval i + 1) - f (hval i)) ≤ 16 * r * Flag.fat X Y (slice s i).lo + 2 * Sector.charge (slice s i) X (c (hval i)) (m (hval i)) r + 2 * Sector.charge
     (slice s i) Y (c (hval i)) (m (hval i)) r from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 : (Space.{1}) := internalSpace Dyn
      have q12 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (HFin n)) (q3 : Plot q2) => have q5 := (Plot.app (@Sector.legal_gain G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q6 := (Plot.app
        (@legal_slice G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q7 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) n q1 :); have q8 := (Plot.app (Plot.app q6 q7) (@legal_auto _ _ _
        (@instAllLegal G κ C V n) s q1) :); have q9 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) X q1 :); have q10 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) Y q1 :);
        (Plot.app (Plot.app (Plot.app q5 (Plot.app q8 q3)) q9) q10 :)
      let q13 := Space.witness q4
      have q14 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) q4 q13 (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sector.gain (slice s i) X Y) q12
      have q15 := @Scale.small_hFinite _ _ qi1
      let q16 := HMeasure.count (HFinset.univ (HFin n))
      have q17 := @testable_sub _ (HFinset.pred (HFinset.univ (HFin n))) (@Scale.Small.testable _ _ qi1)
      have q18 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q17
      have q19 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qi1)
      have q20 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) Scale.sum (instSummatorRElReval q16) (fun i => Sector.gain (slice s i) X Y) q14
      have q21 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
      have q31 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
      let q32 := Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n
      have q39 := fun (q22 : Probe) (q23 : NSA.Obj.El q22.obj → NSA.Obj.El (HFin n)) (q24 : Plot q23) => have q27 := (fun (q25 : NSA.Obj.El q22.obj) => @instAddHy._proof_1 ℕ instAddNat (hval (q23 q25)) 1 :); have q28 := (@legal_auto _ _ _
        (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q22 :); have q30 := (fun (q29 : NSA.Obj.El q22.obj) => @hval._proof_1 n (q23 q29) :); have q33 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2)
        (@legal_auto _ _ _ q31 q32 q22) q24 :); have q34 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q23 i)) q28 (@Transfer.Prog.plot_read _ _ _ _ _ _ q30 q33) :); have q35 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (fixed ℕ)) 1 q22 :); have q36 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q27 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q34 q35) :); have q37 := (Plot.app (@Scale.legal_sub G q22) (Plot.app (lf q22) q36) :);
        have q38 := (@Plot.app _ _ _ _ _ _ _ _ (lf q22) (fun i => hval (q23 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q30 q33) :); (Plot.app q37 q38 :)
      have q40 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) q4 q13 (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f (hval i + 1) - f (hval i)) q39
      have q41 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) Scale.sum (instSummatorRElReval q16) (fun i => f (hval i + 1) - f (hval i)) q40
      have q53 := fun (q42 : Probe) (q43 : NSA.Obj.El q42.obj → NSA.Obj.El (HFin n)) (q44 : Plot q43) => have q45 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q42 :); have q46 := (@legal_auto _ _ _
        (@Flag.instAllLegal G κ C V) X q42 :); have q47 := (Plot.app (Plot.app (@Flag.legal_fat G κ C q42) q45) q46 :); have q48 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) Y q42 :); have q49 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (fixed ℕ)) n q42 :); have q50 := (Plot.app (Plot.app (@legal_slice G κ C q42) q45) q49 :); have q51 := (@legal_auto _ _ _ (@instAllLegal G κ C V n) s q42 :); have q52 := (Plot.app (Plot.app (@Sector.legal_lo G κ C q42) q45)
        (Plot.app (Plot.app q50 q51) q44) :); (Plot.app (Plot.app q47 q48) q52 :)
      have q54 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) q4 q13 (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.fat X Y (slice s i).lo) q53
      have q55 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) Scale.sum (instSummatorRElReval q16) (fun i => Flag.fat X Y (slice s i).lo) q54
      have q56 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
      have q74 := fun (q57 : Probe) (q58 : NSA.Obj.El q57.obj → NSA.Obj.El (HFin n)) (q59 : Plot q58) => have q60 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q57 :); have q61 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (fixed ℕ)) n q57 :); have q62 := (Plot.app (Plot.app (@legal_slice G κ C q57) q60) q61 :); have q63 := (@legal_auto _ _ _ (@instAllLegal G κ C V n) s q57 :); have q64 := (Plot.app (Plot.app (@Sector.legal_charge G κ C q57) q60)
        (Plot.app (Plot.app q62 q63) q59) :); have q65 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) X q57 :); have q67 := (fun (q66 : NSA.Obj.El q57.obj) => @hval._proof_1 n (q58 q66) :); have q68 := (Transfer.Prog.plot_push _
        (fun ρ => Fin ρ.2) (@legal_auto _ _ _ q31 q32 q57) q59 :); have q69 := (@Plot.app _ _ _ _ _ _ _ _ (lc q57) (fun i => hval (q58 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q67 q68) :); have q71 := (fun (q70 : NSA.Obj.El q57.obj) => m
        (hval (q58 q70)) :); have q72 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q64 q65) q69) q71 (plot_proof q71) :); (Plot.app q72 (@legal_auto _ _ _ (Scale.instAllLegalR G) r q57) :)
      have q75 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) q4 q13 (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sector.charge (slice s i) X (c (hval i)) (m (hval i)) r) q74
      have q76 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) Scale.sum (instSummatorRElReval q16) (fun i => Sector.charge (slice s i) X (c (hval i)) (m (hval i)) r) q75
      have q77 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q78 := Sums.add _ (Sums.mul_left _ (16 * r) q55) (Sums.mul_left _ 2 q76)
      have q96 := fun (q79 : Probe) (q80 : NSA.Obj.El q79.obj → NSA.Obj.El (HFin n)) (q81 : Plot q80) => have q82 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q79 :); have q83 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (fixed ℕ)) n q79 :); have q84 := (Plot.app (Plot.app (@legal_slice G κ C q79) q82) q83 :); have q85 := (@legal_auto _ _ _ (@instAllLegal G κ C V n) s q79 :); have q86 := (Plot.app (Plot.app (@Sector.legal_charge G κ C q79) q82)
        (Plot.app (Plot.app q84 q85) q81) :); have q87 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) Y q79 :); have q89 := (fun (q88 : NSA.Obj.El q79.obj) => @hval._proof_1 n (q80 q88) :); have q90 := (Transfer.Prog.plot_push _
        (fun ρ => Fin ρ.2) (@legal_auto _ _ _ q31 q32 q79) q81 :); have q91 := (@Plot.app _ _ _ _ _ _ _ _ (lc q79) (fun i => hval (q80 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q89 q90) :); have q93 := (fun (q92 : NSA.Obj.El q79.obj) => m
        (hval (q80 q92)) :); have q94 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q86 q87) q91) q93 (plot_proof q93) :); (Plot.app q94 (@legal_auto _ _ _ (Scale.instAllLegalR G) r q79) :)
      have q97 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) q4 q13 (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sector.charge (slice s i) Y (c (hval i)) (m (hval i)) r) q96
      have q98 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) Scale.sum (instSummatorRElReval q16) (fun i => Sector.charge (slice s i) Y (c (hval i)) (m (hval i)) r) q97
      have q99 := @instSupportCount (HFin n) (HFinset.univ (HFin n))
      have q100 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q18 q19 _ q99
      have q101 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ (Sums.sub _ (Sums.mul_left _ 4 q20) q41) (Sums.add _ q78 (Sums.mul_left _ 2 q98)) True.intro q0)); intro i
  have d := (s.slice i).gain_bound X Y _ (m (hval i)) hr
  have g : G.res' _ (m (hval i)) ≤ G.res' _ (m (hval i+1)) :=
    by (set_option backward.isDefEq.respectTransparency false in
        have q2 := m (hval i)
        let q3 := c (hval i + 1)
        have q4 := m (hval i + 1)
        let q5 := Scale.res' G q3 q4
        have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
        let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
        let q9 := Scale.R.val (Scale.res G (c (hval i)))
        let q10 := Scale.R.val (Scale.res G q3)
        let q11 := Tropic.Op.sub q8 q9 q10
        have q12 := Tropic.spot_intro q8 ({ base := 17, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q3 - q10) fun h => Tropic.Step.one q8) (Tropic.fork q8 2 (fun h => q11) fun h => q10)) (Tropic.fork q8 5
          (Tropic.fork q8 4 (fun h => q9) fun h => Tropic.Op.sub q8 (c (hval i)) q3) (Tropic.fork q8 6 (fun h => q3) (Tropic.fork q8 7 (fun h => c (hval i)) fun h => c (hval i) - q9))) }) 2 q11 17 rfl rfl
        have q13 := Tropic.spot_intro q8 ({ base := 17, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q3 - q10) fun h => Tropic.Step.one q8) (Tropic.fork q8 2 (fun h => q11) fun h => q10)) (Tropic.fork q8 5
          (Tropic.fork q8 4 (fun h => q9) fun h => Tropic.Op.sub q8 (c (hval i)) q3) (Tropic.fork q8 6 (fun h => q3) (Tropic.fork q8 7 (fun h => c (hval i)) fun h => c (hval i) - q9))) }) 3 q10 17 rfl rfl
        have q14 := Tropic.spot_intro q8 ({ base := 17, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q3 - q10) fun h => Tropic.Step.one q8) (Tropic.fork q8 2 (fun h => q11) fun h => q10)) (Tropic.fork q8 5
          (Tropic.fork q8 4 (fun h => q9) fun h => Tropic.Op.sub q8 (c (hval i)) q3) (Tropic.fork q8 6 (fun h => q3) (Tropic.fork q8 7 (fun h => c (hval i)) fun h => c (hval i) - q9))) }) 4 q9 17 rfl rfl
        have q15 := Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 (Tropic.Op.subRow q8 q9 q10)
        have q16 := Tropic.spot_intro q8 ({ base := 17, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q3 - q10) fun h => Tropic.Step.one q8) (Tropic.fork q8 2 (fun h => q11) fun h => q10)) (Tropic.fork q8 5
          (Tropic.fork q8 4 (fun h => q9) fun h => Tropic.Op.sub q8 (c (hval i)) q3) (Tropic.fork q8 6 (fun h => q3) (Tropic.fork q8 7 (fun h => c (hval i)) fun h => c (hval i) - q9))) }) 5 (Tropic.Op.sub q8 (c (hval i)) q3) 17 rfl rfl
        have q17 := Tropic.spot_intro q8 ({ base := 17, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q3 - q10) fun h => Tropic.Step.one q8) (Tropic.fork q8 2 (fun h => q11) fun h => q10)) (Tropic.fork q8 5
          (Tropic.fork q8 4 (fun h => q9) fun h => Tropic.Op.sub q8 (c (hval i)) q3) (Tropic.fork q8 6 (fun h => q3) (Tropic.fork q8 7 (fun h => c (hval i)) fun h => c (hval i) - q9))) }) 6 q3 17 rfl rfl
        have q18 := Tropic.spot_intro q8 ({ base := 17, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q3 - q10) fun h => Tropic.Step.one q8) (Tropic.fork q8 2 (fun h => q11) fun h => q10)) (Tropic.fork q8 5
          (Tropic.fork q8 4 (fun h => q9) fun h => Tropic.Op.sub q8 (c (hval i)) q3) (Tropic.fork q8 6 (fun h => q3) (Tropic.fork q8 7 (fun h => c (hval i)) fun h => c (hval i) - q9))) }) 7 (c (hval i)) 17 rfl rfl
        have q19 := Tropic.Lin.radd _ _ _ _ q16 _ _ q17 _ _ q18 (Tropic.Op.subRow q8 (c (hval i)) q3)
        have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q19
        have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 _ _ (@Tropic.Lin.radd q8 _ _ _ (@Tropic.spot_intro q8 _ 8 _ 17 rfl rfl) q9 _ q14 _ _ q18 (@Tropic.Op.subRow q8 _ q9))) _ (@Tropic.Lin.radd q8 _ _ _
          (@Tropic.spot_intro q8 _ 0 _ 17 rfl rfl) q10 _ q13 q3 _ q17 (@Tropic.Op.subRow q8 q3 q10))
        have q22 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q21)
        have q23 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (c (hval i)) q3)) (Tropic.Op.leSub q8 (c (hval i)) q3) (mc (hval i))
        have q24 := Tropic.Lin.plus _ _ _ _ _ q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q16 q23)
        let q27 := Scale.R.val (Scale.res' G (c (hval i)) q2)
        let q28 := Scale.R.val q5
        let q32 := Tropic.Step.two q8
        have q43 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) (Tropic.Step.one q8) (q3 - q10)) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q3) q4)
        have q48 := Tropic.spot_intro q8 ({ base := 17, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q3 - q10) fun h => Tropic.Step.one q8) (Tropic.fork q8 2 (fun h => q11) fun h => q10)) (Tropic.fork q8 5
          (Tropic.fork q8 4 (fun h => q9) fun h => Tropic.Op.sub q8 (c (hval i)) q3) (Tropic.fork q8 6 (fun h => q3) (Tropic.fork q8 7 (fun h => c (hval i)) fun h => c (hval i) - q9))) }) 8 (c (hval i) - q9) 17 rfl rfl
        have q49 := Tropic.spot_intro q8 ({ base := 17, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q3 - q10) fun h => Tropic.Step.one q8) (Tropic.fork q8 2 (fun h => q11) fun h => q10)) (Tropic.fork q8 5
          (Tropic.fork q8 4 (fun h => q9) fun h => Tropic.Op.sub q8 (c (hval i)) q3) (Tropic.fork q8 6 (fun h => q3) (Tropic.fork q8 7 (fun h => c (hval i)) fun h => c (hval i) - q9))) }) 0 (q3 - q10) 17 rfl rfl
        have q57 := Tropic.spot_intro q8 ({ base := 17, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q3 - q10) fun h => Tropic.Step.one q8) (Tropic.fork q8 2 (fun h => q11) fun h => q10)) (Tropic.fork q8 5
          (Tropic.fork q8 4 (fun h => q9) fun h => Tropic.Op.sub q8 (c (hval i)) q3) (Tropic.fork q8 6 (fun h => q3) (Tropic.fork q8 7 (fun h => c (hval i)) fun h => c (hval i) - q9))) }) 1 (Tropic.Step.one q8) 17 rfl rfl
        have q59 := Tropic.checked q8 ({ base := 17, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q3 - q10) fun h => Tropic.Step.one q8) (Tropic.fork q8 2 (fun h => q11) fun h => q10)) (Tropic.fork q8 5
          (Tropic.fork q8 4 (fun h => q9) fun h => Tropic.Op.sub q8 (c (hval i)) q3) (Tropic.fork q8 6 (fun h => q3) (Tropic.fork q8 7 (fun h => c (hval i)) fun h => c (hval i) - q9))) }) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) 17 rfl rfl
        have q61 := fun (q1 : ¬Scale.res' G (c (hval i)) q2 ≤ q5) => have q31 := (fun (q26 : Tropic.Good q8 false false q11) => have q29 := (@Iff.mpr (q27 ≤ q28) (Tropic.Good q8 true true q11) (Tropic.Op.leSub q8 q9 q10)
          (Tropic.Step.of_zero _ _ true q26) :); have q30 := (Iff.mpr (@RTrop.le G (Scale.res' G (c (hval i)) q2) q5) q29 :); (q1 q30 :) :); have q39 := (fun (q35 : q27 = q28) => have q36 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _
          (@Tropic.Op.eqSub q8 q9 q10) q35) :); have q37 := (@Iff.mpr (q27 ≤ q28) (Tropic.Good q8 true true q11) (Tropic.Op.leSub q8 q9 q10) q36 :); have q38 := (Iff.mpr (@RTrop.le G (Scale.res' G (c (hval i)) q2) q5) q37 :); (q1 q38 :) :);
          have q40 := (Tropic.Op.impApp _ _ (@Scale.R.gap G (Scale.res' G (c (hval i)) q2) q5) (Iff.mpr (@Iff.refl _) q39) :); have q42 := (fun (q34 : ¬Tropic.Cmp q8 (Scale.v G) (Tropic.Step.one q8) q11) => @Iff.mp _ (¬¬Grow (Scale.v G) 1
          (q27 - q28)) (@Iff.refl _) q40 (@Iff.mpr _ _ (@Iff.refl _) q34) :); have q44 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 1 _ 17 rfl rfl) _ _ q12 (Classical.byContradiction q42) (Tropic.Step.cmp_z _ _ _ _ q43)
          (Tropic.Mag.rootMark q8 (Scale.v G)) :); have q47 := (fun (q25 : Tropic.Promo q8 false q11 (c (hval i) - q9)) => have q33 := (Tropic.Step.cmp_link _ q32 _ _ (@Tropic.Step.promo_cmp q8 q11 _ _ q25) q31 :);
          have q45 := (Tropic.Mag.plus _ _ _ _ q44 _ (@Tropic.Mag.weak q8 _ _ q32 q11 _ q12 _ _ (@Tropic.spot_intro q8 _ 8 _ 17 rfl rfl) (@Tropic.Step.promo_cmp q8 q11 _ _ q25) q31 (@Tropic.Mag.twoMark q8 _)) :);
          have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 8 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 1 _ 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) q2)) q33 _ q45
          (@Tropic.checked q8 _ _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q46 :) :); have q53 := (fun (q51 : Tropic.Good q8 true true q11) => q1 (@Iff.mpr _ _ (@RTrop.le G (Scale.res' G (c (hval i)) q2) q5) (@Iff.mpr _ _
          (Tropic.Op.leSub q8 q9 q10) q51)) :); have q55 := (fun (q6 : ¬Tropic.Promo q8 true q11 (q3 - q10)) => have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q48 q47)
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q49 q6) :); (Tropic.Lin.finish q8
          ({ base := 17, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q3 - q10) fun h => Tropic.Step.one q8) (Tropic.fork q8 2 (fun h => q11) fun h => q10)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q9) fun h =>
          Tropic.Op.sub q8 (c (hval i)) q3) (Tropic.fork q8 6 (fun h => q3) (Tropic.fork q8 7 (fun h => c (hval i)) fun h => c (hval i) - q9))) }) true q11 true (Tropic.Pack.spot (Nat.pow 17 2)) (@Tropic.spot_intro q8 _ 2 q11 17 rfl rfl)
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0))
          (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 17 0))))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q50) 0 (@Tropic.checked q8 _ _ 17 rfl rfl) q53 :) :); have q56 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q55) :);
          have q58 := (Tropic.Mag.plus _ _ _ _ q44 _ (@Tropic.Mag.weak q8 _ _ q32 q11 _ q12 _ _ q49 q56 q31 (@Tropic.Mag.twoMark q8 _)) :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ q49 _ _ q57 q43
          (Tropic.Step.cmp_link _ q32 _ _ q56 q31) _ q58 q59 :); (Tropic.Mag.finish _ _ q60 :)
        exact Classical.byContradiction q61)
  dsimp only [f,slice,atLevel] at d ⊢
  linarith only [d,mul_le_mul_of_nonneg_right g (X.fat_nonneg Y (s.U (hval i+1)))]

private theorem charge_zero (r) :
    Scale.sum (fun i => (s.slice i).charge X 0 G.mod_zero r) ≤ X.excess 0 r := by
  have h := s.excess X 0 r
  simp only [Sector.see_zero] at h
  exact h

theorem loss_bound_zero {r : G.R} (hr : 0 ≤ r) :
    s.loss X Y ≤
      16 * r * Scale.sum (fun i => X.fat Y (s.slice i).lo) +
      2 * X.excess 0 r + 2 * Y.excess 0 r := by
  apply (s.loss_bound (lc := by exact fun I => plot_fun fun J r x a => legal_auto 0 J) X Y (fun _ => 0) (fun _ => G.mod_zero) (fun _ => le_rfl) hr).trans
  exact add_le_add (add_le_add le_rfl (by gcongr; exact s.charge_zero ..))
    (by gcongr; exact s.charge_zero ..)

end Slices
end OAI.NumberTheory.RankCircuits.HX.Obj
