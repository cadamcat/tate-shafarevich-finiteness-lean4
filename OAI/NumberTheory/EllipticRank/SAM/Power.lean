-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Zig
public import OAI.NumberTheory.EllipticRank.SAM.Walk

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

variable {I J D : NSA.Obj.{0}}
variable [Testable I] [Testable J] [Testable D] [Nonempty I] [Nonempty J] [Nonempty D]

set_option maxHeartbeats 4000000 in
/-- Large constant in a variance/edge estimate improves under powering.
Movement during gossip controlled by powered edge cost (`range_gap`);
edge cost during gossip controlled by variance drop. Allow extra term F
(intended: expected expansion defect downstairs), transferring a lower bound on
defect to a lower bound on the mean of that term, modulo negligible. -/
theorem Wind.discount {k : ℕˢ} {d : G.R}
    {p : Net I J} {Y : ℕˢ → D → I → V.Flag}
    [G.Small (HFin k)] [Nonempty (HFin k)] [Testable (Trail k J)]
    (large : 32000000 ≤ G.res k)
    (w : Wind p Y k)
    (F : HFin k → D → G.R) (lF : Legal F)
    (h : ∀ i x, variance (Y (hval i) x) ≤ₐ[d]
      12 * F i x + 4000000 * edge p (Y (hval i) x)) :
    (1/48) * ravg (fun x => price (stroll k p) (Y 0 x)) ≤ₐ[d]
      ravg (fun x => ravg fun i => F i x) := by
  have lY : Legal Y := w.lic
  have b :
      ravg (fun _ : HFin k => ravg fun x => variance (Y 0 x)) ≤ₐ[d]
      24 * ravg (fun i => ravg fun x => F i x) +
      8000000 * ravg (fun i : HFin k => ravg fun x => edge p (Y (hval i) x)) +
      16 * ravg (fun i : HFin k => ravg fun x => gap (Y (hval i) x) (Y 0 x)) := by
    (suffices q0 : ∀ (i : NSA.Obj.El (HFin k)), AlmostLE d (ravg fun x => variance (Y 0 x)) (((24 * ravg fun x => F i x) + 8000000 * ravg fun x => edge p (Y (hval i) x)) + 16 * ravg fun x => gap (Y (hval i) x) (Y 0 x)) from (by
        rename_i qi1 qi2 qi3 qi4 qi5 qi6 qi7 qi8 _
        set_option backward.isDefEq.respectTransparency false in
        let q4 : (Space.{1}) := internalSpace Dyn
        have q5 := @instHFiniteOfTestable _ qi3
        have q7 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (HFin k)) (q3 : Plot q2) => @legal_auto _ _ _ (Scale.instAllLegalR G) (ravg fun x => variance (Y 0 x)) q1
        let q8 := Space.witness q4
        have q9 := @legal_fun (NSA.Obj.El (HFin k)) (fun x => Scale.R G) q4 q8 (instLawElInternalSpaceDyn (HFin k)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun x => variance (Y 0 x)) q7
        have q10 := instHFiniteHFin k
        let q11 := HDist.measure (HDist.unif (HFin k))
        have q12 := @HMeasure.slim_of_testable _ q11 (@Scale.Small.testable _ _ qi7)
        have q13 := @instModMassMeasure (HFin k) G (HDist.unif (HFin k))
        have q14 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin k)) ravg (instSummatorRElReval q11) (fun i => ravg fun x => variance (Y 0 x)) q9
        have q36 := fun (q15 : Probe) (q16 : NSA.Obj.El q15.obj → NSA.Obj.El (HFin k)) (q17 : Plot q16) => have q18 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) D q15 :); have q20 := (plot_proof (fun
          (q19 : NSA.Obj.El q15.obj) => qi3) :); have q21 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q15) q18) (fun (q19 : NSA.Obj.El q15.obj) => qi3) q20 :); have q23 := (plot_proof (fun (q22 : NSA.Obj.El q15.obj) =>
          q5) :); have q24 := (@Plot.app _ _ _ _ _ _ _ _ q21 (fun (q22 : NSA.Obj.El q15.obj) => q5) q23 :); have q26 := (plot_proof (fun (q25 : NSA.Obj.El q15.obj) => qi6) :); have q27 := (@Plot.app _ _ _ _ _ _ _ _ q24 (fun
          (q25 : NSA.Obj.El q15.obj) => qi6) q26 :); have q34 := (fun (q28 : Probe) (q29 : NSA.Obj.El (Arr q28.obj q15.obj)) (q30 : NSA.Obj.El q28.obj → NSA.Obj.El D) (q31 : Plot q30) => have q32 := (Plot.app
          (@legal_ieval_const q28.obj q15.obj q29 q28) (plot_id q28) :); have q33 := (Plot.app (lF q28) (Plot.app (Plot.asLegal q17 q28) q32) :); (Plot.app q33 q31 :) :); have q35 := (@plot_fun q15 (fun i => NSA.Obj.El D) (fun i x =>
          Scale.R G) q4 q8 (fun i => instLawElInternalSpaceDyn D) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i x => F (q16 i) x) q34 :); (Plot.app q27 q35 :)
        have q37 := @legal_fun (NSA.Obj.El (HFin k)) (fun x => Scale.R G) q4 q8 (instLawElInternalSpaceDyn (HFin k)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun x => F i x) q36
        have q38 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin k)) ravg (instSummatorRElReval q11) (fun i => ravg fun x => F i x) q37
        have q39 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 22)
        have q76 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
        have q83 := fun (q40 : Probe) (q41 : NSA.Obj.El q40.obj → NSA.Obj.El (HFin k)) (q42 : Plot q41) => have q43 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) D q40 :); have q45 := (plot_proof (fun
          (q44 : NSA.Obj.El q40.obj) => qi3) :); have q46 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q40) q43) (fun (q44 : NSA.Obj.El q40.obj) => qi3) q45 :); have q48 := (plot_proof (fun (q47 : NSA.Obj.El q40.obj) =>
          q5) :); have q49 := (@Plot.app _ _ _ _ _ _ _ _ q46 (fun (q47 : NSA.Obj.El q40.obj) => q5) q48 :); have q51 := (plot_proof (fun (q50 : NSA.Obj.El q40.obj) => qi6) :); have q52 := (@Plot.app _ _ _ _ _ _ _ _ q49 (fun
          (q50 : NSA.Obj.El q40.obj) => qi6) q51 :); have q81 := (fun (q53 : Probe) (q54 : NSA.Obj.El (Arr q53.obj q40.obj)) (q55 : NSA.Obj.El q53.obj → NSA.Obj.El D) (q56 : Plot q55) => have q57 := (@legal_auto _ _ _
          (@Obj.instAllLegal G kx C) V q53 :); have q58 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q53 :); have q59 := (Plot.app (Plot.app (@legal_edge G kx C q53) q57) q58 :); have q60 := (@legal_auto _ _ _
          (NSA.instAllLegalEl (GermKit.U.standard Type)) J q53 :); have q62 := (plot_proof (fun (q61 : NSA.Obj.El q53.obj) => qi1) :); have q63 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q59 q60) (fun (q61 : NSA.Obj.El q53.obj) => qi1) q62 :);
          have q65 := (plot_proof (fun (q64 : NSA.Obj.El q53.obj) => qi2) :); have q66 := (@Plot.app _ _ _ _ _ _ _ _ q63 (fun (q64 : NSA.Obj.El q53.obj) => qi2) q65 :); have q68 := (plot_proof (fun (q67 : NSA.Obj.El q53.obj) => qi4) :);
          have q69 := (@Plot.app _ _ _ _ _ _ _ _ q66 (fun (q67 : NSA.Obj.El q53.obj) => qi4) q68 :); have q71 := (plot_proof (fun (q70 : NSA.Obj.El q53.obj) => qi5) :); have q72 := (@Plot.app _ _ _ _ _ _ _ _ q69 (fun
          (q70 : NSA.Obj.El q53.obj) => qi5) q71 :); have q73 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Net I J)) p q53 :); have q75 := (fun (q74 : NSA.Obj.El q53.obj) => @hval._proof_1 k (q41 (ieval q54 q74)) :);
          have q77 := (@legal_auto _ _ _ q76 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) q53 :); have q78 := (Plot.app (@legal_ieval_const q53.obj q40.obj q54 q53) (plot_id q53) :);
          have q79 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) q77 (Plot.app (Plot.asLegal q42 q53) q78) :); have q80 := (@Plot.app _ _ _ _ _ _ _ _ (lY q53) (fun i => hval (q41 (ieval q54 i)))
          (@Transfer.Prog.plot_read _ _ _ _ _ _ q75 q79) :); (Plot.app (Plot.app q72 q73) (Plot.app q80 q56) :) :); have q82 := (@plot_fun q40 (fun i => NSA.Obj.El D) (fun i x => Scale.R G) q4 q8 (fun i => instLawElInternalSpaceDyn D)
          (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i x => edge p (Y (hval (q41 i)) x)) q81 :); (Plot.app q52 q82 :)
        have q84 := @legal_fun (NSA.Obj.El (HFin k)) (fun x => Scale.R G) q4 q8 (instLawElInternalSpaceDyn (HFin k)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun x => edge p (Y (hval i) x)) q83
        have q85 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin k)) ravg (instSummatorRElReval q11) (fun i => ravg fun x => edge p (Y (hval i) x)) q84
        have q86 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 7999998)
        have q87 := Sums.add _ (Sums.mul_left _ 24 q38) (Sums.mul_left _ 8000000 q85)
        have q124 := fun (q88 : Probe) (q89 : NSA.Obj.El q88.obj → NSA.Obj.El (HFin k)) (q90 : Plot q89) => have q91 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) D q88 :); have q93 := (plot_proof (fun
          (q92 : NSA.Obj.El q88.obj) => qi3) :); have q94 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q88) q91) (fun (q92 : NSA.Obj.El q88.obj) => qi3) q93 :); have q96 := (plot_proof (fun (q95 : NSA.Obj.El q88.obj) =>
          q5) :); have q97 := (@Plot.app _ _ _ _ _ _ _ _ q94 (fun (q95 : NSA.Obj.El q88.obj) => q5) q96 :); have q99 := (plot_proof (fun (q98 : NSA.Obj.El q88.obj) => qi6) :); have q100 := (@Plot.app _ _ _ _ _ _ _ _ q97 (fun
          (q98 : NSA.Obj.El q88.obj) => qi6) q99 :); have q122 := (fun (q101 : Probe) (q102 : NSA.Obj.El (Arr q101.obj q88.obj)) (q103 : NSA.Obj.El q101.obj → NSA.Obj.El D) (q104 : Plot q103) => have q105 := (@legal_auto _ _ _
          (@Obj.instAllLegal G kx C) V q101 :); have q106 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q101 :); have q107 := (Plot.app (Plot.app (@legal_gap G kx C q101) q105) q106 :); have q109 := (plot_proof (fun
          (q108 : NSA.Obj.El q101.obj) => qi1) :); have q110 := (@Plot.app _ _ _ _ _ _ _ _ q107 (fun (q108 : NSA.Obj.El q101.obj) => qi1) q109 :); have q112 := (plot_proof (fun (q111 : NSA.Obj.El q101.obj) => qi4) :);
          have q113 := (@Plot.app _ _ _ _ _ _ _ _ q110 (fun (q111 : NSA.Obj.El q101.obj) => qi4) q112 :); have q115 := (fun (q114 : NSA.Obj.El q101.obj) => @hval._proof_1 k (q89 (ieval q102 q114)) :); have q116 := (@legal_auto _ _ _ q76
          (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) q101 :); have q117 := (Plot.app (@legal_ieval_const q101.obj q88.obj q102 q101) (plot_id q101) :); have q118 := (Transfer.Prog.plot_push _ (fun ρ =>
          Fin ρ.2) q116 (Plot.app (Plot.asLegal q90 q101) q117) :); have q119 := (@Plot.app _ _ _ _ _ _ _ _ (lY q101) (fun i => hval (q89 (ieval q102 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q115 q118) :); have q120 := (@legal_auto _ _ _
          (NSA.instAllLegalEl (fixed ℕ)) 0 q101 :); (Plot.app (Plot.app q113 (Plot.app q119 q104)) (Plot.app (Plot.app (lY q101) q120) q104) :) :); have q123 := (@plot_fun q88 (fun i => NSA.Obj.El D) (fun i x => Scale.R G) q4 q8 (fun i =>
          instLawElInternalSpaceDyn D) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i x => gap (Y (hval (q89 i)) x) (Y 0 x)) q122 :); (Plot.app q100 q123 :)
        have q125 := @legal_fun (NSA.Obj.El (HFin k)) (fun x => Scale.R G) q4 q8 (instLawElInternalSpaceDyn (HFin k)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun x => gap (Y (hval i) x) (Y 0 x)) q124
        have q126 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin k)) ravg (instSummatorRElReval q11) (fun i => ravg fun x => gap (Y (hval i) x) (Y 0 x)) q125
        have q127 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
        have q128 := @Grow.refl (Scale.R G) Scale.instFieldR Scale.instLinearOrderR d 1
        have q129 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q12 q13 _ (@instSupportSupp (HFin k) q11)
        have q130 := @Scale.instIsStrictOrderedRingR G
        have q131 := @instDisplayRElRexpectOfNat _ G _ q12
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostLEOfDisplay ravg false d) _ _ _ _ q14 (Sums.add _ q87 (Sums.mul_left _ 16 q126)) q128 q0)); intro i; 
                        (suffices q0 : ∀ (i_1 : NSA.Obj.El D), AlmostLE d (variance (Y 0 i_1)) (24 * F i i_1 + 8000000 * edge p (Y (hval i) i_1) + 16 * gap (Y (hval i) i_1) (Y 0 i_1)) from (by
                            rename_i qi1 qi2 qi3 qi4 qi5 qi6 _ _ _
                            set_option backward.isDefEq.respectTransparency false in
                            let q4 : (Space.{1}) := internalSpace Dyn
                            have q15 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El D) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q1 :); have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                              (GermKit.U.standard Type)) I q1 :); have q7 := (Plot.app (Plot.app (@legal_variance G kx C q1) q5) q6 :); have q9 := (@Plot.app _ _ _ _ _ _ _ _ q7 (fun (q8 : NSA.Obj.El q1.obj) => qi1) (plot_proof (fun
                              (q8 : NSA.Obj.El q1.obj) => qi1)) :); have q11 := (plot_proof (fun (q10 : NSA.Obj.El q1.obj) => qi4) :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ q9 (fun (q10 : NSA.Obj.El q1.obj) => qi4) q11 :);
                              have q13 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 0 q1 :); (Plot.app q12 (Plot.app (Plot.app (lY q1) q13) q3) :)
                            let q16 := Space.witness q4
                            have q17 := @legal_fun (NSA.Obj.El D) (fun x => Scale.R G) q4 q16 (instLawElInternalSpaceDyn D) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => variance (Y 0 i)) q15
                            have q18 := @instHFiniteOfTestable _ qi3
                            let q19 := HDist.measure (HDist.unif D)
                            have q20 := @HMeasure.slim_of_testable _ q19 qi3
                            have q21 := @instModMassMeasure D G (HDist.unif D)
                            have q22 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El D) ravg (instSummatorRElReval q19) (fun i => variance (Y 0 i)) q17
                            have q27 := fun (q23 : Probe) (q24 : NSA.Obj.El q23.obj → NSA.Obj.El D) (q25 : Plot q24) => have q26 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFin k)) i q23 :); (Plot.app (Plot.app (lF q23) q26) q25 :)
                            have q28 := @legal_fun (NSA.Obj.El D) (fun x => Scale.R G) q4 q16 (instLawElInternalSpaceDyn D) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => F i i_1) q27
                            have q29 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El D) ravg (instSummatorRElReval q19) (fun i_1 => F i i_1) q28
                            have q30 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 22)
                            have q53 := fun (q31 : Probe) (q32 : NSA.Obj.El q31.obj → NSA.Obj.El D) (q33 : Plot q32) => have q34 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q31 :); have q35 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                              (GermKit.U.standard Type)) I q31 :); have q36 := (Plot.app (Plot.app (@legal_edge G kx C q31) q34) q35 :); have q37 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) J q31 :);
                              have q39 := (plot_proof (fun (q38 : NSA.Obj.El q31.obj) => qi1) :); have q40 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q36 q37) (fun (q38 : NSA.Obj.El q31.obj) => qi1) q39 :); have q42 := (plot_proof (fun
                              (q41 : NSA.Obj.El q31.obj) => qi2) :); have q43 := (@Plot.app _ _ _ _ _ _ _ _ q40 (fun (q41 : NSA.Obj.El q31.obj) => qi2) q42 :); have q45 := (plot_proof (fun (q44 : NSA.Obj.El q31.obj) => qi4) :);
                              have q46 := (@Plot.app _ _ _ _ _ _ _ _ q43 (fun (q44 : NSA.Obj.El q31.obj) => qi4) q45 :); have q48 := (plot_proof (fun (q47 : NSA.Obj.El q31.obj) => qi5) :); have q49 := (@Plot.app _ _ _ _ _ _ _ _ q46 (fun
                              (q47 : NSA.Obj.El q31.obj) => qi5) q48 :); have q50 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Net I J)) p q31 :); have q51 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval i) q31 :);
                              (Plot.app (Plot.app q49 q50) (Plot.app (Plot.app (lY q31) q51) q33) :)
                            have q54 := @legal_fun (NSA.Obj.El D) (fun x => Scale.R G) q4 q16 (instLawElInternalSpaceDyn D) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => edge p (Y (hval i) i_1)) q53
                            have q55 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El D) ravg (instSummatorRElReval q19) (fun i_1 => edge p (Y (hval i) i_1)) q54
                            have q56 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 7999998)
                            have q57 := Sums.add _ (Sums.mul_left _ 24 q29) (Sums.mul_left _ 8000000 q55)
                            have q74 := fun (q58 : Probe) (q59 : NSA.Obj.El q58.obj → NSA.Obj.El D) (q60 : Plot q59) => have q61 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q58 :); have q62 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                              (GermKit.U.standard Type)) I q58 :); have q63 := (Plot.app (Plot.app (@legal_gap G kx C q58) q61) q62 :); have q65 := (plot_proof (fun (q64 : NSA.Obj.El q58.obj) => qi1) :);
                              have q66 := (@Plot.app _ _ _ _ _ _ _ _ q63 (fun (q64 : NSA.Obj.El q58.obj) => qi1) q65 :); have q68 := (plot_proof (fun (q67 : NSA.Obj.El q58.obj) => qi4) :); have q69 := (@Plot.app _ _ _ _ _ _ _ _ q66 (fun
                              (q67 : NSA.Obj.El q58.obj) => qi4) q68 :); have q70 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval i) q58 :); have q71 := (Plot.app q69 (Plot.app (Plot.app (lY q58) q70) q60) :);
                              have q72 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 0 q58 :); (Plot.app q71 (Plot.app (Plot.app (lY q58) q72) q60) :)
                            have q75 := @legal_fun (NSA.Obj.El D) (fun x => Scale.R G) q4 q16 (instLawElInternalSpaceDyn D) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => gap (Y (hval i) i_1) (Y 0 i_1)) q74
                            have q76 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El D) ravg (instSummatorRElReval q19) (fun i_1 => gap (Y (hval i) i_1) (Y 0 i_1)) q75
                            have q77 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
                            have q78 := @Grow.refl (Scale.R G) Scale.instFieldR Scale.instLinearOrderR d 1
                            have q79 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q20 q21 _ (@instSupportSupp D q19)
                            have q80 := @Scale.instIsStrictOrderedRingR G
                            have q81 := @instDisplayRElRexpectOfNat _ G _ q20
                            exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostLEOfDisplay ravg false d) _ _ _ _ q22 (Sums.add _ q57 (Sums.mul_left _ 16 q76)) q78 q0)); intro x
    have u := variance_slack (lF := by exact fun I_1 => Plot.app (Plot.app (lY I_1) (legal_auto 0 I_1)) (legal_auto x I_1)) (lH := by exact fun I_1 => Plot.app (Plot.app (lY I_1) (legal_auto (hval i) I_1)) (legal_auto x I_1)) (Y 0 x) (Y
      (hval i) x) (a:=1/2) (by norm_num)
    rw [gap_comm (Y 0 x)] at u
    norm_num at u
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 _ qi3 qi4 _ _ _ _
     let q2 := variance (Y 0 x)
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 22)
     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 7999998)
     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
     let q6 := 24 * F i x + 8000000 * edge p (Y (hval i) x) + 16 * gap (Y (hval i) x) (Y 0 x)
     have q7 := @Scale.instIsStrictOrderedRingR G
     let q8 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q7 }
     let q9 := Tropic.Step.one q8
     have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 10)
     have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3999998)
     let q12 := max (variance (Y (hval i) x) - (12 * F i x + 4000000 * edge p (Y (hval i) x))) 0
     have q13 := @Iff.mp _ (¬Tropic.Cmp q8 d q9 q12) (@Iff.refl _) (h i x)
     let q15 := q2 - q6
     let q16 := max q15 0
     let q17 := Tropic.Op.sub q8 q16 (Tropic.Step.zero q8)
     have q18 := Tropic.Op.scaleMul q8 24 (F i x) (24 * F i x) 1 24 rfl (Tropic.Op.castRow q8 24)
     have q19 := Mathlib.Meta.NormNum.instAtLeastTwo 0
     let q20 : (Scale.R G) := 1 / 2
     have q21 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q22 : (Tropic.Basis q8) := { base := 16000177, env := Tropic.fork q8 13 (Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q12) (Tropic.fork q8 1 (fun h => q9) fun h => q16)) (Tropic.fork q8 4 (Tropic.fork q8 3
                                        (fun h => q17) fun h => 24 * F i x) (Tropic.fork q8 5 (fun h => F i x) fun h => 8000000 * edge p (Y (hval i) x)))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h => edge p (Y (hval i) x))
                                        (Tropic.fork q8 8 (fun h => 24 * F i x + 8000000 * edge p (Y (hval i) x)) fun h => 16 * gap (Y (hval i) x) (Y 0 x))) (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => gap (Y (hval i) x) (Y 0 x))
                                        fun h => q6) (Tropic.fork q8 12 (fun h => q15) fun h => q2)))) (Tropic.fork q8 20 (Tropic.fork q8 16 (Tropic.fork q8 14 (fun h => Tropic.Op.sub q8 q16 q15) (Tropic.fork q8 15 (fun h =>
       Tropic.Step.zero q8) fun h => 12 * F i x)) (Tropic.fork q8 18 (Tropic.fork q8 17 (fun h => 4000000 * edge p (Y (hval i) x)) fun h => 12 * F i x + 4000000 * edge p (Y (hval i) x)) (Tropic.fork q8 19 (fun h => variance (Y
       (hval i) x) - (12 * F i x + 4000000 * edge p (Y (hval i) x))) fun h => variance (Y (hval i) x)))) (Tropic.fork q8 24 (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => Tropic.Op.sub q8 q12 (variance (Y
       (hval i) x) - (12 * F i x + 4000000 * edge p (Y (hval i) x)))) fun h => q20 * q2) (Tropic.fork q8 23 (fun h => variance (Y (hval i) x) + q20 * q2) fun h => 2 * gap (Y (hval i) x) (Y 0 x))) (Tropic.fork q8 26 (Tropic.fork q8 25
       (fun h => 2 * gap (Y (hval i) x) (Y 0 x) + 2 * gap (Y (hval i) x) (Y 0 x)) fun h => 2 * (2 * gap (Y (hval i) x) (Y 0 x) + 2 * gap (Y (hval i) x) (Y 0 x))) (Tropic.fork q8 27 (fun h => variance (Y (hval i) x) + q20 * q2 + 2 * (2 * gap
       (Y (hval i) x) (Y 0 x) + 2 * gap (Y (hval i) x) (Y 0 x))) fun h => Tropic.Op.sub q8 q2 (variance (Y (hval i) x) + q20 * q2 + 2 * (2 * gap (Y (hval i) x) (Y 0 x) + 2 * gap (Y (hval i) x) (Y 0 x))))))) }
     have q23 := Tropic.spot_intro q8 q22 4 (24 * F i x) 16000177 rfl rfl
     have q24 := Tropic.spot_intro q8 q22 5 (F i x) 16000177 rfl rfl
     have q25 := Tropic.spot_intro q8 q22 7 (edge p (Y (hval i) x)) 16000177 rfl rfl
     have q26 := Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro q8 q22 6 _ 16000177 rfl rfl) _ _ q25 _ _ (@Tropic.Op.scaleMul q8 _ _ _ 1 8000000 rfl (@Tropic.Op.castRow q8 8000000))
     have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rscale _ _ _ _ q23 _ _ q24 _ _ q18) _ q26
     have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q8 q22 _ _ (@Tropic.spot_intro q8 q22 9 _ 16000177 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 10 _ 16000177 rfl rfl) 1 16 (@Tropic.Op.scaleMul q8 _ _ _ 1 16 rfl
       (@Tropic.Op.castRow q8 16))) _ (@Tropic.Lin.rzNeg q8 q22 _ (@Tropic.Lin.radd q8 q22 _ _ (@Tropic.spot_intro q8 q22 8 _ 16000177 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 9 _ 16000177 rfl rfl) q6 _
       (@Tropic.spot_intro q8 q22 11 q6 16000177 rfl rfl) rfl))
     have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q22 _ (@Tropic.Lin.radd q8 q22 _ _ q23 _ _ (@Tropic.spot_intro q8 q22 6 _ 16000177 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 8 _ 16000177 rfl rfl) rfl)) _ q28
     have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q22 _ (@Tropic.Lin.radd q8 q22 q15 _ (@Tropic.spot_intro q8 q22 12 q15 16000177 rfl rfl) q6 _ (@Tropic.spot_intro q8 q22 11 q6 16000177 rfl rfl) q2 _
       (@Tropic.spot_intro q8 q22 13 q2 16000177 rfl rfl) (@Tropic.Op.subRow q8 q2 q6))) _ (@Tropic.Lin.radd q8 q22 _ _ (@Tropic.spot_intro q8 q22 14 _ 16000177 rfl rfl) q15 _ (@Tropic.spot_intro q8 q22 12 q15 16000177 rfl rfl) q16 _
       (@Tropic.spot_intro q8 q22 2 q16 16000177 rfl rfl) (@Tropic.Op.subRow q8 q16 q15))
     have q31 := Tropic.spot_intro q8 q22 16 (12 * F i x) 16000177 rfl rfl
     have q32 := Tropic.Op.scaleMul q8 12 (F i x) (12 * F i x) 1 12 rfl (Tropic.Op.castRow q8 12)
     have q33 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q31 _ _ q24 _ _ q32)
     have q34 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q8 q22 _ _ (@Tropic.spot_intro q8 q22 17 _ 16000177 rfl rfl) _ _ q25 1 4000000 (@Tropic.Op.scaleMul q8 _ _ _ 1 4000000 rfl (@Tropic.Op.castRow q8 4000000)))
     have q35 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q33 2) _ (Tropic.Lin.rzTimes _ _ _ q34 2)
     have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q22 _ (@Tropic.Lin.radd q8 q22 q17 _ (@Tropic.spot_intro q8 q22 3 q17 16000177 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 15 _ 16000177 rfl rfl) q16 _
       (@Tropic.spot_intro q8 q22 2 q16 16000177 rfl rfl) (@Tropic.Op.subRow q8 q16 _))) _ q35
     have q37 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q27 _ q29) _ (Tropic.Lin.rzPlus _ _ _ q30 _ q36)
     have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q8 q22 _ (@Tropic.Lin.radd q8 q22 _ _ q31 _ _ (@Tropic.spot_intro q8 q22 17 _ 16000177 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 18 _ 16000177 rfl rfl) rfl) 2) _
       (@Tropic.Lin.rzTimes q8 q22 _ (@Tropic.Lin.radd q8 q22 _ _ (@Tropic.spot_intro q8 q22 19 _ 16000177 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 18 _ 16000177 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 20 _ 16000177 rfl rfl)
       (@Tropic.Op.subRow q8 _ _)) 2)
     have q39 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q8 q22 _ (@Tropic.Lin.radd q8 q22 _ _ (@Tropic.spot_intro q8 q22 21 _ 16000177 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 19 _ 16000177 rfl rfl) q12 _
       (@Tropic.spot_intro q8 q22 0 q12 16000177 rfl rfl) (@Tropic.Op.subRow q8 q12 _))) 2
     have q40 := Tropic.Op.scaleMul _ _ _ q20 _ _ (Tropic.Op.divRow q8 q9 2) (Tropic.Op.oneRow q8)
     have q41 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q8 2)
     have q42 := Tropic.Op.scaleMul q8 q20 q2 (q20 * q2) 2 1 rfl (Tropic.Op.chain _ q20 _ 1 1 _ _ q40 q41)
     have q43 := Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro q8 q22 22 _ 16000177 rfl rfl) _ _ (Tropic.spot_intro q8 q22 13 q2 16000177 rfl rfl) _ _ q42
     have q44 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q43) _ (@Tropic.Lin.rzTimes q8 q22 _ (@Tropic.Lin.radd q8 q22 _ _ (@Tropic.spot_intro q8 q22 20 _ 16000177 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 22 _ 16000177 rfl rfl) _ _
       (@Tropic.spot_intro q8 q22 23 _ 16000177 rfl rfl) rfl) 2)
     have q45 := Tropic.Lin.rzPlus _ _ _ q38 _ (Tropic.Lin.rzPlus _ _ _ q39 _ q44)
     have q46 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q8 q22 _ (@Tropic.Lin.rscale q8 q22 _ _ (@Tropic.spot_intro q8 q22 24 _ 16000177 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 10 _ 16000177 rfl rfl) 1 2
       (@Tropic.Op.scaleMul q8 _ _ _ 1 2 rfl (Tropic.Op.castRow q8 2)))) 8
     have q47 := Tropic.Lin.rzPlus _ _ _ q46 _ (@Tropic.Lin.rzTimes q8 q22 _ (@Tropic.Lin.radd q8 q22 _ _ (@Tropic.spot_intro q8 q22 24 _ 16000177 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 24 _ 16000177 rfl rfl) _ _
       (@Tropic.spot_intro q8 q22 25 _ 16000177 rfl rfl) rfl) 4)
     have q48 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q8 q22 _ (@Tropic.Lin.rscale q8 q22 _ _ (@Tropic.spot_intro q8 q22 26 _ 16000177 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 25 _ 16000177 rfl rfl) 1 2
       (@Tropic.Op.scaleMul q8 _ _ _ 1 2 rfl (Tropic.Op.castRow q8 2)))) 2
     have q49 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q8 q22 _ (@Tropic.Lin.radd q8 q22 _ _ (@Tropic.spot_intro q8 q22 23 _ 16000177 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 26 _ 16000177 rfl rfl) _ _
       (@Tropic.spot_intro q8 q22 27 _ 16000177 rfl rfl) rfl) 2) _ (@Tropic.Lin.rzTimes q8 q22 _ (@Tropic.Lin.radd q8 q22 _ _ (@Tropic.spot_intro q8 q22 28 _ 16000177 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 27 _ 16000177 rfl rfl) q2 _
       (Tropic.spot_intro q8 q22 13 q2 16000177 rfl rfl) (@Tropic.Op.subRow q8 q2 _)) 2)
     have q50 := Tropic.Lin.rzPlus _ _ _ q47 _ (Tropic.Lin.rzPlus _ _ _ q48 _ q49)
     have q51 := Tropic.Lin.rzPlus _ _ _ q37 _ (Tropic.Lin.rzPlus _ _ _ q45 _ q50)
     have q52 := Tropic.spot_intro q8 q22 15 (Tropic.Step.zero q8) 16000177 rfl rfl
     have q53 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) (Tropic.Step.zero q8))
     let q56 := Tropic.Step.two q8
     have q57 := Tropic.Lin.ofZero _ _ false q16 _ (@Tropic.Lin.rzNeg q8 q22 _ (@Tropic.Lin.radd q8 q22 q17 _ (@Tropic.spot_intro q8 q22 3 q17 16000177 rfl rfl) _ _ q52 q16 _ (Tropic.spot_intro q8 q22 2 q16 16000177 rfl rfl)
       (@Tropic.Op.subRow q8 q16 _)))
     have q58 := Tropic.Lin.ofGood _ _ false q16 false _ _ q52 rfl
     have q75 := Tropic.Lin.ofGood _ _ true q17 false _ _ (@Tropic.spot_intro q8 q22 21 _ 16000177 rfl rfl) (@Tropic.Op.maxX q8 _ _)
     have q76 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 16000177 21)) q75 2
     have q77 := Tropic.spot_intro q8 q22 28 (Tropic.Op.sub q8 q2 (variance (Y (hval i) x) + q20 * q2 + 2 * (2 * gap (Y (hval i) x) (Y 0 x) + 2 * gap (Y (hval i) x) (Y 0 x)))) 16000177 rfl rfl
     have q78 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q2 (variance (Y (hval i) x) + q20 * q2 + 2 * (2 * gap (Y (hval i) x) (Y 0 x) + 2 * gap (Y (hval i) x) (Y 0 x))))) (@Tropic.Op.leSub q8 q2 _) u
     have q79 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16000177 28))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q77 q78) 2
     have q91 := Tropic.checked q8 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16000177 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16000177 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 16000177 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16000177 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16000177 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16000177 2))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16000177 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16000177 3))))))) 16000177 rfl rfl
     have q93 := fun (q1 : ¬AlmostLE d q2 q6) => have q62 := (fun (q61 : ¬Tropic.Cmp q8 d q9 q16) => q1 (@Iff.mpr _ _ (@Iff.refl _) q61) :); have q63 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q62)
       (Tropic.Step.cmp_z _ _ _ _ q13) :); have q65 := (fun (q55 : ¬Tropic.Cmp q8 q56 q16 q17) => have q59 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 3 q17 16000177 rfl rfl) q55 :);
       have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 16000177 15)) q58 (Tropic.Pack.spot (Nat.pow 16000177 3)) q59 :); (Tropic.Lin.finish q8 q22 false q16 false (Tropic.Pack.spot (Nat.pow 16000177 2))
       (Tropic.spot_intro q8 q22 2 q16 16000177 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16000177 3)) (Tropic.Pack.spot (Nat.pow 16000177 15))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 16000177 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16000177 15)) (Tropic.Pack.spot (Nat.pow 16000177 3)))) (Tropic.Lin.plus _ _ _ _ _ q57 _ q60) 0
       (@Tropic.checked q8 q22 _ 16000177 rfl rfl) q63 :) :); have q68 := (fun (q54 : ¬Tropic.Good q8 false false (Tropic.Op.sub q8 q16 q15)) => have q66 := (Tropic.Op.maxComp q8 q15 (Tropic.Step.zero q8) q54 :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q65) q63 q66 :) :); have q69 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q68) :); have q70 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _
       (@Tropic.spot_intro q8 q22 14 _ 16000177 rfl rfl) q69 :); have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 16000177 15)) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q52 q53) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 16000177 14))) q70 :); have q72 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q51) _ q71 :); have q84 := (fun (q81 : Tropic.Good q8 true true q17) => have q82 := (Tropic.Step.sign_zero _ q17
       (Tropic.Op.maxY q8 q15 (Tropic.Step.zero q8)) q81 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q65) q63 q82 :) :); have q86 := (fun (q14 : ¬Tropic.Promo q8 true q17 q12) =>
       have q73 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q12 16000177 rfl rfl) q14 :); have q74 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16000177 0))) q73 2 :);
       have q80 := (Tropic.Lin.plus _ _ _ _ _ q74 _ (Tropic.Lin.plus _ _ _ _ _ q76 _ q79) :); (Tropic.Lin.finish q8 q22 true q17 true (Tropic.Pack.spot (Nat.pow 16000177 3)) (@Tropic.spot_intro q8 _ 3 q17 16000177 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16000177 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 16000177 5)) 24))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16000177 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16000177 7)) 8000000)))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16000177 4)) (Tropic.Pack.spot (Nat.pow 16000177 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16000177 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 16000177 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16000177 10)) 16))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16000177 8))
       (Tropic.Pack.spot (Nat.pow 16000177 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16000177 11)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 16000177 12)) (Tropic.Pack.spot (Nat.pow 16000177 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16000177 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16000177 14)) (Tropic.Pack.spot
       (Nat.pow 16000177 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16000177 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16000177 3)) (Tropic.Pack.spot
       (Nat.pow 16000177 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16000177 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16000177 16)) 1)
       (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16000177 5)) 12)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16000177 17)) 1) (Tropic.Pack.swap
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16000177 7)) 4000000)))) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16000177 16))
       (Tropic.Pack.spot (Nat.pow 16000177 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16000177 18)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16000177 19)) (Tropic.Pack.spot
       (Nat.pow 16000177 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16000177 20)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16000177 21))
       (Tropic.Pack.spot (Nat.pow 16000177 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16000177 0))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16000177 22)) 2)
       (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16000177 13)) 1)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16000177 20)) (Tropic.Pack.spot (Nat.pow 16000177 22)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16000177 23)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16000177 24)) 1)
       (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16000177 10)) 2)))) 8) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16000177 24)) (Tropic.Pack.spot (Nat.pow 16000177 24)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16000177 25)))) 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16000177 26)) 1) (Tropic.Pack.swap
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16000177 25)) 2)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16000177 23)) (Tropic.Pack.spot (Nat.pow 16000177 26)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16000177 27)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16000177 28)) (Tropic.Pack.spot (Nat.pow 16000177 27))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 16000177 13)))) 2)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16000177 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16000177 14))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 16000177 0))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16000177 21)) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16000177 28))) 2))))
       (Tropic.Lin.plus _ _ _ _ _ q72 _ q80) 0 (@Tropic.checked q8 q22 _ 16000177 rfl rfl) q84 :) :); have q87 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q86) :); have q88 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q65) q63 :); have q89 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 1 q9 16000177 rfl rfl) _ _ (Tropic.spot_intro q8 q22 2 q16 16000177 rfl rfl) (Classical.byContradiction q62)
       (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.rootMark q8 d) :); have q90 := (Tropic.Mag.plus _ _ _ _ q89 _ (@Tropic.Mag.plus q8 q22 d _ (@Tropic.Mag.weak q8 q22 d q56 q16 _ (Tropic.spot_intro q8 q22 2 q16 16000177 rfl rfl) q17 _
       (Tropic.spot_intro q8 q22 3 q17 16000177 rfl rfl) (Classical.byContradiction q65) q63 (@Tropic.Mag.twoMark q8 d)) _ (@Tropic.Mag.weak q8 q22 d q56 q17 _ (Tropic.spot_intro q8 q22 3 q17 16000177 rfl rfl) q12 _
       (Tropic.spot_intro q8 q22 0 q12 16000177 rfl rfl) q87 q88 (@Tropic.Mag.twoMark q8 d))) :); have q92 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q12 16000177 rfl rfl) _ _
       (Tropic.spot_intro q8 q22 1 q9 16000177 rfl rfl) q13 (Tropic.Step.cmp_link _ q56 _ _ q87 q88) _ q90 q91 :); (Tropic.Mag.finish _ _ q92 :)
     exact Classical.byContradiction q93)
  rw [ravg_const] at b
  have z :
      32000000 * ravg (fun i : HFin k => ravg fun x => edge p (Y (hval i) x)) ≤
      2 * ravg (fun x => variance (Y 0 x)) := by
    apply le_trans _ (w.range_drop (by (set_option backward.isDefEq.respectTransparency false in
                                        have q2 := @Scale.instIsStrictOrderedRingR G
                                        let q3 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 }
                                        let q4 := Tropic.Step.one q3
                                        have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 31999998)
                                        have q6 := Tropic.spot_intro q3 ({ base := 64000007, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 32000000) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 32000000 (Scale.res G
                                          (hnatCast k))) fun h => Scale.res G (hnatCast k)) }) 0 32000000 64000007 rfl rfl
                                        have q7 := Tropic.spot_intro q3 ({ base := 64000007, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 32000000) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 32000000 (Scale.res G
                                          (hnatCast k))) fun h => Scale.res G (hnatCast k)) }) 1 q4 64000007 rfl rfl
                                        have q8 := Tropic.Lin.rscale _ _ _ _ q6 _ _ q7 _ _ (Tropic.Op.castRow q3 32000000)
                                        have q9 := Tropic.Op.subRow q3 32000000 (Scale.res G (hnatCast k))
                                        have q10 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 2 _ 64000007 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 3 _ 64000007 rfl rfl) _ _ q6 q9
                                        have q11 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q8 _ q10)
                                        have q14 := Tropic.spot_intro q3 ({ base := 64000007, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 32000000) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 32000000 (Scale.res G
                                          (hnatCast k))) fun h => Scale.res G (hnatCast k)) }) 3 (Scale.res G (hnatCast k)) 64000007 rfl rfl
                                        have q16 := Tropic.spot_intro q3 ({ base := 64000007, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 32000000) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 32000000 (Scale.res G
                                          (hnatCast k))) fun h => Scale.res G (hnatCast k)) }) 2 (Tropic.Op.sub q3 32000000 (Scale.res G (hnatCast k))) 64000007 rfl rfl
                                        have q17 := Tropic.Op.leSub q3 32000000 (Scale.res G (hnatCast k))
                                        have q18 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 32000000 (Scale.res G (hnatCast k)))) q17 large
                                        have q21 := fun (q1 : ¬0 < Scale.res G (hnatCast k)) => have q13 := (fun (q12 : ¬Tropic.Good q3 true true (Scale.res G (hnatCast k))) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q3 _ _) q12) :);
                                          have q15 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q14 (Classical.byContradiction q13) :); have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 64000007 3))) q15
                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 64000007 2))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q16 q18) :);
                                          (Tropic.Lin.finish q3 ({ base := 64000007, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 32000000) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 32000000 (Scale.res G
                                             (hnatCast k))) fun h => Scale.res G (hnatCast k)) }) true q4 true (Tropic.Pack.spot (Nat.pow 64000007 1)) (@Tropic.spot_intro _ _ 1 _ 64000007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 64000007 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 64000007 1)) 32000000))) (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 64000007 2)) (Tropic.Pack.spot (Nat.pow 64000007 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 64000007 0))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 64000007 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 64000007 2))))) (Tropic.Lin.plus _ _ _ _ _ q11 _ q19) 31999999 (@Tropic.checked q3 _ _ 64000007 rfl rfl)
                                             (Tropic.Step.pos_one q3) :)
                                        exact Classical.byContradiction q21)))
    apply mul_le_mul_of_nonneg_right large
    (suffices q0 : ∀ (i : NSA.Obj.El (HFin k)), 0 ≤ ravg fun x => edge p (Y (hval i) x) from (by
        rename_i qi1 qi2 qi3 qi4 qi5 qi6 qi7 qi8 _
        set_option backward.isDefEq.respectTransparency false in
        have q1 := instHFiniteHFin k
        let q2 := HDist.measure (HDist.unif (HFin k))
        have q3 := @HMeasure.slim_of_testable _ q2 (@Scale.Small.testable _ _ qi7)
        have q4 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q3) 0 rfl
        have q40 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
        have q47 := fun (q5 : Probe) (q6 : NSA.Obj.El q5.obj → NSA.Obj.El (HFin k)) (q7 : Plot q6) => have q8 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) D q5 :); have q10 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
          (@legal_ravg.{0} G q5) q8) (fun (q9 : NSA.Obj.El q5.obj) => qi3) (plot_proof (fun (q9 : NSA.Obj.El q5.obj) => qi3)) :); have q12 := (fun (q11 : NSA.Obj.El q5.obj) => @instHFiniteOfTestable _ qi3 :);
          have q13 := (@Plot.app _ _ _ _ _ _ _ _ q10 q12 (plot_proof q12) :); have q15 := (plot_proof (fun (q14 : NSA.Obj.El q5.obj) => qi6) :); have q16 := (@Plot.app _ _ _ _ _ _ _ _ q13 (fun (q14 : NSA.Obj.El q5.obj) => qi6) q15 :);
          have q45 := (fun (q17 : Probe) (q18 : NSA.Obj.El (Arr q17.obj q5.obj)) (q19 : NSA.Obj.El q17.obj → NSA.Obj.El D) (q20 : Plot q19) => have q21 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q17 :);
          have q22 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q17 :); have q23 := (Plot.app (Plot.app (@legal_edge G kx C q17) q21) q22 :); have q24 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (GermKit.U.standard Type)) J q17 :); have q26 := (plot_proof (fun (q25 : NSA.Obj.El q17.obj) => qi1) :); have q27 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q23 q24) (fun (q25 : NSA.Obj.El q17.obj) => qi1) q26 :);
          have q29 := (plot_proof (fun (q28 : NSA.Obj.El q17.obj) => qi2) :); have q30 := (@Plot.app _ _ _ _ _ _ _ _ q27 (fun (q28 : NSA.Obj.El q17.obj) => qi2) q29 :); have q32 := (plot_proof (fun (q31 : NSA.Obj.El q17.obj) => qi4) :);
          have q33 := (@Plot.app _ _ _ _ _ _ _ _ q30 (fun (q31 : NSA.Obj.El q17.obj) => qi4) q32 :); have q35 := (plot_proof (fun (q34 : NSA.Obj.El q17.obj) => qi5) :); have q36 := (@Plot.app _ _ _ _ _ _ _ _ q33 (fun
          (q34 : NSA.Obj.El q17.obj) => qi5) q35 :); have q37 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Net I J)) p q17 :); have q39 := (fun (q38 : NSA.Obj.El q17.obj) => @hval._proof_1 k (q6 (ieval q18 q38)) :);
          have q41 := (@legal_auto _ _ _ q40 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) q17 :); have q42 := (Plot.app (@legal_ieval_const q17.obj q5.obj q18 q17) (plot_id q17) :);
          have q43 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) q41 (Plot.app (Plot.asLegal q7 q17) q42) :); have q44 := (@Plot.app _ _ _ _ _ _ _ _ (lY q17) (fun i => hval (q6 (ieval q18 i)))
          (@Transfer.Prog.plot_read _ _ _ _ _ _ q39 q43) :); (Plot.app (Plot.app q36 q37) (Plot.app q44 q20) :) :); have q46 := (@plot_fun q5 (fun i => NSA.Obj.El D) (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness
          (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn D) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i x => edge p (Y (hval (q6 i)) x)) q45 :); (Plot.app q16 q46 :)
        have q48 := @instHFiniteOfTestable _ qi3
        have q49 := @legal_fun (NSA.Obj.El (HFin k)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (HFin k)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg
          fun x => edge p (Y (hval i) x)) q47
        have q50 := @instModMassMeasure (HFin k) G (HDist.unif (HFin k))
        have q51 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin k)) ravg (instSummatorRElReval q2) (fun i => ravg fun x => edge p (Y (hval i) x)) q49
        have q52 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q3 q50 _ (@instSupportSupp (HFin k) q2)
        have q53 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q4 q51 True.intro q0)); intro; 
                      (suffices q0 : (by rename_i qi1 qi2 qi3 qi4 qi5 qi6 _ _ _ qi7; exact (∀ (i : NSA.Obj.El D), 0 ≤ edge p (Y (hval qi7) i)) : Prop) from (by
                          rename_i qi1 qi2 qi3 qi4 qi5 qi6 _ _ _ qi7
                          set_option backward.isDefEq.respectTransparency false in
                          have q1 := @instHFiniteOfTestable _ qi3
                          have q2 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif D)) qi3
                          have q3 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q2) 0 rfl
                          have q26 := fun (q4 : Probe) (q5 : NSA.Obj.El q4.obj → NSA.Obj.El D) (q6 : Plot q5) => have q7 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q4 :); have q8 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                            (GermKit.U.standard Type)) I q4 :); have q9 := (Plot.app (Plot.app (@legal_edge G kx C q4) q7) q8 :); have q10 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) J q4 :); have q12 := (plot_proof
                            (fun (q11 : NSA.Obj.El q4.obj) => qi1) :); have q13 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q9 q10) (fun (q11 : NSA.Obj.El q4.obj) => qi1) q12 :); have q15 := (plot_proof (fun (q14 : NSA.Obj.El q4.obj) =>
                            qi2) :); have q16 := (@Plot.app _ _ _ _ _ _ _ _ q13 (fun (q14 : NSA.Obj.El q4.obj) => qi2) q15 :); have q18 := (plot_proof (fun (q17 : NSA.Obj.El q4.obj) => qi4) :); have q19 := (@Plot.app _ _ _ _ _ _ _ _ q16
                            (fun (q17 : NSA.Obj.El q4.obj) => qi4) q18 :); have q21 := (plot_proof (fun (q20 : NSA.Obj.El q4.obj) => qi5) :); have q22 := (@Plot.app _ _ _ _ _ _ _ _ q19 (fun (q20 : NSA.Obj.El q4.obj) => qi5) q21 :);
                            have q23 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Net I J)) p q4 :); have q24 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval qi7) q4 :); (Plot.app (Plot.app q22 q23) (Plot.app (Plot.app
                            (lY q4) q24) q6) :)
                          have q27 := @legal_fun (NSA.Obj.El D) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn D) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => edge p
                            (Y (hval qi7) i)) q26
                          have q28 := @instModMassMeasure D G (HDist.unif D)
                          have q29 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El D) ravg (instSummatorRElReval (HDist.measure (HDist.unif D))) (fun i => edge p (Y (hval qi7) i)) q27
                          have q30 := @instSupportSupp D (HDist.measure (HDist.unif D))
                          have q31 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q2 q28 _ q30
                          have q32 := @Scale.instIsStrictOrderedRingR G
                          exact @Sums.pointwise _ _ _ _ _ _ false
                            (Attains.instAscendLe ravg false) _ _ _ _ q3 q29 True.intro q0)); intro; exact edge_nonneg (l := by rename_i p4_1 p4_2 p4_3 p4_4 p4_5 p4_6 p4_7 p4_8 p4_9 p4_10 p4_11; exact fun I_1 => Plot.app (Plot.app (lY I_1) (legal_auto (hval p4_10) I_1)) (legal_auto p4_11 I_1)) _ _
  have nn : 0 ≤ ravg (fun x => edge (stroll k p) (Y 0 x)) := by
    (suffices q0 : ∀ (i : NSA.Obj.El D), 0 ≤ edge (stroll k p) (Y 0 i) from (by
        rename_i qi1 _ qi2 qi3 qi4 qi5 qi6 qi7 qi8
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @instHFiniteOfTestable _ qi2
        have q2 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif D)) qi2
        have q3 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q2) 0 rfl
        have q15 := @testable_prod _ _ (@Scale.Small.testable _ _ qi6) qi8
        have q22 := @instNonemptyHy _ (@instNonemptyOfInhabited Bool instInhabitedBool)
        have q23 := @instNonemptyElArr (HFin k) _ (@instNonemptyElProdObj _ _ qi4 q22)
        have q29 := fun (q4 : Probe) (q5 : NSA.Obj.El q4.obj → NSA.Obj.El D) (q6 : Plot q5) => have q7 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q4 :); have q8 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (GermKit.U.standard Type)) I q4 :); have q9 := (Plot.app (Plot.app (@legal_edge G kx C q4) q7) q8 :); have q10 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (TimeTrail k J) q4 :); have q12 := (plot_proof
          (fun (q11 : NSA.Obj.El q4.obj) => qi1) :); have q13 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q9 q10) (fun (q11 : NSA.Obj.El q4.obj) => qi1) q12 :); have q16 := (plot_proof (fun (q14 : NSA.Obj.El q4.obj) => q15) :);
          have q17 := (@Plot.app _ _ _ _ _ _ _ _ q13 (fun (q14 : NSA.Obj.El q4.obj) => q15) q16 :); have q19 := (plot_proof (fun (q18 : NSA.Obj.El q4.obj) => qi3) :); have q20 := (@Plot.app _ _ _ _ _ _ _ _ q17 (fun
          (q18 : NSA.Obj.El q4.obj) => qi3) q19 :); have q24 := (fun (q21 : NSA.Obj.El q4.obj) => @instNonemptyElProdObj _ _ qi7 q23 :); have q25 := (@Plot.app _ _ _ _ _ _ _ _ q20 q24 (plot_proof q24) :); have q26 := (@legal_auto _ _ _
          (NSA.instAllLegalEl (Net I (TimeTrail k J))) (stroll k p) q4 :); have q27 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 0 q4 :); (Plot.app (Plot.app q25 q26) (Plot.app (Plot.app (lY q4) q27) q6) :)
        have q30 := @instNonemptyElProdObj _ _ qi7 q23
        have q31 := @legal_fun (NSA.Obj.El D) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn D) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => edge (stroll k p)
          (Y 0 i)) q29
        have q32 := @instModMassMeasure D G (HDist.unif D)
        have q33 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El D) ravg (instSummatorRElReval (HDist.measure (HDist.unif D))) (fun i => edge (stroll k p) (Y 0 i)) q31
        have q34 := @instSupportSupp D (HDist.measure (HDist.unif D))
        have q35 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q2 q32 _ q34
        have q36 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false
          (Attains.instAscendLe ravg false) _ _ _ _ q3 q33 True.intro q0)); intro; exact edge_nonneg (l := by rename_i p4_1 p4_2 p4_3 p4_4 p4_5 p4_6 p4_7 p4_8 p4_9 p4_10; exact fun I_1 => Plot.app (Plot.app (lY I_1) (legal_auto 0 I_1)) (legal_auto p4_10 I_1)) _ _
  unfold price
  rw [ravg_swap (hf := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (lF J_1) ‹Plot x_1›) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (fun x i =>
    F i x), ravg_sub (by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_variance J) (legal_auto V J)) (legal_auto I J)) (plot_proof fun i => ‹Testable I›)) (plot_proof fun i => ‹Nonempty
                           (NSA.Obj.El I)›)) (Plot.app (Plot.app (lY J) (legal_auto 0 J)) ‹Plot x›)) (by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (Scale.legal_mul J_1) (legal_auto 100 J_1)) (Plot.app (Plot.app (Plot.app
    (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_edge J_1) (legal_auto V J_1)) (legal_auto I J_1)) (legal_auto (TimeTrail k J) J_1)) (plot_proof fun i => ‹Testable I›)) (plot_proof fun i => testable_prod (HFin k)
    (Trail k J))) (plot_proof fun i => ‹Nonempty (NSA.Obj.El I)›)) (plot_proof fun i => instNonemptyElProdObj)) (legal_auto (stroll k p) J_1)) (Plot.app (Plot.app (lY J_1) (legal_auto 0 J_1)) ‹Plot x›))), ravg_mul _
    (by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_edge J_1) (legal_auto V J_1)) (legal_auto I J_1)) (legal_auto (TimeTrail k J) J_1))
          (plot_proof fun i => ‹Testable I›)) (plot_proof fun i => testable_prod (HFin k) (Trail k J))) (plot_proof fun i => ‹Nonempty (NSA.Obj.El I)›)) (plot_proof fun i => instNonemptyElProdObj)) (legal_auto (stroll k p) J_1)) (Plot.app
    (Plot.app (lY J_1) (legal_auto 0 J_1)) ‹Plot x›))]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4 qi5 qi6 qi7 qi8 qi9
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 46)
   let q3 : (Scale.R G) := 1 / 48
   have q4 := @instHFiniteOfTestable _ qi3
   have q5 := @testable_prod _ _ (@Scale.Small.testable _ _ qi7) qi9
   have q6 := @instNonemptyHy _ (@instNonemptyOfInhabited Bool instInhabitedBool)
   have q7 := @instNonemptyElArr (HFin k) _ (@instNonemptyElProdObj _ _ qi5 q6)
   have q8 := @instNonemptyElProdObj _ _ qi8 q7
   let q9 := (ravg fun x => variance (Y 0 x)) - 100 * ravg fun x => edge (stroll k p) (Y 0 x)
   let q10 := q3 * q9
   have q11 := @instHFiniteOfTestable _ (@Scale.Small.testable _ _ qi7)
   have q13 := @Scale.instIsStrictOrderedRingR G
   let q14 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q13 }
   let q15 := q10 - ravg fun j => ravg fun i => F j i
   let q16 := max q15 0
   let q17 := Tropic.Op.sub q14 q16 (Tropic.Step.zero q14)
   have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 22)
   have q19 := instHFiniteHFin k
   have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 7999998)
   have q21 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
   let q22 := Tropic.Step.one q14
   have q23 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 31999998)
   have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q25 : (Tropic.Basis q14) := { base := nat_lit 64002087, env := Tropic.fork q14 (nat_lit 12) (Tropic.fork q14 (nat_lit 5) (Tropic.fork q14 (nat_lit 2) (Tropic.fork q14 (nat_lit 0) (fun (h : ℕ) => max ((ravg fun (x : NSA.Obj.El D) =>
                                       variance (Y (OfNat.ofNat (nat_lit 0)) x)) - (((OfNat.ofNat (nat_lit 24) * ravg fun (i : NSA.Obj.El (HFin k)) => ravg fun (x : NSA.Obj.El D) => F i x) + OfNat.ofNat (nat_lit 8000000) * ravg fun
                                       (i : NSA.Obj.El (HFin k)) => ravg fun (x : NSA.Obj.El D) => edge p (Y (hval i) x)) + OfNat.ofNat (nat_lit 16) * ravg fun (i : NSA.Obj.El (HFin k)) => ravg fun (x : NSA.Obj.El D) => gap (Y (hval i) x)
                                       (Y (OfNat.ofNat (nat_lit 0)) x))) (OfNat.ofNat (nat_lit 0))) (Tropic.fork q14 (nat_lit 1) (fun (h : ℕ) => q22) fun (h : ℕ) => q16)) (Tropic.fork q14 (nat_lit 3) (fun (h : ℕ) => q17) (Tropic.fork q14
                                       (nat_lit 4) (fun (h : ℕ) => OfNat.ofNat (nat_lit 100) * ravg fun (x : NSA.Obj.El D) => edge (stroll k p) (Y (OfNat.ofNat (nat_lit 0)) x)) fun (h : ℕ) => ravg fun (x : NSA.Obj.El D) => edge (stroll k p)
                                       (Y (OfNat.ofNat (nat_lit 0)) x)))) (Tropic.fork q14 (nat_lit 8) (Tropic.fork q14 (nat_lit 6) (fun (h : ℕ) => q9) (Tropic.fork q14 (nat_lit 7) (fun (h : ℕ) => ravg fun (x : NSA.Obj.El D) => variance (Y
                                       (OfNat.ofNat (nat_lit 0)) x)) fun (h : ℕ) => q10)) (Tropic.fork q14 (nat_lit 10) (Tropic.fork q14 (nat_lit 9) (fun (h : ℕ) => q15) fun (h : ℕ) => ravg fun (j : NSA.Obj.El (HFin k)) => ravg fun
                                       (i : NSA.Obj.El D) => F j i) (Tropic.fork q14 (nat_lit 11) (fun (h : ℕ) => Tropic.Op.sub q14 q16 q15) fun (h : ℕ) => Tropic.Step.zero q14)))) (Tropic.fork q14 (nat_lit 18) (Tropic.fork q14 (nat_lit 15)
     (Tropic.fork q14 (nat_lit 13) (fun (h : ℕ) => OfNat.ofNat (nat_lit 24) * ravg fun (i : NSA.Obj.El (HFin k)) => ravg fun (x : NSA.Obj.El D) => F i x) (Tropic.fork q14 (nat_lit 14) (fun (h : ℕ) => OfNat.ofNat (nat_lit 8000000) * ravg fun
     (i : NSA.Obj.El (HFin k)) => ravg fun (x : NSA.Obj.El D) => edge p (Y (hval i) x)) fun (h : ℕ) => ravg fun (i : NSA.Obj.El (HFin k)) => ravg fun (x : NSA.Obj.El D) => edge p (Y (hval i) x))) (Tropic.fork q14 (nat_lit 16) (fun
     (h : ℕ) => (OfNat.ofNat (nat_lit 24) * ravg fun (i : NSA.Obj.El (HFin k)) => ravg fun (x : NSA.Obj.El D) => F i x) + OfNat.ofNat (nat_lit 8000000) * ravg fun (i : NSA.Obj.El (HFin k)) => ravg fun (x : NSA.Obj.El D) => edge p (Y
     (hval i) x)) (Tropic.fork q14 (nat_lit 17) (fun (h : ℕ) => OfNat.ofNat (nat_lit 16) * ravg fun (i : NSA.Obj.El (HFin k)) => ravg fun (x : NSA.Obj.El D) => gap (Y (hval i) x) (Y (OfNat.ofNat (nat_lit 0)) x)) fun (h : ℕ) => ravg fun
     (i : NSA.Obj.El (HFin k)) => ravg fun (x : NSA.Obj.El D) => gap (Y (hval i) x) (Y (OfNat.ofNat (nat_lit 0)) x)))) (Tropic.fork q14 (nat_lit 21) (Tropic.fork q14 (nat_lit 19) (fun (h : ℕ) => ((OfNat.ofNat (nat_lit 24) * ravg fun
     (i : NSA.Obj.El (HFin k)) => ravg fun (x : NSA.Obj.El D) => F i x) + OfNat.ofNat (nat_lit 8000000) * ravg fun (i : NSA.Obj.El (HFin k)) => ravg fun (x : NSA.Obj.El D) => edge p (Y (hval i) x)) + OfNat.ofNat (nat_lit 16) * ravg fun
     (i : NSA.Obj.El (HFin k)) => ravg fun (x : NSA.Obj.El D) => gap (Y (hval i) x) (Y (OfNat.ofNat (nat_lit 0)) x)) (Tropic.fork q14 (nat_lit 20) (fun (h : ℕ) => (ravg fun (x : NSA.Obj.El D) => variance (Y (OfNat.ofNat
     (nat_lit 0)) x)) - (((OfNat.ofNat (nat_lit 24) * ravg fun (i : NSA.Obj.El (HFin k)) => ravg fun (x : NSA.Obj.El D) => F i x) + OfNat.ofNat (nat_lit 8000000) * ravg fun (i : NSA.Obj.El (HFin k)) => ravg fun (x : NSA.Obj.El D) => edge p
     (Y (hval i) x)) + OfNat.ofNat (nat_lit 16) * ravg fun (i : NSA.Obj.El (HFin k)) => ravg fun (x : NSA.Obj.El D) => gap (Y (hval i) x) (Y (OfNat.ofNat (nat_lit 0)) x))) fun (h : ℕ) => Tropic.Op.sub q14 (max ((ravg fun
     (x : NSA.Obj.El D) => variance (Y (OfNat.ofNat (nat_lit 0)) x)) - (((OfNat.ofNat (nat_lit 24) * ravg fun (i : NSA.Obj.El (HFin k)) => ravg fun (x : NSA.Obj.El D) => F i x) + OfNat.ofNat (nat_lit 8000000) * ravg fun (i : NSA.Obj.El
     (HFin k)) => ravg fun (x : NSA.Obj.El D) => edge p (Y (hval i) x)) + OfNat.ofNat (nat_lit 16) * ravg fun (i : NSA.Obj.El (HFin k)) => ravg fun (x : NSA.Obj.El D) => gap (Y (hval i) x) (Y (OfNat.ofNat (nat_lit 0)) x))) (OfNat.ofNat
     (nat_lit 0))) ((ravg fun (x : NSA.Obj.El D) => variance (Y (OfNat.ofNat (nat_lit 0)) x)) - (((OfNat.ofNat (nat_lit 24) * ravg fun (i : NSA.Obj.El (HFin k)) => ravg fun (x : NSA.Obj.El D) => F i x) + OfNat.ofNat (nat_lit 8000000) * ravg
     fun (i : NSA.Obj.El (HFin k)) => ravg fun (x : NSA.Obj.El D) => edge p (Y (hval i) x)) + OfNat.ofNat (nat_lit 16) * ravg fun (i : NSA.Obj.El (HFin k)) => ravg fun (x : NSA.Obj.El D) => gap (Y (hval i) x) (Y (OfNat.ofNat
     (nat_lit 0)) x))))) (Tropic.fork q14 (nat_lit 23) (Tropic.fork q14 (nat_lit 22) (fun (h : ℕ) => OfNat.ofNat (nat_lit 32000000) * ravg fun (i : NSA.Obj.El (HFin k)) => ravg fun (x : NSA.Obj.El D) => edge p (Y (hval i) x)) fun (h : ℕ) =>
     OfNat.ofNat (nat_lit 2) * ravg fun (x : NSA.Obj.El D) => variance (Y (OfNat.ofNat (nat_lit 0)) x)) (Tropic.fork q14 (nat_lit 24) (fun (h : ℕ) => Tropic.Op.sub q14 (OfNat.ofNat (nat_lit 32000000) * ravg fun (i : NSA.Obj.El (HFin k)) =>
     ravg fun (x : NSA.Obj.El D) => edge p (Y (hval i) x)) (OfNat.ofNat (nat_lit 2) * ravg fun (x : NSA.Obj.El D) => variance (Y (OfNat.ofNat (nat_lit 0)) x))) fun (h : ℕ) => Tropic.Op.sub q14 (ravg fun (i : NSA.Obj.El (HFin k)) => ravg fun
     (x : NSA.Obj.El D) => gap (Y (hval i) x) (Y (OfNat.ofNat (nat_lit 0)) x)) (ravg fun (x : NSA.Obj.El D) => edge (stroll k p) (Y (OfNat.ofNat (nat_lit 0)) x)))))) }
   have q26 := Tropic.spot_intro q14 q25 4 (100 * ravg fun x => edge (stroll k p) (Y 0 x)) 64002087 rfl rfl
   have q27 := Tropic.spot_intro q14 q25 5 (ravg fun x => edge (stroll k p) (Y 0 x)) 64002087 rfl rfl
   have q28 := Tropic.Op.scaleMul q14 100 (ravg fun x => edge (stroll k p) (Y 0 x)) (100 * ravg fun x => edge (stroll k p) (Y 0 x)) 1 100 rfl (Tropic.Op.castRow q14 100)
   have q29 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rscale _ _ _ _ q26 _ _ q27 _ _ q28) 2
   have q30 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q14 q25 _ (@Tropic.Lin.radd q14 q25 q9 _ (@Tropic.spot_intro q14 q25 6 q9 64002087 rfl rfl) _ _ q26 _ _ (@Tropic.spot_intro q14 q25 7 _ 64002087 rfl rfl)
     (@Tropic.Op.subRow q14 _ _))) 2
   have q31 := Tropic.Op.scaleMul _ _ _ q3 _ _ (Tropic.Op.divRow q14 q22 48) (Tropic.Op.oneRow q14)
   have q32 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q14 48)
   have q33 := Tropic.Op.scaleMul q14 q3 q9 q10 48 1 rfl (Tropic.Op.chain _ q3 _ 1 1 _ _ q31 q32)
   have q34 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q14 q25 8 q10 64002087 rfl rfl) _ _ (Tropic.spot_intro q14 q25 6 q9 64002087 rfl rfl) _ _ q33
   have q35 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q34) 2
   have q36 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q14 q25 _ (@Tropic.Lin.radd q14 q25 q15 _ (@Tropic.spot_intro q14 q25 9 q15 64002087 rfl rfl) _ _ (@Tropic.spot_intro q14 q25 10 _ 64002087 rfl rfl) q10 _
     (Tropic.spot_intro q14 q25 8 q10 64002087 rfl rfl) (@Tropic.Op.subRow q14 q10 _))) 96
   have q37 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q29 _ q30) _ (Tropic.Lin.rzPlus _ _ _ q35 _ q36)
   have q38 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q14 q25 _ (@Tropic.Lin.radd q14 q25 q17 _ (@Tropic.spot_intro q14 q25 3 q17 64002087 rfl rfl) _ _ (@Tropic.spot_intro q14 q25 12 _ 64002087 rfl rfl) q16 _
     (@Tropic.spot_intro q14 q25 2 q16 64002087 rfl rfl) (@Tropic.Op.subRow q14 q16 _))) 96
   have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q14 q25 _ (@Tropic.Lin.radd q14 q25 _ _ (@Tropic.spot_intro q14 q25 11 _ 64002087 rfl rfl) q15 _ (@Tropic.spot_intro q14 q25 9 q15 64002087 rfl rfl) q16 _
     (@Tropic.spot_intro q14 q25 2 q16 64002087 rfl rfl) (@Tropic.Op.subRow q14 q16 q15)) 96) _ q38
   have q40 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q14 q25 _ _ (@Tropic.spot_intro q14 q25 13 _ 64002087 rfl rfl) _ _ (@Tropic.spot_intro q14 q25 10 _ 64002087 rfl rfl) 1 24 (@Tropic.Op.scaleMul q14 _ _ _ 1 24 rfl
     (@Tropic.Op.castRow q14 24)))
   have q41 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q14 q25 _ _ (@Tropic.spot_intro q14 q25 14 _ 64002087 rfl rfl) _ _ (@Tropic.spot_intro q14 q25 15 _ 64002087 rfl rfl) 1 8000000 (@Tropic.Op.scaleMul q14 _ _ _ 1 8000000 rfl
     (@Tropic.Op.castRow q14 8000000)))
   have q42 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q40 4) _ (Tropic.Lin.rzTimes _ _ _ q41 4)
   have q43 := Tropic.Lin.rzPlus _ _ _ q37 _ (Tropic.Lin.rzPlus _ _ _ q39 _ q42)
   have q44 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q14 q25 _ _ (@Tropic.spot_intro q14 q25 17 _ 64002087 rfl rfl) _ _ (@Tropic.spot_intro q14 q25 18 _ 64002087 rfl rfl) 1 16 (@Tropic.Op.scaleMul q14 _ _ _ 1 16 rfl
     (@Tropic.Op.castRow q14 16)))
   have q45 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q14 q25 _ (@Tropic.Lin.radd q14 q25 _ _ (@Tropic.spot_intro q14 q25 13 _ 64002087 rfl rfl) _ _ (@Tropic.spot_intro q14 q25 14 _ 64002087 rfl rfl) _ _
     (@Tropic.spot_intro q14 q25 16 _ 64002087 rfl rfl) rfl) 4) _ (Tropic.Lin.rzTimes _ _ _ q44 4)
   have q46 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q14 q25 _ (@Tropic.Lin.radd q14 q25 _ _ (@Tropic.spot_intro q14 q25 16 _ 64002087 rfl rfl) _ _ (@Tropic.spot_intro q14 q25 17 _ 64002087 rfl rfl) _ _
     (@Tropic.spot_intro q14 q25 19 _ 64002087 rfl rfl) rfl) 4) _ (@Tropic.Lin.rzTimes q14 q25 _ (@Tropic.Lin.radd q14 q25 _ _ (@Tropic.spot_intro q14 q25 20 _ 64002087 rfl rfl) _ _ (@Tropic.spot_intro q14 q25 19 _ 64002087 rfl rfl) _ _
     (@Tropic.spot_intro q14 q25 7 _ 64002087 rfl rfl) (@Tropic.Op.subRow q14 _ _)) 4)
   have q47 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q14 q25 _ (@Tropic.Lin.radd q14 q25 _ _ (@Tropic.spot_intro q14 q25 21 _ 64002087 rfl rfl) _ _ (@Tropic.spot_intro q14 q25 20 _ 64002087 rfl rfl) _ _
     (@Tropic.spot_intro q14 q25 0 _ 64002087 rfl rfl) (@Tropic.Op.subRow q14 _ _))) 4
   have q48 := Tropic.Lin.rzPlus _ _ _ q47 _ (@Tropic.Lin.rscale q14 q25 _ _ (@Tropic.spot_intro q14 q25 22 _ 64002087 rfl rfl) _ _ (@Tropic.spot_intro q14 q25 15 _ 64002087 rfl rfl) 1 32000000 (@Tropic.Op.scaleMul q14 _ _ _ 1 32000000 rfl
     (@Tropic.Op.castRow q14 32000000)))
   have q49 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q14 q25 _ _ (@Tropic.spot_intro q14 q25 23 _ 64002087 rfl rfl) _ _ (@Tropic.spot_intro q14 q25 7 _ 64002087 rfl rfl) 1 2 (@Tropic.Op.scaleMul q14 _ _ _ 1 2 rfl
     (@Tropic.Op.castRow q14 2)))
   have q50 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q14 q25 _ _ (@Tropic.spot_intro q14 q25 24 _ 64002087 rfl rfl) _ _ (@Tropic.spot_intro q14 q25 23 _ 64002087 rfl rfl) _ _ (@Tropic.spot_intro q14 q25 22 _ 64002087 rfl rfl)
     (@Tropic.Op.subRow q14 _ _)) _ (@Tropic.Lin.rzTimes q14 q25 _ (@Tropic.Lin.radd q14 q25 _ _ (@Tropic.spot_intro q14 q25 25 _ 64002087 rfl rfl) _ _ q27 _ _ (@Tropic.spot_intro q14 q25 18 _ 64002087 rfl rfl)
     (@Tropic.Op.subRow q14 _ _)) 64)
   have q51 := Tropic.Lin.rzPlus _ _ _ q48 _ (Tropic.Lin.rzPlus _ _ _ q49 _ q50)
   have q52 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q45 _ q46) _ q51
   have q53 := Tropic.Lin.ofZero _ _ true q17 _ (Tropic.Lin.rzPlus _ _ _ q43 _ q52)
   have q54 := Tropic.spot_intro q14 q25 12 (Tropic.Step.zero q14) 64002087 rfl rfl
   have q55 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) (Tropic.Step.zero q14))
   have q56 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 64002087 12)) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q54 q55) 96
   have q57 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 64002087 5)) (Tropic.Lin.ofGood _ _ true q17 false _ _ q27 nn) 136
   let q60 := Tropic.Step.two q14
   have q61 := Tropic.Lin.ofZero _ _ false q16 _ (@Tropic.Lin.rzNeg q14 q25 _ (@Tropic.Lin.radd q14 q25 q17 _ (@Tropic.spot_intro q14 q25 3 q17 64002087 rfl rfl) _ _ q54 q16 _ (Tropic.spot_intro q14 q25 2 q16 64002087 rfl rfl)
     (@Tropic.Op.subRow q14 q16 _)))
   have q62 := Tropic.Lin.ofGood _ _ false q16 false _ _ q54 rfl
   have q78 := Tropic.Lin.ofGood _ _ true q17 false _ _ (@Tropic.spot_intro q14 q25 21 _ 64002087 rfl rfl) (@Tropic.Op.maxX q14 _ _)
   have q79 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 64002087 21)) q78 4
   have q80 := Tropic.spot_intro q14 q25 25 (Tropic.Op.sub q14 (ravg fun (i : NSA.Obj.El (HFin k)) => ravg fun (x : NSA.Obj.El D) => gap (Y (hval i) x) (Y (OfNat.ofNat (nat_lit 0)) x)) (ravg fun (x : NSA.Obj.El D) => edge (stroll k p) (Y
     (OfNat.ofNat (nat_lit 0)) x))) 64002087 rfl rfl
   have q81 := @range_gap _ _ _ _ _ _ _ qi2 qi5 qi1 qi4 _ qi3 qi6 _ _ w qi7 qi8 qi9
   have q82 := @Iff.mp _ (Tropic.Good q14 true true (Tropic.Op.sub q14 (ravg fun (i : NSA.Obj.El (HFin k)) => ravg fun (x : NSA.Obj.El D) => gap (Y (hval i) x) (Y (OfNat.ofNat (nat_lit 0)) x)) (ravg fun (x : NSA.Obj.El D) => edge
     (stroll k p) (Y (OfNat.ofNat (nat_lit 0)) x)))) (@Tropic.Op.leSub q14 _ _) q81
   have q83 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 64002087 25))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q80 q82) 64
   have q84 := Tropic.spot_intro q14 q25 24 (Tropic.Op.sub q14 (OfNat.ofNat (nat_lit 32000000) * ravg fun (i : NSA.Obj.El (HFin k)) => ravg fun (x : NSA.Obj.El D) => edge p (Y (hval i) x)) (OfNat.ofNat (nat_lit 2) * ravg fun
     (x : NSA.Obj.El D) => variance (Y (OfNat.ofNat (nat_lit 0)) x))) 64002087 rfl rfl
   have q85 := @Iff.mp _ (Tropic.Good q14 true true (Tropic.Op.sub q14 (OfNat.ofNat (nat_lit 32000000) * ravg fun (i : NSA.Obj.El (HFin k)) => ravg fun (x : NSA.Obj.El D) => edge p (Y (hval i) x)) (OfNat.ofNat (nat_lit 2) * ravg fun
     (x : NSA.Obj.El D) => variance (Y (OfNat.ofNat (nat_lit 0)) x)))) (@Tropic.Op.leSub q14 _ _) z
   have q86 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 64002087 24))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q84 q85) _ q83
   have q98 := Tropic.spot_intro q14 q25 0 (max ((ravg fun (x : NSA.Obj.El D) => variance (Y (OfNat.ofNat (nat_lit 0)) x)) - (((OfNat.ofNat (nat_lit 24) * ravg fun (i : NSA.Obj.El (HFin k)) => ravg fun (x : NSA.Obj.El D) =>
     F i x) + OfNat.ofNat (nat_lit 8000000) * ravg fun (i : NSA.Obj.El (HFin k)) => ravg fun (x : NSA.Obj.El D) => edge p (Y (hval i) x)) + OfNat.ofNat (nat_lit 16) * ravg fun (i : NSA.Obj.El (HFin k)) => ravg fun (x : NSA.Obj.El D) => gap
     (Y (hval i) x) (Y (OfNat.ofNat (nat_lit 0)) x))) (OfNat.ofNat (nat_lit 0))) 64002087 rfl rfl
   have q99 := @Iff.mp _ (¬Tropic.Cmp q14 d q22 (max ((ravg fun (x : NSA.Obj.El D) => variance (Y (OfNat.ofNat (nat_lit 0)) x)) - (((OfNat.ofNat (nat_lit 24) * ravg fun (i : NSA.Obj.El (HFin k)) => ravg fun (x : NSA.Obj.El D) =>
     F i x) + OfNat.ofNat (nat_lit 8000000) * ravg fun (i : NSA.Obj.El (HFin k)) => ravg fun (x : NSA.Obj.El D) => edge p (Y (hval i) x)) + OfNat.ofNat (nat_lit 16) * ravg fun (i : NSA.Obj.El (HFin k)) => ravg fun (x : NSA.Obj.El D) => gap
     (Y (hval i) x) (Y (OfNat.ofNat (nat_lit 0)) x))) (OfNat.ofNat (nat_lit 0)))) (@Iff.refl _) b
   have q100 := Tropic.checked q14 q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 64002087 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 64002087 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 64002087 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 64002087 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 64002087 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 64002087 2)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 64002087 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 64002087 3))))))) 64002087 rfl rfl
   have q102 := fun (q1 : ¬AlmostLE d q10 (ravg fun j => ravg fun i => F j i)) => have q66 := (fun (q65 : ¬Tropic.Cmp q14 d q22 q16) => q1 (@Iff.mpr _ _ (@Iff.refl _) q65) :); have q67 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q66) (@Tropic.Step.cmp_z q14 d q22 _ (@Iff.mp _ _ (@Iff.refl _) b)) :); have q69 := (fun (q59 : ¬Tropic.Cmp q14 q60 q16 q17) => have q63 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q14 q25 3 q17 64002087 rfl rfl) q59 :); have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 64002087 12)) q62 (Tropic.Pack.spot (Nat.pow 64002087 3)) q63 :); (Tropic.Lin.finish q14 q25 false q16 false
     (Tropic.Pack.spot (Nat.pow 64002087 2)) (Tropic.spot_intro q14 q25 2 q16 64002087 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 64002087 3)) (Tropic.Pack.spot
     (Nat.pow 64002087 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 64002087 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 64002087 12)) (Tropic.Pack.spot (Nat.pow 64002087 3)))) (Tropic.Lin.plus _ _ _ _ _ q61 _ q64) 0
     (@Tropic.checked q14 q25 _ 64002087 rfl rfl) q67 :) :); have q72 := (fun (q58 : ¬Tropic.Good q14 false false (Tropic.Op.sub q14 q16 q15)) => have q70 := (Tropic.Op.maxComp q14 q15 (Tropic.Step.zero q14) q58 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q69) q67 q70 :) :); have q73 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q72) :); have q74 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _
     (@Tropic.spot_intro q14 q25 11 _ 64002087 rfl rfl) q73 :); have q75 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 64002087 11))) q74 96 :); have q76 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q53 _ q56) _ (Tropic.Lin.plus _ _ _ _ _ q57 _ q75) :); have q91 := (fun (q88 : Tropic.Good q14 true true q17) => have q89 := (Tropic.Step.sign_zero _ q17 (Tropic.Op.maxY q14 q15
     (Tropic.Step.zero q14)) q88 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q69) q67 q89 :) :); have q93 := (fun (q12 : ¬Tropic.Promo q14 true q17 (max ((ravg fun (x : NSA.Obj.El D) => variance (Y (OfNat.ofNat
     (nat_lit 0)) x)) - (((OfNat.ofNat (nat_lit 24) * ravg fun (i : NSA.Obj.El (HFin k)) => ravg fun (x : NSA.Obj.El D) => F i x) + OfNat.ofNat (nat_lit 8000000) * ravg fun (i : NSA.Obj.El (HFin k)) => ravg fun (x : NSA.Obj.El D) => edge p
     (Y (hval i) x)) + OfNat.ofNat (nat_lit 16) * ravg fun (i : NSA.Obj.El (HFin k)) => ravg fun (x : NSA.Obj.El D) => gap (Y (hval i) x) (Y (OfNat.ofNat (nat_lit 0)) x))) (OfNat.ofNat (nat_lit 0)))) => have q77 := (Tropic.Lin.times _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 64002087 0))) (@Tropic.Lin.ofNotPromo q14 q25 q17 _ _ _ (@Tropic.spot_intro q14 q25 0 _ 64002087 rfl rfl) q12) 4 :); have q87 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q77 _ q79) _ q86 :); (Tropic.Lin.finish q14 q25 true q17 true (Tropic.Pack.spot (Nat.pow 64002087 3)) (@Tropic.spot_intro q14 _ 3 q17 64002087 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 64002087 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 64002087 5)) 100))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 64002087 6)) (Tropic.Pack.spot (Nat.pow 64002087 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 64002087 7))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 64002087 8)) 48) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 64002087 6)) 1)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 64002087 9)) (Tropic.Pack.spot (Nat.pow 64002087 10))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 64002087 8))))) 96))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 64002087 11)) (Tropic.Pack.spot (Nat.pow 64002087 9))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 64002087 2)))) 96) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 64002087 3)) (Tropic.Pack.spot (Nat.pow 64002087 12))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 64002087 2))))) 96)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 64002087 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 64002087 10)) 24)))) 4) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 64002087 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 64002087 15)) 8000000)))) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 64002087 13)) (Tropic.Pack.spot (Nat.pow 64002087 14)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 64002087 16)))) 4) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 64002087 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 64002087 18)) 16)))) 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 64002087 16)) (Tropic.Pack.spot (Nat.pow 64002087 17))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 64002087 19)))) 4) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 64002087 20)) (Tropic.Pack.spot (Nat.pow 64002087 19))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 64002087 7)))) 4))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 64002087 21)) (Tropic.Pack.spot (Nat.pow 64002087 20)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 64002087 0))))) 4) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 64002087 22)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 64002087 15)) 32000000))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 64002087 23)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 64002087 7)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 64002087 24)) (Tropic.Pack.spot (Nat.pow 64002087 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 64002087 22)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 64002087 25)) (Tropic.Pack.spot (Nat.pow 64002087 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 64002087 18)))) 64)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 64002087 12)) 96)) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 64002087 5)) 136) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 64002087 11))) 96))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 64002087 0))) 4) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 64002087 21)) 4)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 64002087 24))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 64002087 25))) 64)))) (Tropic.Lin.plus _ _ _ _ _ q76 _ q87) 95 (@Tropic.checked q14 q25 _ 64002087 rfl rfl) q91 :) :); have q94 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q93) :);
     have q95 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q69) q67 :); have q96 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q25 1 q22 64002087 rfl rfl) _ _ (Tropic.spot_intro q14 q25 2 q16 64002087 rfl rfl)
     (Classical.byContradiction q66) (@Tropic.Step.cmp_z q14 d q22 _ (@Iff.mp _ _ (@Iff.refl _) b)) (Tropic.Mag.rootMark q14 d) :); have q97 := (Tropic.Mag.plus _ _ _ _ q96 _ (@Tropic.Mag.plus q14 q25 d _
     (@Tropic.Mag.weak q14 q25 d q60 q16 _ (Tropic.spot_intro q14 q25 2 q16 64002087 rfl rfl) q17 _ (Tropic.spot_intro q14 q25 3 q17 64002087 rfl rfl) (Classical.byContradiction q69) q67 (@Tropic.Mag.twoMark q14 d)) _
     (@Tropic.Mag.weak q14 q25 d q60 q17 _ (Tropic.spot_intro q14 q25 3 q17 64002087 rfl rfl) _ _ (@Tropic.spot_intro q14 q25 0 _ 64002087 rfl rfl) q94 q95 (@Tropic.Mag.twoMark q14 d))) :);
     have q101 := (Tropic.Mag.forceOut _ _ _ _ _ _ q98 _ _ (Tropic.spot_intro q14 q25 1 q22 64002087 rfl rfl) q99 (Tropic.Step.cmp_link _ q60 _ _ q94 q95) _ q97 q100 :); (Tropic.Mag.finish _ _ q101 :)
   exact Classical.byContradiction q102)

namespace Zig

variable {U : NSA.Obj.{0}} [Testable U] [Nonempty U]
variable {n k : ℕˢ} [G.Small (HFin k)] [Nonempty (HFin k)]
variable [Testable (Deck n D)] [Testable (Trail k (Key J))]
variable (p : Net I U) (c : Net U J)

abbrev Seat (k : ℕˢ) (U I : NSA.Obj.{0}) := HFin k ×ᵢ (U ×ᵢ I)

def seatVal (Y : ℕˢ → Deck n D → Tile U I → V.Flag) (x : Deck n D)
    (s : Seat k U I) (j : I) :=
  Y (hval (ifst s)) x (point (ifst (isnd s)) (isnd (isnd s)) j)

theorem legal_seatVal : Legal (@seatVal G kx C) := by unfold seatVal; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun
                                                        fun J_5 r_4 x_5 a => plot_fun fun J_6 r_5 x_6 a => plot_fun fun J_7 r_6 x_7 a => plot_fun fun J_8 r_7 x_8 a => plot_fun fun J_9 r_8 x_9 a => Plot.app (Plot.app (Plot.app (Plot.app
                                                        (Plot.asLegal ‹Plot x_6› J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9)))))
                                                        (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2)
                                                        (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_9) (Plot.app (Plot.asLegal ‹Plot x_5› J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app
                                                        (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9))))))) (Transfer.Prog.plot_read
                                                        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2)
                                                        (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type) (legal_auto Transfer.Prog.empty J_9) (Transfer.Prog.plot_readType
                                                        ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_9) (Plot.app (Plot.asLegal ‹Plot x_5› J_9) (Plot.app
                                                        (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9)))))))))
                                                        (Transfer.Prog.plot_readType ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                                        (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type) (legal_auto Transfer.Prog.empty J_9) (Plot.app (Plot.asLegal ‹Plot x_3› J_9) (Plot.app (legal_ieval_const r_3 J_9) (Plot.app
                                                        (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9)
                                                        (plot_id J_9))))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_9) (Plot.app (legal_ieval_const r_1 J_9) (Plot.app (legal_ieval_const r_2 J_9) (Plot.app (legal_ieval_const r_3 J_9)
                                                        (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app
                                                        (legal_ieval_const r_8 J_9) (plot_id J_9))))))))))))) (Plot.app (Plot.asLegal ‹Plot x_8› J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9)))))))) (Plot.app
                                                        (Plot.asLegal ‹Plot x_7› J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9))))) (Transfer.Prog.plot_read
  ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2)
  (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2)
    (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type) (legal_auto Transfer.Prog.empty J_9) (Plot.app (Plot.asLegal ‹Plot x_3› J_9) (Plot.app (legal_ieval_const r_3 J_9)
    (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9)))))))))
    (Transfer.Prog.plot_readType ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type)
    (legal_auto Transfer.Prog.empty J_9) (Plot.app (Plot.asLegal ‹Plot x_1› J_9) (Plot.app (legal_ieval_const r_1 J_9) (Plot.app (legal_ieval_const r_2 J_9) (Plot.app (legal_ieval_const r_3 J_9) (Plot.app (legal_ieval_const r_4 J_9)
    (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9))))))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_9) (Plot.app
    (legal_ieval_const r_1 J_9) (Plot.app (legal_ieval_const r_2 J_9) (Plot.app (legal_ieval_const r_3 J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app
    (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9))))))))))))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push
    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type) (legal_auto Transfer.Prog.empty J_9) (Plot.app
    (Plot.asLegal ‹Plot x_3› J_9) (Plot.app (legal_ieval_const r_3 J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app
    (legal_ieval_const r_8 J_9) (plot_id J_9))))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_9) (Plot.app (legal_ieval_const r_1 J_9) (Plot.app (legal_ieval_const r_2 J_9) (Plot.app (legal_ieval_const r_3 J_9) (Plot.app
    (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9))))))))))) (Transfer.Prog.plot_read
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type)
  (legal_auto Transfer.Prog.empty J_9) (Transfer.Prog.plot_readType ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_9) (Plot.app (Plot.asLegal ‹Plot x_5› J_9)
    (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9)
    (plot_id J_9))))))))) (Transfer.Prog.plot_readType ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type) (legal_auto Transfer.Prog.empty J_9) (Plot.app (Plot.asLegal ‹Plot x_3› J_9) (Plot.app (legal_ieval_const r_3 J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9))))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_9) (Plot.app (legal_ieval_const r_1 J_9) (Plot.app (legal_ieval_const r_2 J_9) (Plot.app (legal_ieval_const r_3 J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9))))))))))))) (Plot.app (Plot.asLegal ‹Plot x_8› J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9)))))))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type) (legal_auto Transfer.Prog.empty J_9) (Plot.app (Plot.asLegal ‹Plot x_1› J_9) (Plot.app (legal_ieval_const r_1 J_9) (Plot.app (legal_ieval_const r_2 J_9) (Plot.app (legal_ieval_const r_3 J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9))))))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_9) (Plot.app (legal_ieval_const r_1 J_9) (Plot.app (legal_ieval_const r_2 J_9) (Plot.app (legal_ieval_const r_3 J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9))))))))))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type) (legal_auto Transfer.Prog.empty J_9) (Plot.app
  (Plot.asLegal ‹Plot x_3› J_9) (Plot.app (legal_ieval_const r_3 J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app
    (legal_ieval_const r_8 J_9) (plot_id J_9))))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_9) (Plot.app (legal_ieval_const r_1 J_9) (Plot.app (legal_ieval_const r_2 J_9) (Plot.app (legal_ieval_const r_3 J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9))))))))))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type) (legal_auto Transfer.Prog.empty J_9) (Transfer.Prog.plot_readType ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_9) (Plot.app (Plot.asLegal ‹Plot x_5› J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9))))))))) (Transfer.Prog.plot_readType ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type) (legal_auto Transfer.Prog.empty J_9) (Plot.app (Plot.asLegal ‹Plot x_3› J_9) (Plot.app (legal_ieval_const r_3 J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9))))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_9) (Plot.app (legal_ieval_const r_1 J_9) (Plot.app (legal_ieval_const r_2 J_9) (Plot.app (legal_ieval_const r_3 J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9))))))))))))) (Plot.app (Plot.asLegal ‹Plot x_8› J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9)))))))) ‹Plot x_9›))))

/-- A block of random updates and one seat selection. -/
structure Block (k : ℕˢ)
    (Y : ℕˢ → Deck n D → Tile U I → V.Flag)
    (Z : Deck n D → I → V.Flag) : Prop where
  lY : Legal Y
  lZ : Legal Z
  within (t x i) : (Y t x i).Within 0 1
  kick (t) : t < k →
    ∃ a, ∃ g : D ⟶ᵢ Key J, Balanced g ∧
      ∀ x s, Y 0 (Deck.write x a s) = Y 0 x ∧
        Y (t+1) (Deck.write x a s) = gossip (move p c (g s)) (Y t x)
  pick : ∃ a, ∃ g : D ⟶ᵢ Seat k U I, Balanced g ∧
    ∀ x s, Z (Deck.write x a s) = seatVal Y x (g s)

variable {p c}

/-- Apply powering to the tile variance bound, transferring defect
to old slices. -/
theorem block_discount {d : G.R} (ex : Expands d V c)
    (large : 32000000 ≤ G.res k)
    {Y : ℕˢ → Deck n D → Tile U I → V.Flag} {Z : Deck n D → I → V.Flag}
    (b : Block p c k Y Z) :
    (1/48) * ravg (fun x => price (stroll k (move p c)) (Y 0 x)) ≤ₐ[d]
      ravg (fun x => price p (Z x)) := by
  have ly : Legal Y := b.lY
  have lz : Legal Z := b.lZ
  have w : Wind (move p c) Y k := by
    refine ⟨ly,?_⟩
    intro t tn q lq
    obtain ⟨a,g,r,h⟩ := b.kick t tn
    rw [Deck.refresh (lf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (lq J) (Plot.app (Plot.app (ly J) (legal_auto 0 J)) ‹Plot x›)) (Plot.app (Plot.app (ly J) (legal_auto (t + 1) J)) ‹Plot x›)) a _]; congr; funext x
    symm; rw [← r.reindex (hf := by exact fun I_1 => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (lq J_1) (Plot.app (Plot.app (ly J_1) (legal_auto 0 J_1)) (legal_auto x J_1))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_gossip J_1)
      (legal_auto V J_1)) (legal_auto (Tile U I) J_1)) (Plot.app (legal_ieval_const (move p c) J_1) ‹Plot x_1›)) (Plot.app (Plot.app (ly J_1) (legal_auto t J_1)) (legal_auto x J_1)))) _]; congr; funext s
    rw [(h x s).1,(h x s).2]
  let F (t : HFin k) x := ravg (fun u => ravg fun i => price p
    (fun j => Y (hval t) x (point u i j)))
  have eq : ravg (fun x => price p (Z x)) =
      ravg (fun x => ravg fun i => F i x) := by
    obtain ⟨a,g,r,h⟩ := b.pick
    rw [Deck.refresh (lf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_price J) (legal_auto V J)) (legal_auto I J)) (legal_auto U J))
                                 (plot_proof fun i => ‹Testable I›)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El I)›)) (plot_proof fun i => ‹Testable U›)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El U)›)) (legal_auto p J)) (Plot.app
      (lz J) ‹Plot x›)) a _]; congr; funext x
    simp_rw [h]
    rw [r.reindex (hf := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_price J) (legal_auto V J)) (legal_auto I J)) (legal_auto U J))
                              (plot_proof fun i => ‹Testable I›)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El I)›)) (plot_proof fun i => ‹Testable U›)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El U)›)) (legal_auto p J)) (Plot.app (Plot.app
      (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_seatVal J) (legal_auto V J)) (legal_auto I J)) (legal_auto D J)) (legal_auto U J)) (legal_auto n J)) (legal_auto k J)) (ly J)) (legal_auto x J)) ‹Plot x_1›))
      (fun s => price p (seatVal Y x s)),ravg_pair (hf := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_price J) (legal_auto V J))
                                                               (legal_auto I J)) (legal_auto U J)) (plot_proof fun i => ‹Testable I›)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El I)›)) (plot_proof fun i => ‹Testable U›)) (plot_proof fun i =>
                                                               ‹Nonempty (NSA.Obj.El U)›)) (legal_auto p J)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_seatVal J) (legal_auto V J))
      (legal_auto I J)) (legal_auto D J)) (legal_auto U J)) (legal_auto n J)) (legal_auto k J)) (ly J)) (legal_auto x J)) ‹Plot x_1›)) _]
    congr; funext; rw [ravg_pair (hf := by rename_i p4_1 p4_2 p4_3 p4_4 p4_5 p4_6 p4_7 p4_8 p4_9 p4_10 p4_11 p4_12 p4_13; exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
                                             (Plot.app (Plot.app (legal_price J) (legal_auto V J)) (legal_auto I J)) (legal_auto U J)) (plot_proof fun i => ‹Testable I›)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El I)›)) (plot_proof fun i =>
                                             ‹Testable U›)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El U)›)) (legal_auto p J)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_seatVal J)
      (legal_auto V J)) (legal_auto I J)) (legal_auto D J)) (legal_auto U J)) (legal_auto n J)) (legal_auto k J)) (ly J)) (legal_auto x J)) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ =>
      ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (HFin k)
      (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin k)) (U ×ᵢ I)) p4_13) J) ‹Plot x_1›)))) _];
      unfold seatVal F; simp
  rw [eq]
  apply w.discount large F (by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_1) (legal_auto U J_1)) (plot_proof fun i => ‹Testable U›)) (plot_proof
                                 fun i => instHFiniteOfTestable)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El U)›)) (plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_2) (legal_auto I J_2))
    (plot_proof fun i => ‹Testable I›)) (plot_proof fun i => instHFiniteOfTestable)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El I)›)) (plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
    (Plot.app (Plot.app (legal_price J_3) (legal_auto V J_3)) (legal_auto I J_3)) (legal_auto U J_3)) (plot_proof fun i => ‹Testable I›)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El I)›)) (plot_proof fun i => ‹Testable U›)) (plot_proof
    fun i => ‹Nonempty (NSA.Obj.El U)›)) (legal_auto p J_3)) (plot_fun fun J_4 r_3 x_4 a => Plot.app (Plot.app (Plot.app (ly J_4) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2)
    (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4)
    (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
    (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2))
    (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) (I ×ᵢ I)) J_4) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4)
    (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
    (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) J_4) (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_3 J_4)
    (plot_id J_4)))) ‹Plot x_4›))))))))
  intro t x
  exact bound _ p c (by exact fun I_1 => Plot.app (Plot.app (ly I_1) (legal_auto (hval t) I_1)) (legal_auto x I_1)) ex (b.within _ x)

end Zig
end OAI.NumberTheory.EllipticRank.SAM
