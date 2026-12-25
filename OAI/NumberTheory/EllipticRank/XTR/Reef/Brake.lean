-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Ex

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

variable {A : NSA.Obj.{0}} [locTier.Small A] {X : Board A V}
variable {f : Menu A} {m : G.R} {T : Scale}

variable (g : Bins G)

def bill (X : Board A V) (s u v : HFinset A) :=
  ravg fun x => g.loss (X u x) (X v x) (X s x)

theorem bill_nn (s u v) (l : Legal X) : 0 ≤ bill g X s u v := by
  unfold bill; (suffices q0 : ∀ (i : NSA.Obj.El (Sea A)), 0 ≤ Bins.loss g (X u i) (X v i) (X s i) from (by
                   set_option backward.isDefEq.respectTransparency false in
                   rename_i qi1
                   have q1 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                   have q2 := @Scale.instSmallProdObj _ _ _ q1 instSmallRootSheet
                   have q3 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                   have q4 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qi1) (@instAirOfSmallRoot _ q3)
                   have q5 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q2 q4)
                   have q6 := @instHFiniteProdObj _ _ (instHFiniteHFin chunks) (instHFiniteHFin height)
                   have q7 := @instHFiniteProdObj _ _ q6 (instHFiniteHFin extent)
                   have q8 := @instAirOfSmallRoot _ (@instSmallRootOfLocTier _ qi1)
                   have q9 := @instHFiniteOfTestable _ (@instTestableOfAir _ q8)
                   have q10 := @instHFiniteArr _ _ q9 (@instHFiniteFixedOfFinite _ Bool.instFinite)
                   have q11 := @instHFiniteArr _ _ q7 q10
                   have q12 := @tape_nonempty A Reed
                   let q13 := HDist.measure (HDist.unif (Sea A))
                   have q14 := @instDisplayRElRexpectOfNat _ G _ (@HMeasure.slim_of_testable _ q13 q5)
                   have q25 := fun (q15 : Probe) (q16 : NSA.Obj.El q15.obj → NSA.Obj.El (Sea A)) (q17 : Plot q16) => have q18 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q15 :); have q19 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                     (HFinset A)) u q15 :); have q20 := (Plot.app (Plot.app (@Bins.legal_loss G κ C g q15) q18) (Plot.app (Plot.app (l q15) q19) q17) :); have q21 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) v q15 :);
                     have q22 := (Plot.app q20 (Plot.app (Plot.app (l q15) q21) q17) :); have q23 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) s q15 :); (Plot.app q22 (Plot.app (Plot.app (l q15) q23) q17) :)
                   have q26 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
                     Bins.loss g (X u i) (X v i) (X s i)) q25
                   have q27 := @HMeasure.slim_of_testable _ q13 q5
                   have q28 := @instModMassMeasure (Sea A) G (HDist.unif (Sea A))
                   have q29 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q13) (fun i => Bins.loss g (X u i) (X v i) (X s i)) q26
                   have q30 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q27 q28 _ (@instSupportSupp (Sea A) q13)
                   have q31 := @Scale.instIsStrictOrderedRingR G
                   exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ (@Display.probability _ _ _ _ _ _ q14 0 rfl) q29 True.intro q0)); intro; exact g.loss_nonneg ..

theorem bill_edge (s u v) (l : Legal X) :
    bill g X s u v ≤ gap (X u) (X v) (X (oppSet u)) (X (oppSet v)) +
      bill g X s u (oppSet u) + bill g X s v (oppSet v) := by
  unfold bill gap d2; (suffices q0 : ∀ (i : NSA.Obj.El (Sea A)), Bins.loss g (X u i) (X v i) (X s i) ≤ e (X u i) (X v i) + e (X v i) (X (oppSet u) i) + e (X (oppSet u) i) (X (oppSet v) i) + e (X (oppSet v) i) (X u i) - e (X u i) (X
                         (oppSet u) i) - e (X v i) (X (oppSet v) i) + Bins.loss g (X u i) (X (oppSet u) i) (X s i) + Bins.loss g (X v i) (X (oppSet v) i) (X s i) from (by
                          set_option backward.isDefEq.respectTransparency false in
                          rename_i qi1
                          let q4 : (Space.{1}) := internalSpace Dyn
                          have q10 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (Sea A)) (q3 : Plot q2) => have q5 := (Plot.app (@Bins.legal_loss G κ C g q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :);
                            have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) u q1 :); have q7 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) v q1 :); have q8 := (Plot.app (Plot.app q5 (Plot.app (Plot.app
                            (l q1) q6) q3)) (Plot.app (Plot.app (l q1) q7) q3) :); have q9 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) s q1 :); (Plot.app q8 (Plot.app (Plot.app (l q1) q9) q3) :)
                          let q11 := Space.witness q4
                          have q12 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q11 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Bins.loss g (X u i) (X v i) (X s i)) q10
                          have q13 := @instHFiniteProdObj _ _ (instHFiniteHFin chunks) (instHFiniteHFin height)
                          have q14 := @instHFiniteProdObj _ _ q13 (instHFiniteHFin extent)
                          have q15 := @instAirOfSmallRoot _ (@instSmallRootOfLocTier _ qi1)
                          have q16 := @instHFiniteOfTestable _ (@instTestableOfAir _ q15)
                          have q17 := @instHFiniteArr _ _ q16 (@instHFiniteFixedOfFinite _ Bool.instFinite)
                          have q18 := @instHFiniteArr _ _ q14 q17
                          have q19 := @tape_nonempty A Reed
                          let q20 := HDist.measure (HDist.unif (Sea A))
                          have q21 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                          have q22 := @Scale.instSmallProdObj _ _ _ q21 instSmallRootSheet
                          have q23 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                          have q24 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qi1) (@instAirOfSmallRoot _ q23)
                          have q25 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q22 q24)
                          have q26 := @HMeasure.slim_of_testable _ q20 q25
                          have q27 := @instModMassMeasure (Sea A) G (HDist.unif (Sea A))
                          have q28 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q20) (fun i => Bins.loss g (X u i) (X v i) (X s i)) q12
                          have q37 := fun (q29 : Probe) (q30 : NSA.Obj.El q29.obj → NSA.Obj.El (Sea A)) (q31 : Plot q30) => have q32 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q29 :); have q33 := (@legal_auto _ _ _
                            (NSA.instAllLegalEl (HFinset A)) u q29 :); have q34 := (Plot.app (Plot.app (@legal_e G κ C q29) q32) (Plot.app (Plot.app (l q29) q33) q31) :); have q35 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                            (HFinset A)) v q29 :); (Plot.app q34 (Plot.app (Plot.app (l q29) q35) q31) :)
                          have q38 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q11 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X u i) (X v i)) q37
                          have q39 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q20) (fun i => e (X u i) (X v i)) q38
                          have q48 := fun (q40 : Probe) (q41 : NSA.Obj.El q40.obj → NSA.Obj.El (Sea A)) (q42 : Plot q41) => have q43 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q40 :); have q44 := (@legal_auto _ _ _
                            (NSA.instAllLegalEl (HFinset A)) v q40 :); have q45 := (Plot.app (Plot.app (@legal_e G κ C q40) q43) (Plot.app (Plot.app (l q40) q44) q42) :); have q46 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A))
                            (oppSet u) q40 :); (Plot.app q45 (Plot.app (Plot.app (l q40) q46) q42) :)
                          have q49 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q11 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X v i) (X (oppSet u) i)) q48
                          have q50 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q20) (fun i => e (X v i) (X (oppSet u) i)) q49
                          have q59 := fun (q51 : Probe) (q52 : NSA.Obj.El q51.obj → NSA.Obj.El (Sea A)) (q53 : Plot q52) => have q54 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q51 :); have q55 := (@legal_auto _ _ _
                            (NSA.instAllLegalEl (HFinset A)) (oppSet u) q51 :); have q56 := (Plot.app (Plot.app (@legal_e G κ C q51) q54) (Plot.app (Plot.app (l q51) q55) q53) :); have q57 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                            (HFinset A)) (oppSet v) q51 :); (Plot.app q56 (Plot.app (Plot.app (l q51) q57) q53) :)
                          have q60 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q11 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X (oppSet u) i) (X (oppSet v) i)) q59
                          have q61 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q20) (fun i => e (X (oppSet u) i) (X (oppSet v) i)) q60
                          have q70 := fun (q62 : Probe) (q63 : NSA.Obj.El q62.obj → NSA.Obj.El (Sea A)) (q64 : Plot q63) => have q65 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q62 :); have q66 := (@legal_auto _ _ _
                            (NSA.instAllLegalEl (HFinset A)) (oppSet v) q62 :); have q67 := (Plot.app (Plot.app (@legal_e G κ C q62) q65) (Plot.app (Plot.app (l q62) q66) q64) :); have q68 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                            (HFinset A)) u q62 :); (Plot.app q67 (Plot.app (Plot.app (l q62) q68) q64) :)
                          have q71 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q11 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X (oppSet v) i) (X u i)) q70
                          have q72 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q20) (fun i => e (X (oppSet v) i) (X u i)) q71
                          have q73 := Sums.add _ (Sums.add _ (Sums.add _ q39 q50) q61) q72
                          have q82 := fun (q74 : Probe) (q75 : NSA.Obj.El q74.obj → NSA.Obj.El (Sea A)) (q76 : Plot q75) => have q77 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q74 :); have q78 := (@legal_auto _ _ _
                            (NSA.instAllLegalEl (HFinset A)) u q74 :); have q79 := (Plot.app (Plot.app (@legal_e G κ C q74) q77) (Plot.app (Plot.app (l q74) q78) q76) :); have q80 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A))
                            (oppSet u) q74 :); (Plot.app q79 (Plot.app (Plot.app (l q74) q80) q76) :)
                          have q83 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q11 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X u i) (X (oppSet u) i)) q82
                          have q84 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q20) (fun i => e (X u i) (X (oppSet u) i)) q83
                          have q93 := fun (q85 : Probe) (q86 : NSA.Obj.El q85.obj → NSA.Obj.El (Sea A)) (q87 : Plot q86) => have q88 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q85 :); have q89 := (@legal_auto _ _ _
                            (NSA.instAllLegalEl (HFinset A)) v q85 :); have q90 := (Plot.app (Plot.app (@legal_e G κ C q85) q88) (Plot.app (Plot.app (l q85) q89) q87) :); have q91 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A))
                            (oppSet v) q85 :); (Plot.app q90 (Plot.app (Plot.app (l q85) q91) q87) :)
                          have q94 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q11 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X v i) (X (oppSet v) i)) q93
                          have q95 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q20) (fun i => e (X v i) (X (oppSet v) i)) q94
                          have q106 := fun (q96 : Probe) (q97 : NSA.Obj.El q96.obj → NSA.Obj.El (Sea A)) (q98 : Plot q97) => have q99 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q96 :); have q100 := (@legal_auto _ _ _
                            (NSA.instAllLegalEl (HFinset A)) u q96 :); have q101 := (Plot.app (Plot.app (@Bins.legal_loss G κ C g q96) q99) (Plot.app (Plot.app (l q96) q100) q98) :); have q102 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                            (HFinset A)) (oppSet u) q96 :); have q103 := (Plot.app q101 (Plot.app (Plot.app (l q96) q102) q98) :); have q104 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) s q96 :); (Plot.app q103 (Plot.app (Plot.app
                            (l q96) q104) q98) :)
                          have q107 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q11 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Bins.loss g (X u i) (X (oppSet u) i)
                            (X s i)) q106
                          have q108 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q20) (fun i => Bins.loss g (X u i) (X (oppSet u) i) (X s i)) q107
                          have q109 := Sums.add _ (Sums.sub _ (Sums.sub _ q73 q84) q95) q108
                          have q120 := fun (q110 : Probe) (q111 : NSA.Obj.El q110.obj → NSA.Obj.El (Sea A)) (q112 : Plot q111) => have q113 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q110 :); have q114 := (@legal_auto _ _ _
                            (NSA.instAllLegalEl (HFinset A)) v q110 :); have q115 := (Plot.app (Plot.app (@Bins.legal_loss G κ C g q110) q113) (Plot.app (Plot.app (l q110) q114) q112) :); have q116 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                            (HFinset A)) (oppSet v) q110 :); have q117 := (Plot.app q115 (Plot.app (Plot.app (l q110) q116) q112) :); have q118 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) s q110 :); (Plot.app q117 (Plot.app
                            (Plot.app (l q110) q118) q112) :)
                          have q121 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q11 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Bins.loss g (X v i) (X (oppSet v) i)
                            (X s i)) q120
                          have q122 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q20) (fun i => Bins.loss g (X v i) (X (oppSet v) i) (X s i)) q121
                          have q123 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q26 q27 _ (@instSupportSupp (Sea A) q20)
                          have q124 := @Scale.instIsStrictOrderedRingR G
                          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q28 (Sums.add _ q109 q122) True.intro q0)); intro; exact g.loss_edge ..

def dragFee (X : Board A V) (u) := ravg (fun x => (X u x).d₁ 0)

theorem drag_bound (h : Surf T f X m) :
    ∃ c : G.R, 0 ≤ c ∧ ledgerD.Mod c.val ∧ ∀ u, 0 ≤ dragFee X u ∧ dragFee X u ≤ c := by
  have lx : Legal X := h.legal
  obtain ⟨b,mb,nb,w⟩ := h.bounded
  refine ⟨G.res' b (mb.mono h.coarse) * V.dim,
    by (set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q2 := Scale.Mod.mono mb (@Surf.coarse _ _ _ _ _ qi1 _ _ _ _ h)
        let q3 := Scale.res' G b q2 * dim V
        have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
        let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
        let q7 := Tropic.Step.one q6
        let q9 := Q 510000000
        have q11 := fun (q8 : Tropic.Good q6 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q6 true true q9) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q9) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q9 true q8)
        let q12 := Scale.v ledgerD
        have q13 := Tropic.Step.cmp_link q6 q12 q9 q7 (@And.right _ _ (@QS_cmp _)) q11
        let q15 := b - Scale.R.val (Scale.res G b)
        let q16 := Tropic.Step.cost q6 q12
        have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let q18 := Tropic.Op.sub q6 2 q12
        let q19 := Tropic.Op.sub q6 q7 b
        let q20 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q15) fun h => q7) (Tropic.fork q6 2 (fun h => q16) (Tropic.fork q6 3 (fun h => q12) fun h => b))) (Tropic.fork q6 6
          (Tropic.fork q6 5 (fun h => 2) fun h => q18) (Tropic.fork q6 7 (fun h => q9) (Tropic.fork q6 8 (fun h => q19) fun h => Scale.R.val (Scale.res G b)))) }
        have q22 := @Iff.mp (1 ≤ b) (Tropic.Good q6 true true q19) (Tropic.Op.leSub q6 q7 b) nb
        have q23 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q20 8 q19 11 rfl rfl) q22
        have q27 := fun (q14 : ¬Tropic.Promo q6 true q7 b) => have q21 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q20 4 b 11 rfl rfl) q14 :); have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 11 4))) q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) q23 :); have q25 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q7 _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 8 _ 11 rfl rfl) b _
          (@Tropic.spot_intro q6 _ 4 b 11 rfl rfl) q7 _ (@Tropic.spot_intro q6 _ 1 q7 11 rfl rfl) (@Tropic.Op.subRow q6 q7 b))) _ q24 :);
          (Tropic.Lin.finish q6 q20 true q7 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q6 _ 1 q7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot
             (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) q25 0
             (@Tropic.checked q6 q20 _ 11 rfl rfl) (Tropic.Step.pos_one q6) :)
        have q28 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q27)
        let q29 := Tropic.Step.two q6
        have q30 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q20 1 q7 11 rfl rfl)
        have q31 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q30)
        have q33 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q6 q20 _ (@Tropic.Lin.rscale q6 q20 _ _ (@Tropic.spot_intro q6 q20 5 _ 11 rfl rfl) q7 _ (Tropic.spot_intro q6 q20 1 q7 11 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2)) _
          (@Tropic.Lin.radd q6 q20 q18 _ (@Tropic.spot_intro q6 q20 6 q18 11 rfl rfl) q12 _ (Tropic.spot_intro q6 q20 3 q12 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 5 _ 11 rfl rfl) (@Tropic.Op.subRow q6 _ q12)))
        have q35 := @Iff.mp _ (Tropic.Good q6 true true q18) (Tropic.Op.leSub q6 2 q12) (Scale.two_le (QS 510000000))
        have q36 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q20 6 q18 11 rfl rfl) q35
        have q39 := fun (q32 : ¬Tropic.Promo q6 true q7 q12) => have q34 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q20 3 q12 11 rfl rfl) q32 :); have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 11 3))) q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) q36 :); (Tropic.Lin.finish q6 q20 true q7 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q6 q20 1 q7 11 rfl rfl) (Tropic.Pack.plus
                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                               (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 3)))
                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap
                                                                                               (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q37) 1 (@Tropic.checked q6 q20 _ 11 rfl rfl) (Tropic.Step.pos_one q6) :)
        have q40 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q39)
        have q41 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 3 q12 11 rfl rfl) _ _ (Tropic.spot_intro q6 q20 1 q7 11 rfl rfl) (@Surf.coarse _ _ _ _ _ qi1 _ _ _ _ h) (Tropic.Step.cmp_link _ q29 _ _ q40 q13)
          (Tropic.Mag.rootMark q6 (Scale.v G))
        have q43 := Tropic.Mag.ofUnit _ _ q29 _ (Tropic.Mag.negUnit _ _ _ q30)
        have q46 := fun (q44 : Tropic.Good q6 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q44)
        have q50 := @Iff.mp _ (¬Tropic.Cmp q6 q29 q9 q7) (@Iff.refl _) (@And.right _ _ (@Q_large _))
        have q51 := Tropic.checked q6 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 11 7))))) 11 rfl rfl
        have q53 := fun (q42 : Tropic.Cmp q6 q29 q16 q7) => have q47 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 2 q16 11 rfl rfl) _ _ (Tropic.spot_intro q6 q20 1 q7 11 rfl rfl) q42 q46 (Tropic.Mag.rootMark q6 q29) :);
          have q48 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q20 2 q16 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q43 _ q47) (@Tropic.checked q6 q20 _ 11 rfl rfl) :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _
          (Tropic.spot_intro q6 q20 7 q9 11 rfl rfl) _ _ (Tropic.spot_intro q6 q20 1 q7 11 rfl rfl) (@And.right _ _ (@QS_cmp _)) q11 q48 :); have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 1 q7 11 rfl rfl) _ _
          (Tropic.spot_intro q6 q20 7 q9 11 rfl rfl) q50 q13 _ q49 q51 :); (Tropic.Mag.finish _ _ q52 :)
        have q54 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q6 q20 2 q16 11 rfl rfl) _ _ (Tropic.spot_intro q6 q20 3 q12 11 rfl rfl) (Tropic.Step.cost_ub _ _ q53) q46 (Tropic.Mag.twoMark q6 (Scale.v G))
        have q55 := Tropic.Mag.plus _ _ _ _ q31 _ (Tropic.Mag.plus _ _ _ _ q41 _ q54)
        have q56 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q20 2 q16 11 rfl rfl) _ q55 (@Tropic.checked q6 q20 _ 11 rfl rfl)
        have q57 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 4 b 11 rfl rfl) _ _ (Tropic.spot_intro q6 q20 1 q7 11 rfl rfl) mb (Tropic.Step.cmp_link _ q29 _ _ q28 q13) q56
        have q59 := fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) b q7) => have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 1 q7 11 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 4 b 11 rfl rfl) q4 q13 _ q57
          (@Tropic.checked q6 q20 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q58 :)
        have q60 := Tropic.Op.impApp _ _ (@Scale.res_approx G b) (Classical.byContradiction q59)
        have q61 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q15) (@Iff.refl _) q60
        have q63 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q6 q20 _ (@Tropic.Lin.radd q6 q20 q19 _ (Tropic.spot_intro q6 q20 8 q19 11 rfl rfl) b _ (Tropic.spot_intro q6 q20 4 b 11 rfl rfl) q7 _
          (Tropic.spot_intro q6 q20 1 q7 11 rfl rfl) (@Tropic.Op.subRow q6 q7 b)) _ (@Tropic.Lin.radd q6 q20 q15 _ (@Tropic.spot_intro q6 q20 0 q15 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 9 _ 11 rfl rfl) b _
          (Tropic.spot_intro q6 q20 4 b 11 rfl rfl) (@Tropic.Op.subRow q6 b _)))
        have q64 := Tropic.spot_intro q6 q20 9 (Scale.R.val (Scale.res G b)) 11 rfl rfl
        let q66 := Scale.R.val (Scale.res' G b q2) * Scale.R.val (dim V)
        have q78 := Tropic.checked q6 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
        have q80 := fun (q1 : ¬0 ≤ q3) => have q69 := (fun (q65 : Tropic.Good q6 true false (Scale.R.val (Scale.res G b))) => have q67 := (Tropic.Step.prod_sign q6 (Scale.R.val (Scale.res G b)) (Scale.R.val (dim V)) q66 rfl false false q65
          (@Iff.mp _ _ (@RTrop.le G _ _) (@dim_nonneg G κ C V)) :); have q68 := (@Iff.mpr _ (Tropic.Good q6 true false q66) (@RTrop.le G 0 q3) q67 :); (q1 q68 :) :); have q70 := (Tropic.Lin.ofGood _ _ true q7 true _ _ q64
          (Tropic.Step.sign_cover _ _ q69) :); have q71 := (Tropic.Lin.plus _ _ _ _ _ q63 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))) q70 :); have q75 := (fun (q62 : ¬Tropic.Promo q6 true q7 q15) =>
          have q72 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q20 0 q15 11 rfl rfl) q62 :); have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) q23 (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 11 0))) q72 :); (Tropic.Lin.finish q6 q20 true q7 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q6 q20 1 q7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 9)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 11 0))))) (Tropic.Lin.plus _ _ _ _ _ q71 _ q73) 0 (@Tropic.checked q6 q20 _ 11 rfl rfl) (Tropic.Step.pos_one q6) :) :); have q76 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q75) :);
          have q77 := (Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q6 q20 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q20 0 q15 11 rfl rfl) q76 q13 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _
          (Tropic.spot_intro q6 q20 0 q15 11 rfl rfl) _ _ (Tropic.spot_intro q6 q20 1 q7 11 rfl rfl) q61 (Tropic.Step.cmp_link _ q29 _ _ q76 q13) _ q77 q78 :); (Tropic.Mag.finish _ _ q79 :)
        exact Classical.byContradiction q80), by (set_option backward.isDefEq.respectTransparency false in
                                                  rename_i qi1
                                                  have q2 := Scale.Mod.mono mb (@Surf.coarse _ _ _ _ _ qi1 _ _ _ _ h)
                                                  have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                  let q6 := Tropic.Step.one q5
                                                  let q8 := Q 510000000
                                                  have q10 := fun (q7 : Tropic.Good q5 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _ (@Q_large _))
                                                    (Tropic.Step.of_zero q5 q8 true q7)
                                                  let q11 := Scale.v ledgerD
                                                  have q12 := Tropic.Step.cmp_link q5 q11 q8 q6 (@And.right _ _ (@QS_cmp _)) q10
                                                  let q14 := Scale.R.val (Scale.res G b)
                                                  let q15 := Scale.R.val (Scale.res' G b q2) * Scale.R.val (dim V)
                                                  let q16 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => b - q14) (Tropic.fork q5 1 (fun h => q6) fun h => q14)) (Tropic.fork q5 4 (Tropic.fork q5 3
                                                    (fun h => Scale.R.val (dim V)) fun h => q15) (Tropic.fork q5 5 (fun h => b) fun h => Tropic.Op.sub q5 q6 b)) }
                                                  have q18 := Tropic.spot_intro q5 q16 6 (Tropic.Op.sub q5 q6 b) 13 rfl rfl
                                                  have q19 := @Iff.mp (1 ≤ b) (Tropic.Good q5 true true (Tropic.Op.sub q5 q6 b)) (Tropic.Op.leSub q5 q6 b) nb
                                                  have q23 := fun (q13 : ¬Tropic.Promo q5 true q6 b) => have q17 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 5 b 13 rfl rfl) q13 :); have q20 := (Tropic.Lin.plus _ _ _ _
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q18 q19) :);
                                                    have q21 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q6 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 6 _ 13 rfl rfl) b _ (@Tropic.spot_intro q5 _ 5 b 13 rfl rfl) q6 _
                                                    (@Tropic.spot_intro q5 _ 1 q6 13 rfl rfl) (@Tropic.Op.subRow q5 q6 b))) _ q20 :);
                                                    (Tropic.Lin.finish q5 q16 true q6 true (Tropic.Pack.spot (Nat.pow 13 1)) (@Tropic.spot_intro q5 _ 1 q6 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))) q21 0 (@Tropic.checked q5 q16 _ 13 rfl rfl) (Tropic.Step.pos_one q5) :)
                                                  have q24 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q23)
                                                  let q25 := Tropic.Step.two q5
                                                  let q26 := Tropic.Mag.join q5 (Scale.v G) q11
                                                  have q27 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q26)
                                                  have q28 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 5 b 13 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q6 13 rfl rfl) mb (Tropic.Step.cmp_link _ q25 _ _ q24 q12) q27
                                                  have q30 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q26)
                                                  have q38 := Tropic.Lin.ofZero _ _ false q14 _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 0 _ 13 rfl rfl) q14 _
                                                    (Tropic.spot_intro q5 q16 2 q14 13 rfl rfl) b _ (Tropic.spot_intro q5 q16 5 b 13 rfl rfl) (@Tropic.Op.subRow q5 b q14)))
                                                  have q40 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q16 1 q6 13 rfl rfl)
                                                  have q41 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q40)
                                                  have q43 := Tropic.spot_intro q5 q16 3 (Scale.R.val (dim V)) 13 rfl rfl
                                                  have q67 := fun (q1 : ¬Scale.Mod ledgerD (Scale.R.val (Scale.res' G b q2 * dim V))) => have q31 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 4 q15 13 rfl rfl) _ _
                                                    (Tropic.spot_intro q5 q16 1 q6 13 rfl rfl) (@Scale.R.mod G (Scale.res' G b q2 * dim V)) (Tropic.Step.cmp_z q5 q11 q15 q6 q1) q30 :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                    (Tropic.spot_intro q5 q16 1 q6 13 rfl rfl) _ _ (Tropic.spot_intro q5 q16 4 q15 13 rfl rfl) q1 q12 _ q31 (@Tropic.checked q5 q16 _ 13 rfl rfl) :); have q34 := (fun (q3 : ¬Tropic.Cmp q5
                                                    (Scale.v G) b q6) => have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q6 13 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 5 b 13 rfl rfl) q3 q12 _ q28
                                                    (@Tropic.checked q5 q16 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q29 q32) :) :); have q35 := (Tropic.Op.impApp _ _ (@Scale.res_approx G b)
                                                    (Classical.byContradiction q34) :); have q36 := (@Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 (b - q14)) (@Iff.refl _) q35 :); have q42 := (Tropic.Mag.plus _ _ _ _ q41 _
                                                    (@Tropic.Mag.ofUnit q5 q16 q11 _ (@Tropic.Mag.ofMul q5 q16 q14 _ (Tropic.spot_intro q5 q16 2 q14 13 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 3 _ 13 rfl rfl) q15 _
                                                    (Tropic.spot_intro q5 q16 4 q15 13 rfl rfl) rfl (Tropic.Step.cmp_z q5 q11 q15 q6 q1))) :); have q46 := (fun (q44 : Tropic.Good q5 false false (Scale.R.val (dim V))) =>
                                                    have q45 := (Tropic.Step.prod_right q5 q14 (Scale.R.val (dim V)) q15 rfl q44 :); (Tropic.Step.cmp_z q5 q11 q15 q6 q1 q45 :) :); have q47 := (Tropic.Mag.weak _ _ _ _ _ _ q43 _ _
                                                    (Tropic.spot_intro q5 q16 1 q6 13 rfl rfl) (@Surf.mass _ _ _ _ _ qi1 _ _ _ _ h) q46 (Tropic.Mag.rootMark q5 q11) :); have q50 := (fun (q48 : Tropic.Good q5 false false q14) =>
                                                    have q49 := (Tropic.Step.prod_left q5 q14 (Scale.R.val (dim V)) q15 rfl q48 :); (Tropic.Step.cmp_z q5 q11 q15 q6 q1 q49 :) :); have q55 := (fun (q39 : Tropic.Cmp q5 q25 q14 b) =>
                                                    have q51 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 5 b 13 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q6 13 rfl rfl) mb (Tropic.Step.cmp_link _ _ _ _ q39 q50)
                                                    (Tropic.Mag.rootMark q5 q11) :); have q52 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 2 q14 13 rfl rfl) _ _ (Tropic.spot_intro q5 q16 5 b 13 rfl rfl) q39 q50
                                                    (Tropic.Mag.twoMark q5 q11) :); have q53 := (Tropic.Mag.plus _ _ _ _ q47 _ (Tropic.Mag.plus _ _ _ _ q51 _ q52) :); have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                    (Tropic.spot_intro q5 q16 1 q6 13 rfl rfl) _ _ (Tropic.spot_intro q5 q16 4 q15 13 rfl rfl) q1 q12 _ (Tropic.Mag.plus _ _ _ _ q42 _ q53) (@Tropic.checked q5 q16 _ 13 rfl rfl) :);
                                                    (Tropic.Mag.finish _ _ q54 :) :); have q56 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q16 5 b 13 rfl rfl) q55 :); have q60 := (fun (q37 : ¬Tropic.Cmp q5 q25 q14
                                                    (b - q14)) => have q57 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q16 0 (b - q14) 13 rfl rfl) q37 :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 13 5))) q56 (Tropic.Pack.spot (Nat.pow 13 0)) q57 :); (Tropic.Lin.finish q5 q16 false q14 true (Tropic.Pack.spot (Nat.pow 13 2))
                                                    (Tropic.spot_intro q5 q16 2 q14 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 2)))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.spot (Nat.pow 13 0))))
                                                    (Tropic.Lin.plus _ _ _ _ _ q38 _ q58) 0 (@Tropic.checked q5 q16 _ 13 rfl rfl) q50 :) :); have q61 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q60) q50 :);
                                                    have q62 := (Tropic.Mag.strong _ _ q26 _ _ _ (Tropic.spot_intro q5 q16 1 q6 13 rfl rfl) _ _ (Tropic.spot_intro q5 q16 4 q15 13 rfl rfl) q1 q12 :);
                                                    have q63 := (Tropic.Mag.plus _ _ _ _ q62 _ (@Tropic.Mag.plus q5 q16 q26 _ (@Tropic.Mag.weak q5 q16 q26 q11 _ _ q43 q6 _ (Tropic.spot_intro q5 q16 1 q6 13 rfl rfl)
                                                    (@Surf.mass _ _ _ _ _ qi1 _ _ _ _ h) q46 q27) _ (@Tropic.Mag.weak q5 q16 q26 q25 q14 _ (Tropic.spot_intro q5 q16 2 q14 13 rfl rfl) _ _ (Tropic.spot_intro q5 q16 0 (b - q14) 13 rfl rfl)
                                                    (Classical.byContradiction q60) q50 (@Tropic.Mag.twoMark q5 q26))) :); have q64 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q16 q26 _ (@Tropic.Mag.ofUnit q5 q16 q26 _
                                                    (Tropic.Mag.negUnit _ _ _ q40)) _ (@Tropic.Mag.ofUnit q5 q16 q26 _ (@Tropic.Mag.ofMul q5 q16 q14 _ (Tropic.spot_intro q5 q16 2 q14 13 rfl rfl) _ _ q43 q15 _
                                                    (Tropic.spot_intro q5 q16 4 q15 13 rfl rfl) rfl (Tropic.Step.cmp_z q5 q11 q15 q6 q1)))) _ q63 :); have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _
                                                    (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) q36 q61 _ q64 (@Tropic.checked q5 q16 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q65 q32) :)
                                                  exact Classical.byContradiction q67), fun u => ⟨?_,?_⟩⟩
  · unfold dragFee; (suffices q0 : ∀ (i : NSA.Obj.El (Sea A)), 0 ≤ Flag.d₁ (X u i) 0 from (by
                        set_option backward.isDefEq.respectTransparency false in
                        rename_i qi1
                        have q1 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                        have q2 := @Scale.instSmallProdObj _ _ _ q1 instSmallRootSheet
                        have q3 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                        have q4 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qi1) (@instAirOfSmallRoot _ q3)
                        have q5 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q2 q4)
                        have q6 := @instHFiniteProdObj _ _ (instHFiniteHFin chunks) (instHFiniteHFin height)
                        have q7 := @instHFiniteProdObj _ _ q6 (instHFiniteHFin extent)
                        have q8 := @instAirOfSmallRoot _ (@instSmallRootOfLocTier _ qi1)
                        have q9 := @instHFiniteOfTestable _ (@instTestableOfAir _ q8)
                        have q10 := @instHFiniteArr _ _ q9 (@instHFiniteFixedOfFinite _ Bool.instFinite)
                        have q11 := @instHFiniteArr _ _ q7 q10
                        have q12 := @tape_nonempty A Reed
                        let q13 := HDist.measure (HDist.unif (Sea A))
                        have q14 := @instDisplayRElRexpectOfNat _ G _ (@HMeasure.slim_of_testable _ q13 q5)
                        have q22 := fun (q15 : Probe) (q16 : NSA.Obj.El q15.obj → NSA.Obj.El (Sea A)) (q17 : Plot q16) => have q18 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q15 :); have q19 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                          (HFinset A)) u q15 :); have q20 := (Plot.app (Plot.app (@Flag.legal_d₁ G κ C q15) q18) (Plot.app (Plot.app (lx q15) q19) q17) :); have q21 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) 0 q15 :);
                          (Plot.app q20 q21 :)
                        have q23 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G)
                          (fun i => Flag.d₁ (X u i) 0) q22
                        have q24 := @HMeasure.slim_of_testable _ q13 q5
                        have q25 := @instModMassMeasure (Sea A) G (HDist.unif (Sea A))
                        have q26 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q13) (fun i => Flag.d₁ (X u i) 0) q23
                        have q27 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q24 q25 _ (@instSupportSupp (Sea A) q13)
                        have q28 := @Scale.instIsStrictOrderedRingR G
                        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ (@Display.probability _ _ _ _ _ _ q14 0 rfl) q26 True.intro q0)); intro x; 
                                        (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → 0 ≤ |x - 0| from (by
                                            set_option backward.isDefEq.respectTransparency false in
                                            let q1 := stageOf (X u x) (X u x)
                                            have q2 := Stage.Eval.d₁ (@Stage.Eval.x G κ C V (X u x) (X u x) q1) (@Stage.Eval.zero G κ C V (X u x) (X u x) q1)
                                            have q3 := Stage.le (@Stage.zero G κ C V (X u x) (X u x) q1) q2
                                            exact Stage.finish _ q3 q0)); intros; positivity
  · unfold dragFee; (suffices q0 : ∀ (i : NSA.Obj.El (Sea A)), Flag.d₁ (X u i) 0 ≤ Scale.res' G b (Scale.Mod.mono mb h.coarse) * dim V from (by
                        set_option backward.isDefEq.respectTransparency false in
                        rename_i qi1
                        have q8 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (Sea A)) (q3 : Plot q2) => have q4 := (Plot.app (@Flag.legal_d₁ G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :);
                          have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) u q1 :); have q6 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) 0 q1 :); (Plot.app (Plot.app q4 (Plot.app (Plot.app (lx q1) q5) q3)) q6 :)
                        have q9 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
                          Flag.d₁ (X u i) 0) q8
                        have q10 := @instHFiniteProdObj _ _ (instHFiniteHFin chunks) (instHFiniteHFin height)
                        have q11 := @instHFiniteProdObj _ _ q10 (instHFiniteHFin extent)
                        have q12 := @instAirOfSmallRoot _ (@instSmallRootOfLocTier _ qi1)
                        have q13 := @instHFiniteOfTestable _ (@instTestableOfAir _ q12)
                        have q14 := @instHFiniteArr _ _ q13 (@instHFiniteFixedOfFinite _ Bool.instFinite)
                        have q15 := @instHFiniteArr _ _ q11 q14
                        have q16 := @tape_nonempty A Reed
                        let q17 := HDist.measure (HDist.unif (Sea A))
                        have q18 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                        have q19 := @Scale.instSmallProdObj _ _ _ q18 instSmallRootSheet
                        have q20 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                        have q21 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qi1) (@instAirOfSmallRoot _ q20)
                        have q22 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q19 q21)
                        have q23 := @HMeasure.slim_of_testable _ q17 q22
                        have q24 := @instModMassMeasure (Sea A) G (HDist.unif (Sea A))
                        have q25 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q17) (fun i => Flag.d₁ (X u i) 0) q9
                        have q26 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q23 q24 _ (@instSupportSupp (Sea A) q17)
                        have q27 := @Scale.instIsStrictOrderedRingR G
                        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q25 (@Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q23) _ rfl) True.intro q0)); intro x; 
                                        (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → -b ≤ x ∧ x ≤ b → |x - 0| ≤ b * 1 from (by
                                            set_option backward.isDefEq.respectTransparency false in
                                            rename_i qi1
                                            let q1 := stageOf (X u x) (X u x)
                                            have q2 := Stage.Eval.d₁ (@Stage.Eval.x G κ C V (X u x) (X u x) q1) (@Stage.Eval.zero G κ C V (X u x) (X u x) q1)
                                            have q3 := Scale.Mod.mono mb (@Surf.coarse _ _ _ _ _ qi1 _ _ _ _ h)
                                            have q4 := Stage.Val.mul_l (@Stage.dim G κ C V (X u x) (X u x) q1) (Stage.scalar_rep _ q3)
                                            have q5 := Stage.Eval.within_iff (@Stage.Eval.x G κ C V (X u x) (X u x) q1) (-b) b
                                            have q6 := Stage.usingHyp _ (Stage.le q2 q4) (Stage.Two.hyp q5) (w u x)
                                            exact Stage.finish _ q6 q0)); intros; (set_option backward.isDefEq.respectTransparency false in
                                                                                   rename_i qi1 _ _ _ qi2
                                                                                   let q2 := fixed ℝ
                                                                                   let q3 := qi1 - 0
                                                                                   let q4 := |q3|
                                                                                   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                   let q7 : (Cash.Proof.Setup (NSA.Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q6 }
                                                                                   have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (NSA.Obj.El q2) q7) (@Cash.Proof.azl (NSA.Obj.El q2) q7 Cash.Proof.z)
                                                                                   let q9 := Cash.Proof.pre qi1 1 Cash.Proof.eps
                                                                                   let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                                                                   have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q7 qi1) q8 (@Cash.Proof.azr (NSA.Obj.El q2) q7 q10)
                                                                                   have q12 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q7 (Cash.Proof.pre q4 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q7 q4) q12
                                                                                   let q14 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps)
                                                                                   have q15 := Cash.Proof.normSub _ _ _ _ _ q11 q13 (@Cash.Proof.aj (NSA.Obj.El q2) q7 q10 q14)
                                                                                   have q17 := fun (q5 : |q3| = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q15 q5
                                                                                   have q19 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q7 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q20 := @Cash.Proof.aj (NSA.Obj.El q2) q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9) q14
                                                                                   have q21 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q11 q19) q13 q20
                                                                                   have q23 := fun (q18 : |q3| = -q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q21 q18
                                                                                   have q24 := And.right (@Cash.Rules.abs_rule (NSA.Obj.El q2) q7 q3)
                                                                                   have q26 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ b qi1 _ _ _ (@Cash.Proof.normAtom _ _ b) (@Cash.Proof.normNeg _ _ qi1 q10 _
                                                                                     (@Cash.Proof.normAtom (NSA.Obj.El q2) q7 qi1) q19) (@Cash.Proof.ajs _ _ _ _)) (And.right qi2)
                                                                                   have q27 := @Cash.Proof.epsR (NSA.Obj.El q2) q7 (Cash.Proof.pre b 1 Cash.Proof.eps)
                                                                                   have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
                                                                                   have q29 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q7 b) (@Cash.Proof.normOne (NSA.Obj.El q2) q7) q28
                                                                                   have q30 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q7 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q7 q4) (Cash.Proof.normNeg _ _ _ q29 q30) (@Cash.Proof.aj _ _ _ _)
                                                                                   have q34 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q7 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   have q35 := Cash.Proof.both _ _ _ _ _ _ _ q34 q30 (@Cash.Proof.azl (NSA.Obj.El q2) q7 Cash.Proof.z)
                                                                                   have q39 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q7 b) q30
                                                                                   have q40 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q7 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   have q41 := @Cash.Proof.aj (NSA.Obj.El q2) q7 q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps))
                                                                                   have q42 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q7 qi1) (Cash.Proof.normNeg _ _ _ q39 q40) q41
                                                                                   have q43 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q42 (And.left qi2)
                                                                                   have q45 := Cash.Proof.both _ _ _ _ _ _ _ q19 q30 (@Cash.Proof.azl (NSA.Obj.El q2) q7 Cash.Proof.z)
                                                                                   have q49 := fun (q1 : ¬q4 ≤ b * 1) => have q32 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q31 (Cash.Proof.negLE _ _ _ q1) :); have q37 := (fun
                                                                                     (q25 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q10 q14)) => have q33 := (Cash.Proof.hadd _ _ _ _ _ q25 q32 (@Cash.Proof.right0 _ _ _ _ _ q10 _
                                                                                     (@Cash.Proof.left1 _ _ q10 q14 _ _ q10 (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azr (NSA.Obj.El q2) q7 q10)) (@Cash.Proof.aj _ _ q10 _)) :);
                                                                                     have q36 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q26 q33 q35 :); (Cash.Proof.hfalse q36 :) :); have q47 := (fun
                                                                                     (q38 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q9) q14)) => have q44 := (Cash.Proof.hadd _ _ _ _ _ q38 q32
                                                                                     (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.left1 _ _ _ q14 _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azr _ _ _))
                                                                                     (@Cash.Proof.aj _ _ _ _)) :); have q46 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q43 q44 q45 :); (Cash.Proof.hfalse q46 :) :);
                                                                                     (Or.elim (Or.imp q17 q23 (And.right (And.right q24))) q37 q47 :)
                                                                                   exact Classical.byContradiction q49)

/-- Clipped grading vertex is near enough to empty to pay for tails. -/
def Near (X : Board A V) (s) :=
  ∀ x, (X ∅ x).excess (g.trim (X s x)) 2 = 0

theorem bill_bound (s u v) (d : Near g X s) (hg : 0 < g.ht) (r : G.R) (hr : 0 ≤ r)
    (l : Legal X) :
    bill g X s u v ≤
      16*(r+2+g.ht)*((gap (X u) (X s) (X v) (X (oppSet s)) / 4 +
        g.err*(dragFee X u + dragFee X v))/g.ht) +
      4*ex (X u) (X ∅) r + 4*ex (X v) (X ∅) r := by
  have z : ex (X ∅) (fun x => g.trim (X s x)) 2 = 0 := by unfold ex; (suffices q0 : ∀ (i : NSA.Obj.El (Sea A)), Flag.excess (X ∅ i) ((fun x => Bins.trim g (X s x)) i) 2 = 0 from (by
                                                                         set_option backward.isDefEq.respectTransparency false in
                                                                         rename_i qi1
                                                                         have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                         have q11 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (Sea A)) (q3 : Plot q2) => have q4 := (Plot.app (@Flag.legal_excess G κ C q1) (@legal_auto _ _ _
                                                                           (@Obj.instAllLegal G κ C) V q1) :); have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) ∅ q1 :); have q6 := (Plot.app (@Bins.legal_trim G κ C g q1)
                                                                           (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q7 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) s q1 :); have q8 := (Plot.app (Plot.app q4
                                                                           (Plot.app (Plot.app (l q1) q5) q3)) (Plot.app q6 (Plot.app (Plot.app (l q1) q7) q3)) :); (Plot.app q8 (@legal_auto _ _ _ (Scale.instAllLegalR G) 2 q1) :)
                                                                         have q12 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Sea A)) (fun x =>
                                                                           Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.excess (X ∅ i) (Bins.trim g (X s i)) 2) q11
                                                                         have q13 := @instHFiniteProdObj _ _ (instHFiniteHFin chunks) (instHFiniteHFin height)
                                                                         have q14 := @instHFiniteProdObj _ _ q13 (instHFiniteHFin extent)
                                                                         have q15 := @instAirOfSmallRoot _ (@instSmallRootOfLocTier _ qi1)
                                                                         have q16 := @instHFiniteOfTestable _ (@instTestableOfAir _ q15)
                                                                         have q17 := @instHFiniteArr _ _ q16 (@instHFiniteFixedOfFinite _ Bool.instFinite)
                                                                         have q18 := @instHFiniteArr _ _ q14 q17
                                                                         have q19 := @tape_nonempty A Reed
                                                                         let q20 := HDist.measure (HDist.unif (Sea A))
                                                                         have q21 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                                                                         have q22 := @Scale.instSmallProdObj _ _ _ q21 instSmallRootSheet
                                                                         have q23 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                                                                         have q24 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qi1) (@instAirOfSmallRoot _ q23)
                                                                         have q25 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q22 q24)
                                                                         have q26 := @HMeasure.slim_of_testable _ q20 q25
                                                                         have q27 := @instModMassMeasure (Sea A) G (HDist.unif (Sea A))
                                                                         have q28 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q20) (fun i => Flag.excess (X ∅ i) (Bins.trim g (X s i)) 2) q12
                                                                         have q29 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q26) 0 rfl
                                                                         have q30 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q26 q27 _ (@instSupportSupp (Sea A) q20)
                                                                         have q31 := @Scale.instIsStrictOrderedRingR G
                                                                         exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ q28 q29 True.intro q0)); exact d
  have b u : 2*ex (X u) (fun x => g.trim (X s x)) (r+2) ≤ 4*ex (X u) (X ∅) r := by
    linarith only [z,ex_tri (lx := by exact fun I => Plot.app (l I) (legal_auto u I)) (ly := by exact fun I => Plot.app (l I) (legal_auto ∅ I))
      (lz := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Bins.legal_trim g J) (legal_auto V J)) (Plot.app (Plot.app (l J) (legal_auto s J)) ‹Plot x›)) (X u) (X ∅) (fun x => g.trim (X s x)) r 2]
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (b u)) (b v))
  unfold bill gap d2 dragFee ex; (suffices q0 : ∀ (i : NSA.Obj.El (Sea A)), Bins.loss g (X u i) (X v i) (X s i) ≤ 16 * (r + 2 + Bins.ht g) * (((e (X u i) (X s i) + e (X s i) (X v i) + e (X v i) (X (oppSet s) i) + e (X (oppSet s) i)
                                    (X u i) - e (X u i) (X v i) - e (X s i) (X (oppSet s) i)) / 4 + Bins.err g * (Flag.d₁ (X u i) 0 + Flag.d₁ (X v i) 0)) / Bins.ht g) + 2 * Flag.excess (X u i) ((fun x => Bins.trim g (X s x)) i)
                                    (r + 2) + 2 * Flag.excess (X v i) ((fun x => Bins.trim g (X s x)) i) (r + 2) from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     rename_i qi1
                                     let q4 : (Space.{1}) := internalSpace Dyn
                                     have q10 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (Sea A)) (q3 : Plot q2) => have q5 := (Plot.app (@Bins.legal_loss G κ C g q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :);
                                       have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) u q1 :); have q7 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) v q1 :); have q8 := (Plot.app (Plot.app q5 (Plot.app (Plot.app
                                       (l q1) q6) q3)) (Plot.app (Plot.app (l q1) q7) q3) :); have q9 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) s q1 :); (Plot.app q8 (Plot.app (Plot.app (l q1) q9) q3) :)
                                     let q11 := Space.witness q4
                                     have q12 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q11 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Bins.loss g (X u i) (X v i)
                                       (X s i)) q10
                                     have q13 := @instHFiniteProdObj _ _ (instHFiniteHFin chunks) (instHFiniteHFin height)
                                     have q14 := @instHFiniteProdObj _ _ q13 (instHFiniteHFin extent)
                                     have q15 := @instAirOfSmallRoot _ (@instSmallRootOfLocTier _ qi1)
                                     have q16 := @instHFiniteOfTestable _ (@instTestableOfAir _ q15)
                                     have q17 := @instHFiniteArr _ _ q16 (@instHFiniteFixedOfFinite _ Bool.instFinite)
                                     have q18 := @instHFiniteArr _ _ q14 q17
                                     have q19 := @tape_nonempty A Reed
                                     let q20 := HDist.measure (HDist.unif (Sea A))
                                     have q21 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                                     have q22 := @Scale.instSmallProdObj _ _ _ q21 instSmallRootSheet
                                     have q23 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                                     have q24 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qi1) (@instAirOfSmallRoot _ q23)
                                     have q25 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q22 q24)
                                     have q26 := @HMeasure.slim_of_testable _ q20 q25
                                     have q27 := @instModMassMeasure (Sea A) G (HDist.unif (Sea A))
                                     have q28 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q20) (fun i => Bins.loss g (X u i) (X v i) (X s i)) q12
                                     have q37 := fun (q29 : Probe) (q30 : NSA.Obj.El q29.obj → NSA.Obj.El (Sea A)) (q31 : Plot q30) => have q32 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q29 :); have q33 := (@legal_auto _ _ _
                                       (NSA.instAllLegalEl (HFinset A)) u q29 :); have q34 := (Plot.app (Plot.app (@legal_e G κ C q29) q32) (Plot.app (Plot.app (l q29) q33) q31) :); have q35 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                       (HFinset A)) s q29 :); (Plot.app q34 (Plot.app (Plot.app (l q29) q35) q31) :)
                                     have q38 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q11 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X u i) (X s i)) q37
                                     have q39 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q20) (fun i => e (X u i) (X s i)) q38
                                     have q48 := fun (q40 : Probe) (q41 : NSA.Obj.El q40.obj → NSA.Obj.El (Sea A)) (q42 : Plot q41) => have q43 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q40 :); have q44 := (@legal_auto _ _ _
                                       (NSA.instAllLegalEl (HFinset A)) s q40 :); have q45 := (Plot.app (Plot.app (@legal_e G κ C q40) q43) (Plot.app (Plot.app (l q40) q44) q42) :); have q46 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                       (HFinset A)) v q40 :); (Plot.app q45 (Plot.app (Plot.app (l q40) q46) q42) :)
                                     have q49 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q11 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X s i) (X v i)) q48
                                     have q50 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q20) (fun i => e (X s i) (X v i)) q49
                                     have q59 := fun (q51 : Probe) (q52 : NSA.Obj.El q51.obj → NSA.Obj.El (Sea A)) (q53 : Plot q52) => have q54 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q51 :); have q55 := (@legal_auto _ _ _
                                       (NSA.instAllLegalEl (HFinset A)) v q51 :); have q56 := (Plot.app (Plot.app (@legal_e G κ C q51) q54) (Plot.app (Plot.app (l q51) q55) q53) :); have q57 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                       (HFinset A)) (oppSet s) q51 :); (Plot.app q56 (Plot.app (Plot.app (l q51) q57) q53) :)
                                     have q60 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q11 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X v i) (X (oppSet s) i)) q59
                                     have q61 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q20) (fun i => e (X v i) (X (oppSet s) i)) q60
                                     have q70 := fun (q62 : Probe) (q63 : NSA.Obj.El q62.obj → NSA.Obj.El (Sea A)) (q64 : Plot q63) => have q65 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q62 :); have q66 := (@legal_auto _ _ _
                                       (NSA.instAllLegalEl (HFinset A)) (oppSet s) q62 :); have q67 := (Plot.app (Plot.app (@legal_e G κ C q62) q65) (Plot.app (Plot.app (l q62) q66) q64) :); have q68 := (@legal_auto _ _ _
                                       (NSA.instAllLegalEl (HFinset A)) u q62 :); (Plot.app q67 (Plot.app (Plot.app (l q62) q68) q64) :)
                                     have q71 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q11 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X (oppSet s) i) (X u i)) q70
                                     have q72 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q20) (fun i => e (X (oppSet s) i) (X u i)) q71
                                     have q73 := Sums.add _ (Sums.add _ (Sums.add _ q39 q50) q61) q72
                                     have q82 := fun (q74 : Probe) (q75 : NSA.Obj.El q74.obj → NSA.Obj.El (Sea A)) (q76 : Plot q75) => have q77 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q74 :); have q78 := (@legal_auto _ _ _
                                       (NSA.instAllLegalEl (HFinset A)) u q74 :); have q79 := (Plot.app (Plot.app (@legal_e G κ C q74) q77) (Plot.app (Plot.app (l q74) q78) q76) :); have q80 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                       (HFinset A)) v q74 :); (Plot.app q79 (Plot.app (Plot.app (l q74) q80) q76) :)
                                     have q83 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q11 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X u i) (X v i)) q82
                                     have q84 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q20) (fun i => e (X u i) (X v i)) q83
                                     have q93 := fun (q85 : Probe) (q86 : NSA.Obj.El q85.obj → NSA.Obj.El (Sea A)) (q87 : Plot q86) => have q88 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q85 :); have q89 := (@legal_auto _ _ _
                                       (NSA.instAllLegalEl (HFinset A)) s q85 :); have q90 := (Plot.app (Plot.app (@legal_e G κ C q85) q88) (Plot.app (Plot.app (l q85) q89) q87) :); have q91 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                       (HFinset A)) (oppSet s) q85 :); (Plot.app q90 (Plot.app (Plot.app (l q85) q91) q87) :)
                                     have q94 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q11 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X s i) (X (oppSet s) i)) q93
                                     have q95 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q20) (fun i => e (X s i) (X (oppSet s) i)) q94
                                     have q96 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                     have q97 := Sums.div _ 4 (Sums.sub _ (Sums.sub _ q73 q84) q95)
                                     have q105 := fun (q98 : Probe) (q99 : NSA.Obj.El q98.obj → NSA.Obj.El (Sea A)) (q100 : Plot q99) => have q101 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q98 :); have q102 := (@legal_auto _ _ _
                                       (NSA.instAllLegalEl (HFinset A)) u q98 :); have q103 := (Plot.app (Plot.app (@Flag.legal_d₁ G κ C q98) q101) (Plot.app (Plot.app (l q98) q102) q100) :); have q104 := (@legal_auto _ _ _
                                       (@Flag.instAllLegal G κ C V) 0 q98 :); (Plot.app q103 q104 :)
                                     have q106 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q11 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.d₁ (X u i) 0) q105
                                     have q107 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q20) (fun i => Flag.d₁ (X u i) 0) q106
                                     have q115 := fun (q108 : Probe) (q109 : NSA.Obj.El q108.obj → NSA.Obj.El (Sea A)) (q110 : Plot q109) => have q111 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q108 :);
                                       have q112 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) v q108 :); have q113 := (Plot.app (Plot.app (@Flag.legal_d₁ G κ C q108) q111) (Plot.app (Plot.app (l q108) q112) q110) :);
                                       have q114 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) 0 q108 :); (Plot.app q113 q114 :)
                                     have q116 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q11 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.d₁ (X v i) 0) q115
                                     have q117 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q20) (fun i => Flag.d₁ (X v i) 0) q116
                                     have q118 := Sums.mul_left _ (Bins.err g) (Sums.add _ q107 q117)
                                     have q119 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
                                     have q120 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                     have q121 := Sums.mul_left _ (16 * (r + 2 + Bins.ht g)) (Sums.div _ (Bins.ht g) (Sums.add _ q97 q118))
                                     have q131 := fun (q122 : Probe) (q123 : NSA.Obj.El q122.obj → NSA.Obj.El (Sea A)) (q124 : Plot q123) => have q125 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q122 :);
                                       have q126 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) u q122 :); have q127 := (Plot.app (Plot.app (@Flag.legal_excess G κ C q122) q125) (Plot.app (Plot.app (l q122) q126) q124) :);
                                       have q128 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) s q122 :); have q129 := (Plot.app (Plot.app (@Bins.legal_trim G κ C g q122) q125) (Plot.app (Plot.app (l q122) q128) q124) :);
                                       have q130 := (@legal_auto _ _ _ (Scale.instAllLegalR G) (r + 2) q122 :); (Plot.app (Plot.app q127 q129) q130 :)
                                     have q132 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q11 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.excess (X u i) (Bins.trim g
                                       (X s i)) (r + 2)) q131
                                     have q133 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q20) (fun i => Flag.excess (X u i) (Bins.trim g (X s i)) (r + 2)) q132
                                     have q143 := fun (q134 : Probe) (q135 : NSA.Obj.El q134.obj → NSA.Obj.El (Sea A)) (q136 : Plot q135) => have q137 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q134 :);
                                       have q138 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) v q134 :); have q139 := (Plot.app (Plot.app (@Flag.legal_excess G κ C q134) q137) (Plot.app (Plot.app (l q134) q138) q136) :);
                                       have q140 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) s q134 :); have q141 := (Plot.app (Plot.app (@Bins.legal_trim G κ C g q134) q137) (Plot.app (Plot.app (l q134) q140) q136) :);
                                       have q142 := (@legal_auto _ _ _ (Scale.instAllLegalR G) (r + 2) q134 :); (Plot.app (Plot.app q139 q141) q142 :)
                                     have q144 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q11 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.excess (X v i) (Bins.trim g
                                       (X s i)) (r + 2)) q143
                                     have q145 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q20) (fun i => Flag.excess (X v i) (Bins.trim g (X s i)) (r + 2)) q144
                                     have q146 := Sums.add _ (Sums.add _ q121 (Sums.mul_left _ 2 q133)) (Sums.mul_left _ 2 q145)
                                     have q147 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q26 q27 _ (@instSupportSupp (Sea A) q20)
                                     have q148 := @Scale.instIsStrictOrderedRingR G
                                     exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q28 q146 True.intro q0)); intro
  exact g.loss_center_bound _ _ _ _ hg (by positivity)

/-- Room conditions for precision change. -/
structure Ridge (T : Scale) (j : ℕ) : Prop where
  high : j ≤ 509999990
  le : locTier ≤ QS j
  room : T.Mod (Q (j+2))
  far : T < ledgerD

theorem card_mod (u : HFinset A) : locTier.Mod (HFinset.card u) := by
  have h : HFinite A := inferInstance
  have v : HFinset.card u ≤ hcard A := by
    (suffices q0 : ∀ {A : Type}, Finite A → ∀ (u : Finset A), Finset.card u ≤ Nat.card A from (by
        set_option backward.isDefEq.respectTransparency false in
        have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q4 := (Transfer.tr_fact (IsHFinite A) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ A _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q22 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q20 := (fun (q7 : Reidx q5.stage)
          (q8 : (i : ShelfModel.Sample) → Finset (q2 (q5.run (q7.run i)))) (q9 : Rep q7.stage u q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q5.run (q7.run i)))
          (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q5) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset A) _ u _ q8 q10 q9 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _
          (@HFinset.card._proof_1 A u) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card u) _ (fun i => Finset.card (q8 i)) (@Transfer.Prog.models_empty q7.stage) q12 :);
          have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 A) _ q10 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard A) _ (fun i => Nat.card (q2 (q5.run (q7.run i)))) q13 q14 :);
          have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :); have q18 := (fun (q17 : ShelfModel.Sample) => q0 (q6 (q7.run q17)) (q8 q17) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q16 q18) :) :);
          (Transfer.discharge _ _ (HFinset A) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ A _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ A q2 q3 q5))) q20 :) :);
          (Transfer.dischargeProof _ _ _ h _ q4 q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q23 :)
        exact Transfer.doneClose _ _ q25); rename_i qc0; clear A qc0 card_mod u h; intro A h u); let := Fintype.ofFinite A
    simpa [Nat.card_eq_fintype_card] using Finset.card_le_univ u
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 : (Hy ℝ) := hnatCast (HFinset.card u)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Q 509999900
   have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q3)
   let q9 := Tropic.Step.one q5
   have q10 := Tropic.Step.cmp_link q5 (Scale.v locTier) q6 q9 (@And.right _ _ (@QS_cmp _)) q8
   let q11 : (Hy ℝ) := hnatCast (hcard A)
   let q12 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q6) (Tropic.fork q5 2 (fun h => q2) fun h => q11) }
   let q13 := Tropic.Step.two q5
   have q14 := @Iff.mp _ (¬Tropic.Cmp q5 q13 q6 q9) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q15 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 q13 (Scale.v locTier))
   have q16 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 1 q6 7 rfl rfl) _ _ (Tropic.spot_intro q5 q12 0 q9 7 rfl rfl) (And.right (QS_cmp 509999900)) q8 (Tropic.Mag.rightMark _ _ _ _ q15)
   have q17 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
   have q18 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q9 7 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q6 7 rfl rfl) q14 q10 _ q16 q17
   let q20 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   have q21 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q22 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   have q23 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q22)
   have q24 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q21 q23
   have q25 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q2 q11) (Tropic.X.NF.atom q5 q2) (Tropic.X.NF.atom q5 q11) q24
   have q26 := Tropic.X.Map.weak q5 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal (HFinset.card u) (hcard A)
   have q27 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 q11)) q26 v
   have q28 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q29 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
   have q30 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q28 q21 q29
   have q31 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q25 q27) q30
   have q32 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q34 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q22)
   have q35 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q21 q34
   have q37 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q47 := fun (q1 : ¬Scale.Mod locTier q2) => have q41 := (fun (q19 : ¬Tropic.Cmp q5 q13 q2 q11) => have q33 := (Tropic.X.D.small q5 true q2 true q11 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q20)
     (Tropic.X.NF.atom q5 q11) q19 :); have q36 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q33 q32) q31 q35 :); have q38 := (Tropic.X.D.doneNeg _ _ _ _ _ q36 (Tropic.X.NF.atom q5 q2) q37 :);
     have q39 := (Tropic.Step.sign_zero q5 q2 (Cash.NSARules.nat_nonneg (HFinset.card u)) q38 :); (Tropic.Step.cmp_z q5 (Scale.v locTier) q2 q9 q1 q39 :) :); have q42 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41)
     (Tropic.Step.cmp_z q5 (Scale.v locTier) q2 q9 q1) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 3 q11 7 rfl rfl) _ _ (Tropic.spot_intro q5 q12 0 q9 7 rfl rfl) (@Scale.small_mod _ _ qi1) q42
     (Tropic.Mag.rightMark _ _ _ _ q15) :); have q44 := (Tropic.Mag.plus _ _ _ _ q43 _ (@Tropic.Mag.weak q5 q12 _ q13 q2 _ (Tropic.spot_intro q5 q12 2 q2 7 rfl rfl) q11 _ (Tropic.spot_intro q5 q12 3 q11 7 rfl rfl)
     (Classical.byContradiction q41) (Tropic.Step.cmp_z q5 (Scale.v locTier) q2 q9 q1) (@Tropic.Mag.leftMark q5 _ q13 _ q15)) :); have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q9 7 rfl rfl) _ _
     (Tropic.spot_intro q5 q12 2 q2 7 rfl rfl) q1 q10 _ q44 (@Tropic.checked q5 q12 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q18 q45) :)
   exact Classical.byContradiction q47)

set_option maxHeartbeats 4000000 in
theorem brake (h : Surf T f X m) (flat : Smooth T X m)
    {j} (r : Ridge T j)
    (hg : 0 < g.ht) (thick : ¬ T.Tiny g.ht.val)
    (spare : ∀ u, Small T m (g.err * dragFee X u)) (s) (d : Near g X s)
    (u v) : Small (QS j) m (bill g X s u v) := by
  have lx : Legal X := h.legal
  have tail u := h.tail u j r.high ((card_mod u).mono r.le)
  have gapj := Q_gap (show j < j+2 by omega)
  have n : 0 ≤ G.res (Q (j+2))/2 := by (set_option backward.isDefEq.respectTransparency false in
                                        rename_i qi1
                                        let q2 := Q (j + 2)
                                        let q3 := Scale.res G q2
                                        have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                        have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                        let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                        let q8 := Tropic.Step.one q7
                                        let q10 := Q 510000000
                                        let q11 := Tropic.Step.zero q7
                                        have q13 := fun (q9 : Tropic.Good q7 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q7 true true q10) (Tropic.Op.ltNot q7 q11 q10) (@And.left _ _ (@Q_large _))
                                          (Tropic.Step.of_zero q7 q10 true q9)
                                        have q14 := Tropic.Step.cmp_link q7 (Scale.v ledgerD) q10 q8 (@And.right _ _ (@QS_cmp _)) q13
                                        have q17 := fun (q15 : Tropic.Good q7 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q7 true true q2) (Tropic.Op.ltNot q7 q11 q2) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q7 q2 true q15)
                                        have q18 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Scale.v G) (Scale.v T))
                                        let q19 := Scale.R.val q3
                                        let q20 := q2 - q19
                                        let q21 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q19 (@Scale.R.val G 2)
                                        let q22 : (Tropic.Basis q7) := { base := nat_lit 11, env := Tropic.fork q7 (nat_lit 2) (Tropic.fork q7 (nat_lit 0) (fun (h : ℕ) => q20) (Tropic.fork q7 (nat_lit 1) (fun (h : ℕ) => q8) fun (h : ℕ) =>
                                                                           q2)) (Tropic.fork q7 (nat_lit 3) (fun (h : ℕ) => Scale.v ledgerD) (Tropic.fork q7 (nat_lit 4) (fun (h : ℕ) => q21) fun (h : ℕ) => q19)) }
                                        have q23 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q22 2 q2 11 rfl rfl) _ _ (Tropic.spot_intro q7 q22 1 q8 11 rfl rfl) (Ridge.room r) q17 (Tropic.Mag.rightMark _ _ _ _ q18)
                                        have q25 := Tropic.spot_intro q7 q22 3 (Scale.v ledgerD) 11 rfl rfl
                                        have q26 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v T) (Scale.v ledgerD) q8) (@Iff.refl _) (Ridge.far r)
                                        have q27 := Tropic.Mag.weak _ _ _ _ _ _ q25 _ _ (Tropic.spot_intro q7 q22 1 q8 11 rfl rfl) (@Surf.coarse _ _ _ _ _ qi1 _ _ _ _ h) (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.leftMark _ _ _ _ q18)
                                        have q28 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q22 1 q8 11 rfl rfl) _ _ q25 (@Iff.mp _ _ (@Iff.refl _) (@Ridge.far T j r)) q14 _ q27 (@Tropic.checked q7 q22 _ 11 rfl rfl)
                                        have q30 := fun (q5 : ¬Tropic.Cmp q7 (Scale.v G) q2 q8) => have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 1 q8 11 rfl rfl) _ _
                                          (@Tropic.spot_intro q7 _ 2 q2 11 rfl rfl) q5 q14 _ q23 (@Tropic.checked q7 q22 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q24 q28) :)
                                        have q31 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q30)
                                        have q32 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q20) (@Iff.refl _) q31
                                        have q34 := Tropic.Op.flipMul q7 q19 (Tropic.Op.inv q7 2) q21 (Tropic.Op.divRow q7 q19 2)
                                        have q35 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
                                        have q36 := Tropic.Op.scaleMul q7 (Tropic.Op.inv q7 2) q19 q21 2 1 q34 q35
                                        have q37 := Tropic.Lin.rscale q7 q22 q21 (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q7 q22 4 q21 11 rfl rfl) q19 (Tropic.Pack.spot (Nat.pow 11 5))
                                          (Tropic.spot_intro q7 q22 5 q19 11 rfl rfl) 2 1 q36
                                        have q38 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q22 0 q20 11 rfl rfl) _ _ (Tropic.spot_intro q7 q22 5 q19 11 rfl rfl) _ _ (Tropic.spot_intro q7 q22 2 q2 11 rfl rfl)
                                          (Tropic.Op.subRow q7 q2 q19)
                                        have q39 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzPlus _ _ _ q37 _ q38)
                                        have q50 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q7 q22 1 q8 11 rfl rfl) _ _ (Tropic.spot_intro q7 q22 2 q2 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                          (@Q_large _))) q14
                                        have q53 := fun (q1 : ¬0 ≤ q3 / 2) => have q41 := (fun (q40 : Tropic.Good q7 true false q21) => q1 (@Iff.mpr _ _ (@RTrop.le G _ _) q40) :); have q42 := (Tropic.Lin.ofGood _ _ true q2 true _ _
                                          (Tropic.spot_intro q7 q22 4 q21 11 rfl rfl) (Tropic.Step.sign_cover _ _ q41) :); have q43 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q42 2 :); have q47 := (fun
                                          (q33 : ¬Tropic.Promo q7 true q2 q20) => have q44 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q22 0 q20 11 rfl rfl) q33 :); have q45 := (Tropic.Lin.plus _ _ _ _ _ q43
                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q44 :); (Tropic.Lin.finish q7 q22 true q2 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q7 q22 2 q2 11 rfl rfl) (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 5)) 1))) (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                          (Tropic.Pack.spot (Nat.pow 11 4))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Lin.plus _ _ _ _ _ q39 _ q45) 0 (@Tropic.checked q7 q22 _ 11 rfl rfl) (@Iff.mp _ _
                                          (Tropic.Op.ltNot q7 q11 q2) (@And.left _ _ (@Q_large _))) :) :); have q48 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q47) :); have q49 := (Tropic.Step.cmp_link _
                                          (Tropic.Step.two q7) _ _ q48 q17 :); have q51 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q7) _ _ (Tropic.spot_intro q7 q22 2 q2 11 rfl rfl) _ _ (Tropic.spot_intro q7 q22 0 q20 11 rfl rfl) q48 q17
                                          (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q32 q49 _
                                          (Tropic.Mag.plus _ _ _ _ q50 _ q51) (@Tropic.checked q7 q22 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q52 :)
                                        exact Classical.byContradiction q53)
  have anti u : Small (QS j) m (bill g X s u (oppSet u)) := by
    have b := bill_bound (l := by exact fun I => lx I) g s u (oppSet u) d hg _ n
    rw [mul_add g.err] at b
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _
     have q2 := @instAirOfSmallRoot _ (@instSmallRootOfLocTier _ qi1)
     have q3 := @instHFiniteOfTestable _ (@instTestableOfAir _ q2)
     let q4 := oppSet u
     let q5 := bill g X s u q4
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q8 := Scale.v (QS j)
     let q9 := Tropic.Step.one q7
     have q10 := @instHFiniteProdObj _ _ (instHFiniteHFin chunks) (instHFiniteHFin height)
     have q11 := @instHFiniteProdObj _ _ q10 (instHFiniteHFin extent)
     have q12 := @instHFiniteArr _ _ q3 (@instHFiniteFixedOfFinite _ Bool.instFinite)
     have q13 := @instHFiniteArr _ _ q11 q12
     have q14 := @tape_nonempty A Reed
     let q15 := Q (j + 2)
     let q16 := Scale.res G q15
     have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q18 := q16 / 2
     let q19 := ex (X q4) (X ∅) q18
     let q20 := Scale.R.val q19
     let q21 := q20 / Scale.R.val m
     have q22 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q9 q21) (@Iff.refl _) (tail q4)
     have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
     let q25 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 4) q20
     have q26 := Tropic.Op.scaleMul q7 4 q20 q25 1 4 rfl (Tropic.Op.castRow q7 4)
     let q27 := Scale.R.val q5
     let q28 := Tropic.Op.inv q7 (Scale.R.val m)
     let q29 := q27 / Scale.R.val m
     have q30 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
     let q31 := q18 + 2 + Bins.ht g
     let q32 := 16 * q31
     have q33 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
     have q34 := @Scale.instSmallProdObj _ _ _ q33 instSmallRootSheet
     have q35 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
     have q36 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qi1) (@instAirOfSmallRoot _ q35)
     have q37 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q34 q36)
     let q38 := gap (X u) (X s) (X q4) (X (oppSet s)) / 4
     let q39 := Bins.err g * dragFee X u
     let q40 := Bins.err g * dragFee X q4
     let q41 := q39 + q40
     let q42 := q38 + q41
     let q43 := q42 / Bins.ht g
     let q44 := Scale.R.val q32 * Scale.R.val q43
     let q45 := ex (X u) (X ∅) q18
     let q46 := Scale.R.val q45
     let q47 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 4) q46
     let q48 := q32 * q43 + 4 * q45
     let q49 := 4 * q19
     let q50 := Tropic.Op.sub q7 q27 (Scale.R.val q48 + Scale.R.val q49)
     let q51 := Scale.R.val q16
     let q52 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q51 (@Scale.R.val G 2)
     let q53 := Scale.R.val (Bins.ht g)
     let q54 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 16) (Scale.R.val q31)
     let q55 := q15 - q51
     let q56 := Tropic.Step.cost q7 q8
     have q57 := @Smooth._proof_1 _ qi1
     let q58 := Scale.R.val (gap (X u) (X s) (X q4) (X (oppSet s))) / Scale.R.val m
     let q59 := Tropic.Op.inv q7 q53
     let q60 := Scale.R.val q38 + Scale.R.val q41
     let q61 := Scale.R.val q42 / q53
     let q62 := Scale.R.val (gap (X u) (X s) (X q4) (X (oppSet s)))
     let q63 := Q j
     let q64 := Scale.R.val q39 + Scale.R.val q40
     let q65 := Scale.R.val q39 / Scale.R.val m
     let q66 := Scale.R.val (Bins.err g) * Scale.R.val (dragFee X u)
     let q67 := Scale.R.val q40 / Scale.R.val m
     let q68 := q46 / Scale.R.val m
     let q69 := @Tropic.Basis.mk q7 (nat_lit 227) (@Tropic.fork q7 (nat_lit 18) (@Tropic.fork q7 (nat_lit 8) (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q21) fun h => q9) (Tropic.fork q7 2 (fun h => q27) fun h => q28))
       (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q29) fun h => q20) (Tropic.fork q7 6 (fun h => q25) (Tropic.fork q7 7 (fun h => q44) fun h => q47)))) (@Tropic.fork q7 (nat_lit 13) (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h =>
       Scale.R.val (q32 * q43) + Scale.R.val (4 * q45)) fun h => Scale.R.val q48 + Scale.R.val q49) (Tropic.fork q7 11 (fun h => q50) (Tropic.fork q7 12 (fun h => 2) fun h => q52))) (@Tropic.fork q7 (nat_lit 15) (@Tropic.fork q7
       (nat_lit 14) (fun (x96 : ℕ) => @HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val q18) (@Scale.R.val G 2)) (fun h => q53)) (Tropic.fork q7 16 (fun h => Scale.R.val (q18 + 2) + q53)
       (Tropic.fork q7 17 (fun h => q54) fun h => q51))))) (@Tropic.fork q7 (nat_lit 27) (Tropic.fork q7 22 (Tropic.fork q7 20 (Tropic.fork q7 19 (fun h => q55) fun h => q15) (Tropic.fork q7 21 (fun h => Scale.v ledgerD) fun h => q56))
       (Tropic.fork q7 24 (Tropic.fork q7 23 (fun h => q8) fun h => q58) (Tropic.fork q7 25 (fun h => q59) (Tropic.fork q7 26 (fun h => q60) fun h => q61)))) (@Tropic.fork q7 (nat_lit 32) (@Tropic.fork q7 (nat_lit 29) (Tropic.fork q7 28
       (fun h => q62) fun h => q63) (@Tropic.fork q7 (nat_lit 30) (fun (x96 : ℕ) => @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q62 (@Scale.R.val G 4)) (Tropic.fork q7 31 (fun h => q64) fun h => q65)))
       (Tropic.fork q7 34 (Tropic.fork q7 33 (fun h => q66) fun h => Scale.R.val (Bins.err g) * Scale.R.val (dragFee X q4)) (Tropic.fork q7 35 (fun h => q67) (Tropic.fork q7 36 (fun h => q46) fun h => q68))))))
     have q70 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q69 6 q25 227 rfl rfl) _ _ (Tropic.spot_intro q7 q69 5 q20 227 rfl rfl) _ _ q26
     have q71 := Tropic.Lin.ofZero _ _ true q25 _ (Tropic.Lin.rzNeg _ _ _ q70)
     have q75 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q69 q44 _ (@Tropic.spot_intro q7 q69 7 q44 227 rfl rfl) q47 _ (@Tropic.spot_intro q7 q69 8 q47 227 rfl rfl) _ _ (@Tropic.spot_intro q7 q69 9 _ 227 rfl rfl) rfl) _
       (@Tropic.Lin.rzPlus q7 q69 _ (@Tropic.Lin.radd q7 q69 _ _ (@Tropic.spot_intro q7 q69 9 _ 227 rfl rfl) q25 _ (Tropic.spot_intro q7 q69 6 q25 227 rfl rfl) _ _ (@Tropic.spot_intro q7 q69 10 _ 227 rfl rfl) rfl) _
       (@Tropic.Lin.radd q7 q69 q50 _ (@Tropic.spot_intro q7 q69 11 q50 227 rfl rfl) _ _ (@Tropic.spot_intro q7 q69 10 _ 227 rfl rfl) q27 _ (Tropic.spot_intro q7 q69 2 q27 227 rfl rfl) (@Tropic.Op.subRow q7 q27 _)))
     have q78 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v T) q9 q67) (@Iff.refl _) (spare q4)
     have q81 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v T) q9 q65) (@Iff.refl _) (spare u)
     have q83 := Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro q7 q69 30 _ 227 rfl rfl) _ _ (Tropic.spot_intro q7 q69 28 q62 227 rfl rfl) _ _ (@Tropic.Op.scaleMul q7 _ q62 _ 4 1 (@Tropic.Op.flipMul q7 q62 _ _ (@Tropic.Op.divRow q7 q62 _))
       (@Tropic.Op.scaleInv q7 _ 0 3 (Tropic.Op.castRow q7 4)))
     have q84 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q83) _ (@Tropic.Lin.rzTimes q7 q69 _ (@Tropic.Lin.radd q7 q69 _ _ (@Tropic.spot_intro q7 q69 30 _ 227 rfl rfl) q64 _ (Tropic.spot_intro q7 q69 31 q64 227 rfl rfl) q60 _
       (Tropic.spot_intro q7 q69 26 q60 227 rfl rfl) rfl) 4)
     have q86 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v T) q9 q58) (@Iff.refl _) (flat _ _ _ _ (@rect_oppSet _ q3 u s))
     let q92 := Q 510000000
     let q93 := Tropic.Step.zero q7
     have q95 := fun (q91 : Tropic.Good q7 false false q92) => @Iff.mp (0 < q92) (¬Tropic.Good q7 true true q92) (Tropic.Op.ltNot q7 q93 q92) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q7 q92 true q91)
     have q96 := Tropic.Step.cmp_link q7 (Scale.v ledgerD) q92 q9 (@And.right _ _ (@QS_cmp _)) q95
     let q101 := Tropic.Step.two q7
     have q106 := Iff.mp (@RTrop.lt G 0 m) (@Surf.pos _ _ _ _ _ qi1 _ _ _ _ h)
     have q108 := fun (q105 : Tropic.Good q7 false false q28) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val m)) (¬Tropic.Good q7 true true (Scale.R.val m)) (Tropic.Op.ltNot q7 q93 (Scale.R.val m)) q106
       (@Iff.mp _ _ (@Tropic.Step.inv_good q7 _ q28 rfl _ _) (@Tropic.Step.of_zero q7 q28 _ q105))
     have q110 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl)
     let q111 := Tropic.Mag.join q7 (Scale.v T) q63
     have q112 := Tropic.Mag.ofUnit _ _ q111 _ (Tropic.Mag.negUnit _ _ _ q110)
     have q116 := fun (q114 : Tropic.Good q7 false false q63) => @Iff.mp (0 < q63) (¬Tropic.Good q7 true true q63) (Tropic.Op.ltNot q7 q93 q63) (And.left (Q_large j)) (Tropic.Step.of_zero q7 q63 true q114)
     have q117 := Tropic.Mag.ofUnit _ _ q101 _ (Tropic.Mag.negUnit _ _ _ q110)
     have q120 := fun (q118 : Tropic.Good q7 false false q56) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q118)
     have q124 := @Iff.mp _ (¬Tropic.Cmp q7 q101 q63 q9) (Iff.refl (¬Grow 2 q63 1)) (And.right (Q_large j))
     have q125 := Tropic.checked q7 q69 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 227 29)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 227 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 227 29))))) 227 rfl rfl
     have q127 := fun (q113 : Tropic.Cmp q7 q101 q56 q9) => have q121 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q69 22 q56 227 rfl rfl) _ _ (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) q113 q120 (Tropic.Mag.rootMark q7 q101) :);
       have q122 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q69 22 q56 227 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q117 _ q121) (@Tropic.checked q7 q69 _ 227 rfl rfl) :); have q123 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q7 q69 29 q63 227 rfl rfl) _ _ (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) (@And.right _ _ (@QS_cmp j)) q116 q122 :); have q126 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) _ _
       (Tropic.spot_intro q7 q69 29 q63 227 rfl rfl) q124 q96 _ q123 q125 :); (Tropic.Mag.finish _ _ q126 :)
     have q128 := Tropic.Mag.weak _ _ _ q101 _ _ (Tropic.spot_intro q7 q69 22 q56 227 rfl rfl) _ _ (Tropic.spot_intro q7 q69 23 q8 227 rfl rfl) (Tropic.Step.cost_ub _ _ q127) q120 (Tropic.Mag.twoMark q7 q111)
     have q129 := Tropic.Step.cmp_link _ q101 _ _ (Tropic.Step.cost_ub _ _ q127) q120
     have q130 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q7 q111)
     have q131 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q69 23 q8 227 rfl rfl) _ _ (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) (@And.left _ _ (@QS_cmp j)) q129 q130
     have q132 := Tropic.Mag.plus _ _ _ _ q112 _ (Tropic.Mag.plus _ _ _ _ q128 _ q131)
     have q133 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q69 22 q56 227 rfl rfl) _ q132 (@Tropic.checked q7 q69 _ 227 rfl rfl)
     have q138 := fun (q136 : ¬Tropic.Cmp q7 (Scale.v T) q9 q53) => @Iff.mp _ (¬¬Grow (Scale.v T) 1 q53) (Iff.refl (¬Scale.Tiny T q53)) thick (@Iff.mpr _ _ (@Iff.refl _) q136)
     have q139 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q138) q96
     have q140 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q69 15 q53 227 rfl rfl) _ _ (Tropic.spot_intro q7 q69 25 q59 227 rfl rfl) rfl q139
     have q141 := Tropic.Mag.ofUnit _ _ q111 _ (Tropic.Mag.negUnit _ _ _ q140)
     have q152 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q7 q69 _ (@Tropic.Lin.rscale q7 q69 _ _ (@Tropic.spot_intro q7 q69 12 _ 227 rfl rfl) q9 _ (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2))) 16
     have q153 := Tropic.Lin.rzPlus _ _ _ q152 _ (@Tropic.Lin.rzTimes q7 q69 _ (@Tropic.Lin.radd q7 q69 q52 _ (@Tropic.spot_intro q7 q69 13 q52 227 rfl rfl) _ _ (@Tropic.spot_intro q7 q69 12 _ 227 rfl rfl) _ _
       (@Tropic.spot_intro q7 q69 14 _ 227 rfl rfl) rfl) 16)
     have q154 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q7 q69 q54 _ (Tropic.spot_intro q7 q69 17 q54 227 rfl rfl) _ _ (@Tropic.spot_intro q7 q69 16 _ 227 rfl rfl) 1 16 (@Tropic.Op.scaleMul q7 _ _ q54 1 16 rfl
       (@Tropic.Op.castRow q7 16)))
     have q155 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q7 q69 _ (@Tropic.Lin.radd q7 q69 _ _ (@Tropic.spot_intro q7 q69 14 _ 227 rfl rfl) q53 _ (Tropic.spot_intro q7 q69 15 q53 227 rfl rfl) _ _
       (@Tropic.spot_intro q7 q69 16 _ 227 rfl rfl) rfl) 16) _ q154
     have q156 := Tropic.Lin.ofZero _ _ true q54 _ (Tropic.Lin.rzPlus _ _ _ q153 _ q155)
     have q161 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q7 q69 _ (@Tropic.Lin.radd q7 q69 q52 _ (Tropic.spot_intro q7 q69 13 q52 227 rfl rfl) _ _ (@Tropic.spot_intro q7 q69 12 _ 227 rfl rfl) _ _
       (@Tropic.spot_intro q7 q69 14 _ 227 rfl rfl) rfl)) 16
     have q162 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q7 q69 _ (@Tropic.Lin.rscale q7 q69 _ _ (@Tropic.spot_intro q7 q69 12 _ 227 rfl rfl) q9 _ (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2)) 16) _ q161
     have q163 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q7 q69 _ (@Tropic.Lin.radd q7 q69 _ _ (@Tropic.spot_intro q7 q69 14 _ 227 rfl rfl) q53 _ (Tropic.spot_intro q7 q69 15 q53 227 rfl rfl) _ _
       (@Tropic.spot_intro q7 q69 16 _ 227 rfl rfl) rfl)) 16
     have q164 := Tropic.Lin.rzPlus _ _ _ q163 _ (@Tropic.Lin.rscale q7 q69 q54 _ (Tropic.spot_intro q7 q69 17 q54 227 rfl rfl) _ _ (@Tropic.spot_intro q7 q69 16 _ 227 rfl rfl) 1 16 (@Tropic.Op.scaleMul q7 _ _ q54 1 16 rfl
       (@Tropic.Op.castRow q7 16)))
     have q165 := Tropic.Lin.ofZero _ _ true q52 _ (Tropic.Lin.rzPlus _ _ _ q162 _ q164)
     have q168 := fun (q166 : ¬Tropic.Good q7 true false q9) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q166)
     have q169 := Tropic.Lin.ofGood _ _ _ q52 _ _ _ (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) (Classical.byContradiction q168)
     have q170 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 227 1)) q169 32
     have q173 := fun (q171 : ¬Tropic.Good q7 true false q59) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q53) (¬Tropic.Good q7 true true q53) (Tropic.Op.ltNot q7 q93 q53) (Iff.mp (@RTrop.lt G 0 (Bins.ht g)) hg)
       (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q53 q59 rfl _ _) (@Tropic.Step.sign_cover q7 q59 q171))
     have q174 := Iff.mp (Tropic.Step.inv_good q7 q53 q59 rfl true false) (Classical.byContradiction q173)
     have q175 := Tropic.Lin.ofGood _ _ _ q52 _ _ _ (Tropic.spot_intro q7 q69 15 q53 227 rfl rfl) q174
     have q176 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 227 15)) q175 16
     have q181 := Tropic.Op.flipMul q7 q51 (Tropic.Op.inv q7 2) q52 (Tropic.Op.divRow q7 q51 2)
     have q182 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
     have q183 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q69 13 q52 227 rfl rfl) _ _ (Tropic.spot_intro q7 q69 18 q51 227 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q181 q182)
     have q184 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q69 19 q55 227 rfl rfl) _ _ (Tropic.spot_intro q7 q69 18 q51 227 rfl rfl) _ _ (Tropic.spot_intro q7 q69 20 q15 227 rfl rfl) (Tropic.Op.subRow q7 q15 q51)
     have q185 := Tropic.Lin.ofZero _ _ true q15 _ (Tropic.Lin.rzPlus _ _ _ q183 _ q184)
     have q192 := fun (q190 : Tropic.Good q7 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q7 true true q15) (Tropic.Op.ltNot q7 q93 q15) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q7 q15 true q190)
     have q193 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Scale.v G) (Scale.v T))
     have q194 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q69 20 q15 227 rfl rfl) _ _ (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) (Ridge.room r) q192 (Tropic.Mag.rightMark _ _ _ _ q193)
     have q196 := Tropic.spot_intro q7 q69 21 (Scale.v ledgerD) 227 rfl rfl
     have q197 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v T) (Scale.v ledgerD) q9) (@Iff.refl _) (Ridge.far r)
     have q198 := Tropic.Mag.weak _ _ _ _ _ _ q196 _ _ (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) (@Surf.coarse _ _ _ _ _ qi1 _ _ _ _ h) (Tropic.Step.cmp_z _ _ _ _ q197) (Tropic.Mag.leftMark _ _ _ _ q193)
     have q199 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) _ _ q196 (@Iff.mp _ _ (@Iff.refl _) (@Ridge.far T j r)) q96 _ q198 (@Tropic.checked q7 q69 _ 227 rfl rfl)
     have q201 := fun (q189 : ¬Tropic.Cmp q7 (Scale.v G) q15 q9) => have q195 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) _ _ (Tropic.spot_intro q7 q69 20 q15 227 rfl rfl) q189 q96 _ q194
       (@Tropic.checked q7 q69 _ 227 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q195 q199) :)
     have q202 := Tropic.Op.impApp _ _ (@Scale.res_approx G q15) (Classical.byContradiction q201)
     have q203 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q9 q55) (@Iff.refl _) q202
     have q205 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) _ _ (Tropic.spot_intro q7 q69 20 q15 227 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) gapj) q96
     have q208 := fun (q188 : Tropic.Promo q7 true q15 q55) => have q204 := (Tropic.Step.cmp_link _ q101 _ _ (Tropic.Step.promo_cmp _ _ _ _ q188) q192 :); have q206 := (Tropic.Mag.weak _ _ _ q101 _ _
       (Tropic.spot_intro q7 q69 20 q15 227 rfl rfl) _ _ (Tropic.spot_intro q7 q69 19 q55 227 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q188) q192 (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q207 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q7 q69 19 q55 227 rfl rfl) _ _ (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) q203 q204 _ (Tropic.Mag.plus _ _ _ _ q205 _ q206) (@Tropic.checked q7 q69 _ 227 rfl rfl) :); (Tropic.Mag.finish _ _ q207 :)
     have q209 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q69 19 q55 227 rfl rfl) q208
     have q212 := fun (q180 : ¬Tropic.Promo q7 true q15 q52) => have q186 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q69 13 q52 227 rfl rfl) q180 :); have q187 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 227 13))) q186 2 :); have q210 := (Tropic.Lin.plus _ _ _ _ _ q187 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 19))) q209 :);
       (Tropic.Lin.finish q7 q69 true q15 true (Tropic.Pack.spot (Nat.pow 227 20)) (Tropic.spot_intro q7 q69 20 q15 227 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 227 13)) 2)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 227 18)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 227 19)) (Tropic.Pack.spot (Nat.pow 227 18))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 227 20))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 13))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 19))))) (Tropic.Lin.plus _ _ _ _ _ q185 _ q210) 0
          (@Tropic.checked q7 q69 _ 227 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q93 q15) (@And.left _ _ (@Q_large _))) :)
     have q213 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q212)
     have q215 := fun (q160 : ¬Tropic.Promo q7 true q52 q54) => have q177 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q69 17 q54 227 rfl rfl) q160 :); have q178 := (Tropic.Lin.plus _ _ _ _ _ q176 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 227 17))) q177 :); have q179 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q165 _ q170) _ q178 :);
       (Tropic.Lin.finish q7 q69 true q52 true (Tropic.Pack.spot (Nat.pow 227 13)) (Tropic.spot_intro q7 q69 13 q52 227 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 227 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 227 1)) 2))) 16) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 227 13)) (Tropic.Pack.spot (Nat.pow 227 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 14))))) 16)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 227 14)) (Tropic.Pack.spot (Nat.pow 227 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 16))))) 16) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 227 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times
          (Tropic.Pack.spot (Nat.pow 227 16)) 16))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 227 1)) 32)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 227 15)) 16) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 227 17))))) q179 15 (@Tropic.checked q7 q69 _ 227 rfl rfl) q213 :)
     have q216 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q215)
     have q217 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q212)
     have q218 := Tropic.Step.cmp_link _ q101 _ _ q216 (Tropic.Step.cmp_link _ q101 _ _ q217 q192)
     have q229 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q111)
     have q230 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q69 20 q15 227 rfl rfl) _ _ (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) (Ridge.room r) q192 q229
     have q244 := fun (q233 : ¬Tropic.Cmp q7 q101 q52 q15) => have q235 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q69 20 q15 227 rfl rfl) q233 :); have q240 := (fun (q234 : ¬Tropic.Promo q7 false q52 q55) =>
       have q236 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q69 19 q55 227 rfl rfl) q234 :); have q237 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 20))) q235 (Tropic.Pack.spot
       (Nat.pow 227 19)) q236 :); have q238 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q69 _ q52 _ (@Tropic.Lin.rzPlus q7 q69 _ (@Tropic.Lin.rzNeg q7 q69 _ q183) _ (@Tropic.Lin.rzNeg q7 q69 _ q184))) _ q237 :);
       (Tropic.Lin.finish q7 q69 true q52 true (Tropic.Pack.spot (Nat.pow 227 13)) (Tropic.spot_intro q7 q69 13 q52 227 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 227 13)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 227 18)) 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 227 19)) (Tropic.Pack.spot (Nat.pow 227 18)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 20)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 20))) (Tropic.Pack.spot (Nat.pow 227 19)))) q238 1 (@Tropic.checked q7 q69 _ 227 rfl rfl) q213 :) :);
       have q241 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q240) :); have q242 := (Tropic.Step.cmp_link _ q101 _ _ q241 (Tropic.Step.cmp_link _ q101 _ _ q217 q192) :); have q243 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q7 q69 19 q55 227 rfl rfl) _ _ (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) q203 q242 _ (@Tropic.Mag.plus q7 q69 _ _ q205 _ (@Tropic.Mag.plus q7 q69 _ _ (@Tropic.Mag.strong q7 q69 _ q101 q15 _
       (Tropic.spot_intro q7 q69 20 q15 227 rfl rfl) q52 _ (Tropic.spot_intro q7 q69 13 q52 227 rfl rfl) q233 q192) _ (@Tropic.Mag.weak q7 q69 _ q101 q52 _ (Tropic.spot_intro q7 q69 13 q52 227 rfl rfl) q55 _
       (Tropic.spot_intro q7 q69 19 q55 227 rfl rfl) q241 (Tropic.Step.cmp_link _ q101 _ _ q217 q192) (Tropic.Mag.twoMark q7 (Scale.v G))))) (@Tropic.checked q7 q69 _ 227 rfl rfl) :); (Tropic.Mag.finish _ _ q243 :)
     have q245 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q69 13 q52 227 rfl rfl) _ _ (Tropic.spot_intro q7 q69 20 q15 227 rfl rfl) (Classical.byContradiction q244) (Tropic.Step.cmp_link _ q101 _ _ q217 q192)
       (Tropic.Mag.twoMark q7 q111)
     have q258 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q215)
     have q275 := fun (q273 : ¬Tropic.Good q7 true false q54) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q215) (Tropic.Step.sign_cover _ _ q273)
     have q358 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q9 q68) (@Iff.refl _) (tail u)
     have q360 := Tropic.Lin.ofZero _ _ true q47 _ (@Tropic.Lin.rzNeg q7 q69 _ (@Tropic.Lin.rscale q7 q69 q47 _ (Tropic.spot_intro q7 q69 8 q47 227 rfl rfl) q46 _ (@Tropic.spot_intro q7 q69 36 q46 227 rfl rfl) 1 4
       (@Tropic.Op.scaleMul q7 _ q46 q47 1 4 rfl (Tropic.Op.castRow q7 4))))
     have q376 := @Iff.mp (q27 ≤ Scale.R.val (q48 + q49)) (Tropic.Good q7 true true q50) (@Tropic.Op.leSub q7 q27 _) (@Iff.mp _ _ (@RTrop.le G q5 _) b)
     have q377 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q7 q69 11 q50 227 rfl rfl) q376
     have q382 := @bill_nn _ _ _ _ _ qi1 _ g s u q4 (fun (q381 : Probe) => lx q381)
     have q383 := @Iff.mp _ (Tropic.Good q7 true false q27) (@RTrop.le G 0 q5) q382
     have q399 := fun (q1 : ¬Small (QS j) m q5) => have q90 := (fun (q89 : ¬Tropic.Cmp q7 q8 q9 q29) => q1 (@Iff.mpr _ _ (@Iff.refl _) q89) :); have q99 := (fun (q88 : Tropic.Good q7 false false q27) =>
       have q97 := (Tropic.Step.prod_left q7 q27 q28 q29 (Tropic.Op.divRow q7 q27 (Scale.R.val m)) q88 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q90) q96 q97 :) :); have q134 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) _ _ (Tropic.spot_intro q7 q69 4 q29 227 rfl rfl) (Classical.byContradiction q90) q96 q133 :); have q135 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q69 _ _
       (@Tropic.Mag.ofMul q7 q69 q27 _ (Tropic.spot_intro q7 q69 2 q27 227 rfl rfl) q28 _ (@Tropic.spot_intro q7 q69 3 q28 227 rfl rfl) q29 _ (@Tropic.spot_intro q7 q69 4 q29 227 rfl rfl) (Tropic.Op.divRow q7 q27 (Scale.R.val m))
       (@Tropic.Step.cmp_link q7 q8 q9 q29 (Classical.byContradiction q90) q96))) _ q134 :); have q228 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q69 q111 _ (@Tropic.Mag.ofMul q7 q69 q27 _
       (Tropic.spot_intro q7 q69 2 q27 227 rfl rfl) q28 _ (@Tropic.spot_intro q7 q69 3 q28 227 rfl rfl) q29 _ (Tropic.spot_intro q7 q69 4 q29 227 rfl rfl) (Tropic.Op.divRow q7 q27 (Scale.R.val m)) (@Tropic.Step.cmp_link q7 q8 q9 q29
       (Classical.byContradiction q90) q96))) _ (@Tropic.Mag.plus q7 q69 q111 _ q134 _ q141) :); have q354 := (fun (q76 : Tropic.Promo q7 true q27 q44) => have q103 := (fun (q87 : Tropic.Good q7 false false q60) =>
       have q100 := (Tropic.Step.prod_left q7 q60 q59 q61 (Tropic.Op.divRow q7 q60 q53) q87 :); (Tropic.Step.cmp_link _ q101 _ _ (Tropic.Step.promo_cmp _ _ _ _ q76) q99 (Tropic.Step.prod_right q7 q54 q61 q44 rfl q100) :) :);
       have q144 := (fun (q142 : Tropic.Good q7 false false q61) => Tropic.Step.cmp_link _ q101 _ _ (Tropic.Step.promo_cmp _ _ _ _ q76) q99 (Tropic.Step.prod_right q7 q54 q61 q44 rfl q142) :); have q145 := (Tropic.Mag.ofMul _ _ _ _
       (Tropic.spot_intro q7 q69 26 q60 227 rfl rfl) _ _ (Tropic.spot_intro q7 q69 25 q59 227 rfl rfl) _ _ (Tropic.spot_intro q7 q69 27 q61 227 rfl rfl) (Tropic.Op.divRow q7 q60 q53) q144 :); have q146 := (Tropic.Mag.plus _ _ _ _ q141 _
       (Tropic.Mag.ofUnit _ _ q111 _ q145) :); have q149 := (Tropic.Mag.weak _ _ _ q101 _ _ (Tropic.spot_intro q7 q69 2 q27 227 rfl rfl) _ _ (Tropic.spot_intro q7 q69 7 q44 227 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q76) q99
       (Tropic.Mag.twoMark q7 q111) :); have q158 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q111 _ q145) _ (@Tropic.Mag.ofUnit q7 q69 q111 _ (@Tropic.Mag.ofMul q7 q69 q54 _ (Tropic.spot_intro q7 q69 17 q54 227 rfl rfl) q61 _
       (Tropic.spot_intro q7 q69 27 q61 227 rfl rfl) q44 _ (Tropic.spot_intro q7 q69 7 q44 227 rfl rfl) rfl (@Tropic.Step.cmp_link q7 q101 q27 q44 (Tropic.Step.promo_cmp _ _ _ _ q76) q99))) :); have q159 := (Tropic.Mag.plus _ _ _ _ q135 _
       (Tropic.Mag.plus _ _ _ _ q141 _ q158) :); have q231 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q69 q111 _ (@Tropic.Mag.ofMul q7 q69 q54 _ (Tropic.spot_intro q7 q69 17 q54 227 rfl rfl) q61 _
       (Tropic.spot_intro q7 q69 27 q61 227 rfl rfl) q44 _ (Tropic.spot_intro q7 q69 7 q44 227 rfl rfl) rfl (@Tropic.Step.cmp_link q7 q101 q27 q44 (Tropic.Step.promo_cmp _ _ _ _ q76) q99))) _ q230 :); have q232 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.ofUnit _ _ q111 _ q145) _ q231 :); have q266 := (fun (q85 : Tropic.Promo q7 true q60 q62) => have q104 := (Tropic.Step.cmp_link _ q101 _ _ (Tropic.Step.promo_cmp _ _ _ _ q85) q103 :);
       have q109 := (Tropic.Step.prod_nz _ q62 _ q58 (Tropic.Op.divRow q7 q62 (Scale.R.val m)) q104 q108 :); have q147 := (Tropic.Mag.ofUnit _ _ q111 _ (@Tropic.Mag.negUnit q7 q69 _ (@Tropic.Mag.ofMul q7 q69 q62 _
       (Tropic.spot_intro q7 q69 28 q62 227 rfl rfl) q28 _ (@Tropic.spot_intro q7 q69 3 q28 227 rfl rfl) q58 _ (Tropic.spot_intro q7 q69 24 q58 227 rfl rfl) (Tropic.Op.divRow q7 q62 (Scale.R.val m)) q109)) :);
       have q148 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q69 q111 _ (@Tropic.Mag.ofMul q7 q69 q54 _ (@Tropic.spot_intro q7 q69 17 q54 227 rfl rfl) q61 _ (Tropic.spot_intro q7 q69 27 q61 227 rfl rfl) q44 _
       (Tropic.spot_intro q7 q69 7 q44 227 rfl rfl) rfl (@Tropic.Step.cmp_link q7 q101 q27 q44 (Tropic.Step.promo_cmp _ _ _ _ q76) q99))) _ q147 :); have q150 := (Tropic.Mag.weak _ _ _ q101 _ _
       (Tropic.spot_intro q7 q69 26 q60 227 rfl rfl) _ _ (Tropic.spot_intro q7 q69 28 q62 227 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q85) q103 (Tropic.Mag.twoMark q7 q111) :); have q224 := (fun (q157 : Tropic.Cmp q7 q101 q54 q9) =>
       have q219 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q69 17 q54 227 rfl rfl) _ _ (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) q157 q218 (Tropic.Mag.twoMark q7 q111) :); have q220 := (Tropic.Mag.plus _ _ _ _ q149 _
       (Tropic.Mag.plus _ _ _ _ q150 _ q219) :); have q221 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q69 q111 _ (@Tropic.Mag.weak q7 q69 q111 _ q9 _ (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) q53 _
       (Tropic.spot_intro q7 q69 15 q53 227 rfl rfl) (Classical.byContradiction q138) q96 (@Tropic.Mag.leftMark q7 q111 _ q63 (Tropic.Mag.rootMark q7 q111))) _ q147) _ q220 :); have q222 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q7 q69 24 q58 227 rfl rfl) _ _ (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) q86 q109 _ (Tropic.Mag.plus _ _ _ _ q159 _ q221) (@Tropic.checked q7 q69 _ 227 rfl rfl) :); have q223 := (Tropic.Mag.joinOut _ _ _ _ q222
       (@Tropic.Mag.forceOut q7 q69 q111 q63 q9 _ (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) q15 _ (Tropic.spot_intro q7 q69 20 q15 227 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) gapj) q96 _ (@Tropic.Mag.weak q7 q69 q111 _ q15 _
       (Tropic.spot_intro q7 q69 20 q15 227 rfl rfl) q9 _ (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) (Ridge.room r) q192 (@Tropic.Mag.leftMark q7 q111 _ q63 (Tropic.Mag.rootMark q7 q111))) (@Tropic.checked q7 q69 _ 227 rfl rfl)) :);
       (Tropic.Mag.finish _ _ q223 :) :); have q225 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) q224 :); have q226 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 227 1))) q225 32 :); have q252 := (fun (q227 : Tropic.Cmp q7 q101 q54 q52) => have q246 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q69 17 q54 227 rfl rfl) _ _
       (Tropic.spot_intro q7 q69 13 q52 227 rfl rfl) q227 q218 (Tropic.Mag.twoMark q7 q111) :); have q247 := (Tropic.Mag.plus _ _ _ _ q150 _ (Tropic.Mag.plus _ _ _ _ q245 _ q246) :); have q248 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.plus q7 q69 q111 _ (@Tropic.Mag.weak q7 q69 q111 _ q9 _ (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) q53 _ (Tropic.spot_intro q7 q69 15 q53 227 rfl rfl) (Classical.byContradiction q138) q96 q229) _
       (@Tropic.Mag.plus q7 q69 q111 _ q147 _ q149)) _ q247 :); have q249 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q228 _ q232) _ q248 :); have q250 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q7 q69 24 q58 227 rfl rfl) _ _ (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) q86 q109 _ q249 (@Tropic.checked q7 q69 _ 227 rfl rfl) :); have q251 := (Tropic.Mag.joinOut _ _ _ _ q250
       (@Tropic.Mag.forceOut q7 q69 q111 q63 q9 _ (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) q15 _ (Tropic.spot_intro q7 q69 20 q15 227 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) gapj) q96 _ q230 (@Tropic.checked q7 q69 _ 227 rfl rfl)) :);
       (Tropic.Mag.finish _ _ q251 :) :); have q253 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q69 13 q52 227 rfl rfl) q252 :); have q254 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 227 13))) q253 16 :); have q260 := (fun (q151 : ¬Tropic.Cmp q7 q101 q54 q53) => have q255 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q69 15 q53 227 rfl rfl) q151 :);
       have q256 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 15))) q255 16 :); have q257 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q156 _ q226) _ (Tropic.Lin.plus _ _ _ _ _ q254 _ q256) :);
       (Tropic.Lin.finish q7 q69 true q54 true (Tropic.Pack.spot (Nat.pow 227 17)) (Tropic.spot_intro q7 q69 17 q54 227 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 227 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 227 1)) 2)))) 16) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 227 13)) (Tropic.Pack.spot (Nat.pow 227 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 14)))) 16)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 227 14))
       (Tropic.Pack.spot (Nat.pow 227 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 16)))) 16) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 227 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 227 16)) 16)))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 1))) 32)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 13))) 16)
       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 15))) 16))) q257 0 (@Tropic.checked q7 q69 _ 227 rfl rfl) q258 :) :); have q261 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q69 17 q54 227 rfl rfl) _ _
       (Tropic.spot_intro q7 q69 15 q53 227 rfl rfl) (Classical.byContradiction q260) q218 (Tropic.Mag.twoMark q7 q111) :); have q262 := (Tropic.Mag.plus _ _ _ _ q149 _ (Tropic.Mag.plus _ _ _ _ q150 _ q261) :);
       have q263 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q135 _ q146) _ (Tropic.Mag.plus _ _ _ _ q148 _ q262) :); have q264 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q69 24 q58 227 rfl rfl) _ _
       (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) q86 q109 _ q263 (@Tropic.checked q7 q69 _ 227 rfl rfl) :); have q265 := (Tropic.Mag.joinOut _ _ _ _ q264 (@Tropic.Mag.forceOut q7 q69 q111 q63 q9 _
       (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) q15 _ (Tropic.spot_intro q7 q69 20 q15 227 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) gapj) q96 _ q230 (@Tropic.checked q7 q69 _ 227 rfl rfl)) :); (Tropic.Mag.finish _ _ q265 :) :);
       have q267 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q69 28 q62 227 rfl rfl) q266 :); have q352 := (fun (q77 : ¬Tropic.Good q7 true true q44) => have q278 := (fun (q272 : Tropic.Good q7 true true q60) =>
       have q276 := (Tropic.Step.prod_sign q7 q60 q59 q61 (Tropic.Op.divRow q7 q60 q53) true false q272 (Classical.byContradiction q173) :); have q277 := (Tropic.Step.prod_sign q7 q54 q61 q44 rfl false true
       (Classical.byContradiction q275) q276 :); (q77 q277 :) :); have q280 := (fun (q82 : ¬Tropic.Promo q7 true q60 q64) => have q268 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q69 31 q64 227 rfl rfl) q82 :);
       have q269 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 31))) q268 4 :); have q270 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 28))) q267 _ q269 :);
       have q271 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q60 _ q84) _ q270 :); (Tropic.Lin.finish q7 q69 true q60 true (Tropic.Pack.spot (Nat.pow 227 26)) (Tropic.spot_intro q7 q69 26 q60 227 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 227 30)) 4) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 227 28)) 1)))) (Tropic.Pack.times (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 227 30)) (Tropic.Pack.spot (Nat.pow 227 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 26)))) 4)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 28)))
       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 31))) 4))) q271 3 (@Tropic.checked q7 q69 _ 227 rfl rfl) q278 :) :); have q281 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q280) :);
       have q285 := (Tropic.Mag.weak _ _ _ q101 _ _ (Tropic.spot_intro q7 q69 26 q60 227 rfl rfl) _ _ (Tropic.spot_intro q7 q69 31 q64 227 rfl rfl) q281 q103 (Tropic.Mag.twoMark q7 q111) :); have q313 := (fun
       (q80 : Tropic.Promo q7 true q64 q66) => have q282 := (Tropic.Step.cmp_link _ q101 _ _ (Tropic.Step.promo_cmp _ _ _ _ q80) (Tropic.Step.cmp_link _ q101 _ _ q281 q103) :); have q283 := (Tropic.Step.prod_nz _ q66 _ q65
       (Tropic.Op.divRow q7 q66 (Scale.R.val m)) q282 q108 :); have q284 := (Tropic.Mag.ofUnit _ _ q111 _ (@Tropic.Mag.negUnit q7 q69 _ (@Tropic.Mag.ofMul q7 q69 q66 _ (Tropic.spot_intro q7 q69 33 q66 227 rfl rfl) q28 _
       (@Tropic.spot_intro q7 q69 3 q28 227 rfl rfl) q65 _ (Tropic.spot_intro q7 q69 32 q65 227 rfl rfl) (Tropic.Op.divRow q7 q66 (Scale.R.val m)) q283)) :); have q286 := (Tropic.Mag.weak _ _ _ q101 _ _
       (Tropic.spot_intro q7 q69 31 q64 227 rfl rfl) _ _ (Tropic.spot_intro q7 q69 33 q66 227 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q80) (Tropic.Step.cmp_link _ q101 _ _ q281 q103) (Tropic.Mag.twoMark q7 q111) :); have q292 := (fun
       (q288 : Tropic.Cmp q7 q101 q54 q9) => have q289 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q69 q111 _ (@Tropic.Mag.weak q7 q69 q111 _ q9 _ (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) q53 _
       (Tropic.spot_intro q7 q69 15 q53 227 rfl rfl) (Classical.byContradiction q138) q96 q229) _ (Tropic.Mag.plus _ _ _ _ q284 _ q149)) _ (@Tropic.Mag.plus q7 q69 q111 _ q285 _ (@Tropic.Mag.plus q7 q69 q111 _ q286 _
       (@Tropic.Mag.weak q7 q69 q111 q101 q54 _ (Tropic.spot_intro q7 q69 17 q54 227 rfl rfl) q9 _ (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) q288 q218 (Tropic.Mag.twoMark q7 q111)))) :); have q290 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q7 q69 32 q65 227 rfl rfl) _ _ (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) q81 q283 _ (Tropic.Mag.plus _ _ _ _ q159 _ q289) (@Tropic.checked q7 q69 _ 227 rfl rfl) :); have q291 := (Tropic.Mag.joinOut _ _ _ _ q290
       (@Tropic.Mag.forceOut q7 q69 q111 q63 q9 _ (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) q15 _ (Tropic.spot_intro q7 q69 20 q15 227 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) gapj) q96 _ q230 (@Tropic.checked q7 q69 _ 227 rfl rfl)) :);
       (Tropic.Mag.finish _ _ q291 :) :); have q293 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) q292 :); have q294 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 227 1))) q293 32 :); have q300 := (fun (q295 : Tropic.Cmp q7 q101 q54 q52) => have q296 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q69 q111 _ (@Tropic.Mag.weak q7 q69 q111 _ q9 _
       (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) q53 _ (Tropic.spot_intro q7 q69 15 q53 227 rfl rfl) (Classical.byContradiction q138) q96 q229) _ (Tropic.Mag.plus _ _ _ _ q284 _ q149)) _ (@Tropic.Mag.plus q7 q69 q111 _
       (@Tropic.Mag.plus q7 q69 q111 _ q285 _ q286) _ (@Tropic.Mag.plus q7 q69 q111 _ q245 _ (@Tropic.Mag.weak q7 q69 q111 q101 q54 _ (Tropic.spot_intro q7 q69 17 q54 227 rfl rfl) q52 _
       (Tropic.spot_intro q7 q69 13 q52 227 rfl rfl) q295 q218 (Tropic.Mag.twoMark q7 q111)))) :); have q297 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q228 _ q232) _ q296 :); have q298 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q7 q69 32 q65 227 rfl rfl) _ _ (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) q81 q283 _ q297 (@Tropic.checked q7 q69 _ 227 rfl rfl) :); have q299 := (Tropic.Mag.joinOut _ _ _ _ q298
       (@Tropic.Mag.forceOut q7 q69 q111 q63 q9 _ (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) q15 _ (Tropic.spot_intro q7 q69 20 q15 227 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) gapj) q96 _ q230 (@Tropic.checked q7 q69 _ 227 rfl rfl)) :);
       (Tropic.Mag.finish _ _ q299 :) :); have q301 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q69 13 q52 227 rfl rfl) q300 :); have q302 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 227 13))) q301 16 :); have q307 := (fun (q287 : ¬Tropic.Cmp q7 q101 q54 q53) => have q303 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q69 15 q53 227 rfl rfl) q287 :);
       have q304 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 15))) q303 16 :); have q305 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q156 _ q294) _ (Tropic.Lin.plus _ _ _ _ _ q302 _ q304) :);
       (Tropic.Lin.finish q7 q69 true q54 true (Tropic.Pack.spot (Nat.pow 227 17)) (Tropic.spot_intro q7 q69 17 q54 227 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 227 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 227 1)) 2)))) 16) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 227 13)) (Tropic.Pack.spot (Nat.pow 227 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 14)))) 16)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 227 14))
       (Tropic.Pack.spot (Nat.pow 227 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 16)))) 16) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 227 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 227 16)) 16)))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 1))) 32)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 13))) 16)
       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 15))) 16))) q305 0 (@Tropic.checked q7 q69 _ 227 rfl rfl) q258 :) :); have q308 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q69 17 q54 227 rfl rfl) _ _
       (Tropic.spot_intro q7 q69 15 q53 227 rfl rfl) (Classical.byContradiction q307) q218 (Tropic.Mag.twoMark q7 q111) :); have q309 := (Tropic.Mag.plus _ _ _ _ q285 _ (Tropic.Mag.plus _ _ _ _ q286 _ q308) :);
       have q310 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q284 _ q149) _ q309 :); have q311 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q69 32 q65 227 rfl rfl) _ _
       (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) q81 q283 _ (Tropic.Mag.plus _ _ _ _ q159 _ q310) (@Tropic.checked q7 q69 _ 227 rfl rfl) :); have q312 := (Tropic.Mag.joinOut _ _ _ _ q311 (@Tropic.Mag.forceOut q7 q69 q111 q63 q9 _
       (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) q15 _ (Tropic.spot_intro q7 q69 20 q15 227 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) gapj) q96 _ q230 (@Tropic.checked q7 q69 _ 227 rfl rfl)) :); (Tropic.Mag.finish _ _ q312 :) :);
       have q314 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q69 33 q66 227 rfl rfl) q313 :); have q317 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q280) :); have q319 := (fun
       (q79 : ¬Tropic.Promo q7 true q64 (Scale.R.val (Bins.err g) * Scale.R.val (dragFee X q4))) => have q315 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 33))) q314 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 227 34))) (@Tropic.Lin.ofNotPromo q7 q69 q64 _ _ _ (@Tropic.spot_intro q7 q69 34 _ 227 rfl rfl) q79) :); have q316 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q69 _ q64 _ (@Tropic.Lin.radd q7 q69 q66 _
       (@Tropic.spot_intro q7 q69 33 q66 227 rfl rfl) _ _ (@Tropic.spot_intro q7 q69 34 _ 227 rfl rfl) q64 _ (Tropic.spot_intro q7 q69 31 q64 227 rfl rfl) rfl)) _ q315 :); (Tropic.Lin.finish q7 q69 true q64 true (Tropic.Pack.spot
       (Nat.pow 227 31)) (Tropic.spot_intro q7 q69 31 q64 227 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 227 33)) (Tropic.Pack.spot (Nat.pow 227 34))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 227 31)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 34))))) q316 0 (@Tropic.checked q7 q69 _ 227 rfl rfl) q317 :) :);
       have q320 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q319) :); have q321 := (Tropic.Step.cmp_link _ q101 _ _ q320 (Tropic.Step.cmp_link _ q101 _ _ q281 q103) :); have q322 := (Tropic.Step.prod_nz _ (Scale.R.val
       (Bins.err g) * Scale.R.val (dragFee X q4)) _ q67 (@Tropic.Op.divRow q7 _ _) q321 q108 :); have q323 := (Tropic.Mag.ofUnit _ _ q111 _ (@Tropic.Mag.negUnit q7 q69 _ (@Tropic.Mag.ofMul q7 q69 _ _
       (@Tropic.spot_intro q7 q69 34 _ 227 rfl rfl) q28 _ (@Tropic.spot_intro q7 q69 3 q28 227 rfl rfl) q67 _ (Tropic.spot_intro q7 q69 35 q67 227 rfl rfl) (@Tropic.Op.divRow q7 _ _) q322)) :); have q330 := (fun
       (q325 : Tropic.Cmp q7 q101 q54 q9) => have q326 := (Tropic.Mag.plus _ _ _ _ q285 _ (@Tropic.Mag.plus q7 q69 q111 _ (@Tropic.Mag.weak q7 q69 q111 q101 q64 _ (Tropic.spot_intro q7 q69 31 q64 227 rfl rfl) _ _
       (@Tropic.spot_intro q7 q69 34 _ 227 rfl rfl) q320 (Tropic.Step.cmp_link _ q101 _ _ q281 q103) (Tropic.Mag.twoMark q7 q111)) _ (@Tropic.Mag.weak q7 q69 q111 q101 q54 _ (Tropic.spot_intro q7 q69 17 q54 227 rfl rfl) q9 _
       (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) q325 q218 (Tropic.Mag.twoMark q7 q111))) :); have q327 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q69 q111 _ (@Tropic.Mag.weak q7 q69 q111 _ q9 _
       (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) q53 _ (Tropic.spot_intro q7 q69 15 q53 227 rfl rfl) (Classical.byContradiction q138) q96 q229) _ (Tropic.Mag.plus _ _ _ _ q323 _ q149)) _ q326 :);
       have q328 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q69 35 q67 227 rfl rfl) _ _ (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) q78 q322 _ (Tropic.Mag.plus _ _ _ _ q159 _ q327) (@Tropic.checked q7 q69 _ 227 rfl rfl) :);
       have q329 := (Tropic.Mag.joinOut _ _ _ _ q328 (@Tropic.Mag.forceOut q7 q69 q111 q63 q9 _ (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) q15 _ (Tropic.spot_intro q7 q69 20 q15 227 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) gapj) q96 _ q230
       (@Tropic.checked q7 q69 _ 227 rfl rfl)) :); (Tropic.Mag.finish _ _ q329 :) :); have q331 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) q330 :); have q332 := (Tropic.Lin.times _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 1))) q331 32 :); have q339 := (fun (q333 : Tropic.Cmp q7 q101 q54 q52) => have q334 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q69 q111 _ q285 _
       (@Tropic.Mag.weak q7 q69 q111 q101 q64 _ (Tropic.spot_intro q7 q69 31 q64 227 rfl rfl) _ _ (@Tropic.spot_intro q7 q69 34 _ 227 rfl rfl) q320 (Tropic.Step.cmp_link _ q101 _ _ q281 q103) (Tropic.Mag.twoMark q7 q111))) _
       (@Tropic.Mag.plus q7 q69 q111 _ q245 _ (@Tropic.Mag.weak q7 q69 q111 q101 q54 _ (Tropic.spot_intro q7 q69 17 q54 227 rfl rfl) q52 _ (Tropic.spot_intro q7 q69 13 q52 227 rfl rfl) q333 q218 (Tropic.Mag.twoMark q7 q111))) :);
       have q335 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q69 q111 _ (@Tropic.Mag.weak q7 q69 q111 _ q9 _ (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) q53 _ (Tropic.spot_intro q7 q69 15 q53 227 rfl rfl)
       (Classical.byContradiction q138) q96 q229) _ (Tropic.Mag.plus _ _ _ _ q323 _ q149)) _ q334 :); have q336 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q228 _ q232) _ q335 :); have q337 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q7 q69 35 q67 227 rfl rfl) _ _ (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) q78 q322 _ q336 (@Tropic.checked q7 q69 _ 227 rfl rfl) :); have q338 := (Tropic.Mag.joinOut _ _ _ _ q337
       (@Tropic.Mag.forceOut q7 q69 q111 q63 q9 _ (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) q15 _ (Tropic.spot_intro q7 q69 20 q15 227 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) gapj) q96 _ q230 (@Tropic.checked q7 q69 _ 227 rfl rfl)) :);
       (Tropic.Mag.finish _ _ q338 :) :); have q340 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q69 13 q52 227 rfl rfl) q339 :); have q341 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 227 13))) q340 16 :); have q346 := (fun (q324 : ¬Tropic.Cmp q7 q101 q54 q53) => have q342 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q69 15 q53 227 rfl rfl) q324 :);
       have q343 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 15))) q342 16 :); have q344 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q156 _ q332) _ (Tropic.Lin.plus _ _ _ _ _ q341 _ q343) :);
       (Tropic.Lin.finish q7 q69 true q54 true (Tropic.Pack.spot (Nat.pow 227 17)) (Tropic.spot_intro q7 q69 17 q54 227 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 227 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 227 1)) 2)))) 16) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 227 13)) (Tropic.Pack.spot (Nat.pow 227 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 14)))) 16)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 227 14))
       (Tropic.Pack.spot (Nat.pow 227 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 16)))) 16) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 227 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 227 16)) 16)))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 1))) 32)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 13))) 16)
       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 15))) 16))) q344 0 (@Tropic.checked q7 q69 _ 227 rfl rfl) q258 :) :); have q347 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q69 17 q54 227 rfl rfl) _ _
       (Tropic.spot_intro q7 q69 15 q53 227 rfl rfl) (Classical.byContradiction q346) q218 (Tropic.Mag.twoMark q7 q111) :); have q348 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q69 q111 q101 q64 _
       (Tropic.spot_intro q7 q69 31 q64 227 rfl rfl) _ _ (@Tropic.spot_intro q7 q69 34 _ 227 rfl rfl) q320 (Tropic.Step.cmp_link _ q101 _ _ q281 q103) (Tropic.Mag.twoMark q7 q111)) _ q347 :); have q349 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q323 _ q149) _ (Tropic.Mag.plus _ _ _ _ q285 _ q348) :); have q350 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q69 35 q67 227 rfl rfl) _ _ (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) q78 q322 _
       (Tropic.Mag.plus _ _ _ _ q159 _ q349) (@Tropic.checked q7 q69 _ 227 rfl rfl) :); have q351 := (Tropic.Mag.joinOut _ _ _ _ q350 (@Tropic.Mag.forceOut q7 q69 q111 q63 q9 _ (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) q15 _
       (Tropic.spot_intro q7 q69 20 q15 227 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) gapj) q96 _ q230 (@Tropic.checked q7 q69 _ 227 rfl rfl)) :); (Tropic.Mag.finish _ _ q351 :) :); (Tropic.Step.promo_sign _ _ _ _ q76
       (Classical.byContradiction q352) :) :); have q355 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q69 7 q44 227 rfl rfl) q354 :); have q356 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q27 _ q75)
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 7))) q355 :); have q368 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) _ _ (Tropic.spot_intro q7 q69 4 q29 227 rfl rfl) (Classical.byContradiction q90) q96
       (Tropic.Mag.rootMark q7 q8) :); have q369 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q69 q8 _ (@Tropic.Mag.ofMul q7 q69 q27 _ (Tropic.spot_intro q7 q69 2 q27 227 rfl rfl) q28 _
       (@Tropic.spot_intro q7 q69 3 q28 227 rfl rfl) q29 _ (Tropic.spot_intro q7 q69 4 q29 227 rfl rfl) (Tropic.Op.divRow q7 q27 (Scale.R.val m)) (@Tropic.Step.cmp_link q7 q8 q9 q29 (Classical.byContradiction q90) q96))) _ q368 :);
       have q373 := (fun (q357 : Tropic.Promo q7 true q27 q47) => have q364 := (fun (q359 : ¬Tropic.Promo q7 true q47 q46) => have q361 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q69 36 q46 227 rfl rfl) q359 :);
       have q362 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 36))) q361 4 :); (Tropic.Lin.finish q7 q69 true q47 true (Tropic.Pack.spot (Nat.pow 227 8)) (Tropic.spot_intro q7 q69 8 q47 227 rfl rfl)
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 227 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 227 36)) 4)))) (Tropic.Pack.times (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 227 36))) 4)) (Tropic.Lin.plus _ _ _ _ _ q360 _ q362) 0 (@Tropic.checked q7 q69 _ 227 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q357) :) :); have q365 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction q364) :); have q366 := (Tropic.Step.cmp_link _ q101 _ _ (Tropic.Step.promo_cmp _ _ _ _ q357) q99 :); have q367 := (Tropic.Step.prod_nz q7 q46 q28 q68 (Tropic.Op.divRow q7 q46 (Scale.R.val m))
       (Tropic.Step.cmp_link _ q101 _ _ q365 q366) q108 :); have q370 := (Tropic.Mag.ofUnit _ _ q8 _ (@Tropic.Mag.negUnit q7 q69 _ (@Tropic.Mag.ofMul q7 q69 q46 _ (Tropic.spot_intro q7 q69 36 q46 227 rfl rfl) q28 _
       (@Tropic.spot_intro q7 q69 3 q28 227 rfl rfl) q68 _ (Tropic.spot_intro q7 q69 37 q68 227 rfl rfl) (Tropic.Op.divRow q7 q46 (Scale.R.val m)) q367)) :); have q371 := (Tropic.Mag.plus _ _ _ _ q370 _ (@Tropic.Mag.plus q7 q69 q8 _
       (@Tropic.Mag.weak q7 q69 q8 q101 q27 _ (Tropic.spot_intro q7 q69 2 q27 227 rfl rfl) q47 _ (Tropic.spot_intro q7 q69 8 q47 227 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q357) q99 (@Tropic.Mag.twoMark q7 q8)) _
       (@Tropic.Mag.weak q7 q69 q8 q101 q47 _ (Tropic.spot_intro q7 q69 8 q47 227 rfl rfl) q46 _ (Tropic.spot_intro q7 q69 36 q46 227 rfl rfl) q365 q366 (@Tropic.Mag.twoMark q7 q8))) :); have q372 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q7 q69 37 q68 227 rfl rfl) _ _ (Tropic.spot_intro q7 q69 1 q9 227 rfl rfl) q358 q367 _ (Tropic.Mag.plus _ _ _ _ q369 _ q371) (@Tropic.checked q7 q69 _ 227 rfl rfl) :); (Tropic.Mag.finish _ _ q372 :) :);
       have q374 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q69 8 q47 227 rfl rfl) q373 :); have q386 := (fun (q380 : Tropic.Good q7 true true q27) => have q384 := (Tropic.Step.prod_left q7 q27 q28 q29
       (Tropic.Op.divRow q7 q27 (Scale.R.val m)) (Tropic.Step.sign_zero _ _ q383 q380) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q90) q96 q384 :) :); have q388 := (fun (q74 : ¬Tropic.Promo q7 true q27 q25) =>
       have q375 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q69 6 q25 227 rfl rfl) q74 :); have q378 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 6))) q375 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 227 11))) q377 :); have q379 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 8))) q374 _ q378 :); (Tropic.Lin.finish q7 q69 true q27 true (Tropic.Pack.spot (Nat.pow 227 2))
       (Tropic.spot_intro q7 q69 2 q27 227 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 227 7)) (Tropic.Pack.spot (Nat.pow 227 8))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 227 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 227 9)) (Tropic.Pack.spot (Nat.pow 227 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 10))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 227 11)) (Tropic.Pack.spot (Nat.pow 227 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 2)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 7))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 11))))))
       (Tropic.Lin.plus _ _ _ _ _ q356 _ q379) 0 (@Tropic.checked q7 q69 _ 227 rfl rfl) q386 :) :); have q389 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q388) :); have q391 := (fun (q23 : ¬Tropic.Promo q7 true q25 q20) =>
       have q72 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q69 5 q20 227 rfl rfl) q23 :); have q73 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 5))) q72 4 :);
       (Tropic.Lin.finish q7 q69 true q25 true (Tropic.Pack.spot (Nat.pow 227 6)) (@Tropic.spot_intro q7 _ 6 q25 227 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 227 6)) 1)
       (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 227 5)) 4)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 227 5))) 4)) (Tropic.Lin.plus _ _ _ _ _ q71 _ q73) 0
       (@Tropic.checked q7 q69 _ 227 rfl rfl) q389 :) :); have q392 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q391) :); have q393 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q388) :);
       have q394 := (Tropic.Step.cmp_link _ q101 _ _ q392 (Tropic.Step.cmp_link _ q101 _ _ q393 q99) :); have q395 := (Tropic.Step.prod_nz _ q20 _ q21 (Tropic.Op.divRow q7 q20 (Scale.R.val m)) q394 q108 :);
       have q396 := (Tropic.Mag.ofUnit _ _ q8 _ (@Tropic.Mag.negUnit q7 q69 _ (@Tropic.Mag.ofMul q7 q69 q20 _ (Tropic.spot_intro q7 q69 5 q20 227 rfl rfl) q28 _ (@Tropic.spot_intro q7 q69 3 q28 227 rfl rfl) q21 _
       (@Tropic.spot_intro q7 q69 0 q21 227 rfl rfl) (Tropic.Op.divRow q7 q20 (Scale.R.val m)) q395)) :); have q397 := (Tropic.Mag.plus _ _ _ _ q396 _ (@Tropic.Mag.plus q7 q69 q8 _ (@Tropic.Mag.weak q7 q69 q8 q101 q27 _
       (Tropic.spot_intro q7 q69 2 q27 227 rfl rfl) q25 _ (Tropic.spot_intro q7 q69 6 q25 227 rfl rfl) q393 q99 (@Tropic.Mag.twoMark q7 q8)) _ (@Tropic.Mag.weak q7 q69 q8 q101 q25 _ (Tropic.spot_intro q7 q69 6 q25 227 rfl rfl) q20 _
       (Tropic.spot_intro q7 q69 5 q20 227 rfl rfl) q392 (Tropic.Step.cmp_link _ q101 _ _ q393 q99) (@Tropic.Mag.twoMark q7 q8))) :); have q398 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 227 rfl rfl) _ _
       (@Tropic.spot_intro _ _ 1 _ 227 rfl rfl) q22 q395 _ (Tropic.Mag.plus _ _ _ _ q369 _ q397) (@Tropic.checked q7 q69 _ 227 rfl rfl) :); (Tropic.Mag.finish _ _ q398 :)
     exact Classical.byContradiction q399)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
   let q4 := Scale.v (QS j)
   let q5 := Tropic.Step.one q3
   have q6 := @instAirOfSmallRoot _ (@instSmallRootOfLocTier _ qi1)
   have q7 := @instHFiniteOfTestable _ (@instTestableOfAir _ q6)
   let q8 := Scale.R.val (bill g X s v (oppSet v))
   let q9 := q8 / Scale.R.val m
   have q10 := @Iff.mp _ (¬Tropic.Cmp q3 q4 q5 q9) (@Iff.refl _) (anti v)
   let q12 := Scale.R.val (bill g X s u v)
   let q13 := Tropic.Op.inv q3 (Scale.R.val m)
   let q14 := q12 / Scale.R.val m
   have q15 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
   have q16 := @Scale.instSmallProdObj _ _ _ q15 instSmallRootSheet
   have q17 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
   have q18 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qi1) (@instAirOfSmallRoot _ q17)
   have q19 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q16 q18)
   have q20 := @tape_nonempty A Reed
   let q21 := Scale.R.val (gap (X u) (X v) (X (oppSet u)) (X (oppSet v)))
   let q22 := Scale.R.val (bill g X s u (oppSet u))
   let q23 := gap (X u) (X v) (X (oppSet u)) (X (oppSet v)) + bill g X s u (oppSet u)
   let q24 := Tropic.Step.cost q3 q4
   have q25 := @Smooth._proof_1 _ qi1
   let q26 := Scale.R.val (gap (X u) (X v) (X (oppSet u)) (X (oppSet v))) / Scale.R.val m
   let q27 := Q (j + 2)
   have q28 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q29 : (Tropic.Basis q3) := { base := 15, env := Tropic.fork q3 8 (Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q9) fun h => q5) (Tropic.fork q3 2 (fun h => q12) fun h => q13)) (Tropic.fork q3 5 (Tropic.fork q3 4
                                      (fun h => q14) fun h => q8) (Tropic.fork q3 6 (fun h => q21) (Tropic.fork q3 7 (fun h => q22) fun h => q21 + q22)))) (Tropic.fork q3 12 (Tropic.fork q3 10 (Tropic.fork q3 9 (fun h =>
     Scale.R.val q23 + q8) fun h => Tropic.Op.sub q3 q12 (Scale.R.val q23 + q8)) (Tropic.fork q3 11 (fun h => q24) fun h => q26)) (Tropic.fork q3 14 (Tropic.fork q3 13 (fun h => q4) fun h => q27) (Tropic.fork q3 15 (fun h => 2)
     (Tropic.fork q3 16 (fun h => Tropic.Op.sub q3 2 q4) fun h => q22 / Scale.R.val m)))) }
   have q30 := Tropic.spot_intro q3 q29 8 (q21 + q22) 15 rfl rfl
   have q31 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q29 6 q21 15 rfl rfl) _ _ (Tropic.spot_intro q3 q29 7 q22 15 rfl rfl) _ _ q30 (@Eq.refl (Hy ℝ) (q21 + q22))
   have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q29 _ _ q30 q8 _ (@Tropic.spot_intro q3 q29 5 q8 15 rfl rfl) _ _ (@Tropic.spot_intro q3 q29 9 _ 15 rfl rfl) rfl) _ (@Tropic.Lin.radd q3 q29 _ _
     (@Tropic.spot_intro q3 q29 10 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q3 q29 9 _ 15 rfl rfl) q12 _ (@Tropic.spot_intro q3 q29 2 q12 15 rfl rfl) (@Tropic.Op.subRow q3 q12 _))
   have q33 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q31 _ q32)
   have q35 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v T) q5 q26) (@Iff.refl _) (flat _ _ _ _ (@rect_oppSet _ q7 u v))
   let q40 := Tropic.Step.zero q3
   have q42 := fun (q39 : Tropic.Good q3 false false (Q j)) => @Iff.mp (0 < Q j) (¬Tropic.Good q3 true true (Q j)) (Tropic.Op.ltNot q3 q40 (Q j)) (And.left (Q_large j)) (Tropic.Step.of_zero q3 (Q j) true q39)
   have q43 := Tropic.Step.cmp_link q3 q4 (Q j) q5 (@And.right _ _ (@QS_cmp j)) q42
   let q47 := Tropic.Step.two q3
   have q50 := Iff.mp (@RTrop.lt G 0 m) (@Surf.pos _ _ _ _ _ qi1 _ _ _ _ h)
   have q52 := fun (q49 : Tropic.Good q3 false false q13) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val m)) (¬Tropic.Good q3 true true (Scale.R.val m)) (Tropic.Op.ltNot q3 q40 (Scale.R.val m)) q50 (@Iff.mp _ _
     (@Tropic.Step.inv_good q3 _ q13 rfl _ _) (@Tropic.Step.of_zero q3 q13 _ q49))
   have q54 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q3 q29 1 q5 15 rfl rfl)
   let q55 := Tropic.Mag.join q3 (Scale.v T) (Q j)
   have q56 := Tropic.Mag.ofUnit _ _ q55 _ (Tropic.Mag.negUnit _ _ _ q54)
   have q58 := Tropic.Mag.ofUnit _ _ (Scale.v T) _ (Tropic.Mag.negUnit _ _ _ q54)
   have q61 := fun (q59 : Tropic.Good q3 false false q24) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q59)
   have q73 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzPlus q3 q29 _ (@Tropic.Lin.rscale q3 q29 _ _ (@Tropic.spot_intro q3 q29 15 _ 15 rfl rfl) q5 _ (Tropic.spot_intro q3 q29 1 q5 15 rfl rfl) 1 2 (@Tropic.Op.castRow q3 2)) _
     (@Tropic.Lin.radd q3 q29 _ _ (@Tropic.spot_intro q3 q29 16 _ 15 rfl rfl) q4 _ (Tropic.spot_intro q3 q29 13 q4 15 rfl rfl) _ _ (@Tropic.spot_intro q3 q29 15 _ 15 rfl rfl) (@Tropic.Op.subRow q3 _ q4)))
   have q75 := Tropic.spot_intro q3 q29 16 (Tropic.Op.sub q3 2 q4) 15 rfl rfl
   have q76 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 2 q4)) (Tropic.Op.leSub q3 2 q4) (Scale.two_le (QS j))
   have q79 := fun (q72 : ¬Tropic.Promo q3 true q5 q4) => have q74 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q29 13 q4 15 rfl rfl) q72 :); have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 13))) q74 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q75 q76) :);
     (Tropic.Lin.finish q3 q29 true q5 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q3 q29 1 q5 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 15)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 16)) (Tropic.Pack.spot (Nat.pow 15 13))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16))))) (Tropic.Lin.plus _ _ _ _ _ q73 _ q77) 1 (@Tropic.checked q3 q29 _ 15 rfl rfl)
        (Tropic.Step.pos_one q3) :)
   have q80 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q79)
   have q81 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q3 q55)
   have q82 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q29 13 q4 15 rfl rfl) _ _ (Tropic.spot_intro q3 q29 1 q5 15 rfl rfl) (@And.left _ _ (@QS_cmp j)) (Tropic.Step.cmp_link _ q47 _ _ q80 q43) q81
   have q93 := fun (q91 : Tropic.Good q3 false false q27) => @Iff.mp (0 < q27) (¬Tropic.Good q3 true true q27) (Tropic.Op.ltNot q3 q40 q27) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q3 q27 true q91)
   have q94 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q3 q55)
   have q95 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q29 14 q27 15 rfl rfl) _ _ (Tropic.spot_intro q3 q29 1 q5 15 rfl rfl) (Ridge.room r) q93 q94
   have q96 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q29 1 q5 15 rfl rfl) _ _ (Tropic.spot_intro q3 q29 14 q27 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) gapj) q43 _ q95 (@Tropic.checked q3 q29 _ 15 rfl rfl)
   have q102 := @Iff.mp _ (¬Tropic.Cmp q3 q4 q5 (q22 / Scale.R.val m)) (@Iff.refl _) (anti u)
   have q114 := @bill_edge _ _ _ _ _ qi1 _ g s u v (fun (q113 : Probe) => lx q113)
   have q115 := @Iff.mp (q12 ≤ Scale.R.val (q23 + bill g X s v (oppSet v))) (Tropic.Good q3 true true (Tropic.Op.sub q3 q12 (Scale.R.val q23 + q8))) (@Tropic.Op.leSub q3 q12 _) (Iff.mp (@RTrop.le G _ _) q114)
   have q116 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q3 q29 10 _ 15 rfl rfl) q115
   have q120 := @bill_nn _ _ _ _ _ qi1 _ g s u v (fun (q113 : Probe) => lx q113)
   have q121 := @Iff.mp _ (Tropic.Good q3 true false q12) (@RTrop.le G 0 (bill g X s u v)) q120
   have q133 := fun (q1 : ¬Small (QS j) m (bill g X s u v)) => have q38 := (fun (q37 : ¬Tropic.Cmp q3 q4 q5 q14) => q1 (@Iff.mpr _ _ (@Iff.refl _) q37) :); have q46 := (fun (q36 : Tropic.Good q3 false false q12) =>
     have q44 := (Tropic.Step.prod_left q3 q12 q13 q14 (Tropic.Op.divRow q3 q12 (Scale.R.val m)) q36 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q43 q44 :) :); have q98 := (fun (q34 : Tropic.Promo q3 true q12 q21) =>
     have q48 := (Tropic.Step.cmp_link _ q47 _ _ (Tropic.Step.promo_cmp _ _ _ _ q34) q46 :); have q53 := (Tropic.Step.prod_nz _ q21 _ q26 (Tropic.Op.divRow q3 q21 (Scale.R.val m)) q48 q52 :); have q66 := (Tropic.Mag.ofUnit _ _ (Scale.v T) _
     (@Tropic.Mag.negUnit q3 q29 _ (@Tropic.Mag.ofMul q3 q29 q21 _ (Tropic.spot_intro q3 q29 6 q21 15 rfl rfl) q13 _ (@Tropic.spot_intro q3 q29 3 q13 15 rfl rfl) q26 _ (Tropic.spot_intro q3 q29 12 q26 15 rfl rfl) (Tropic.Op.divRow q3 q21
     (Scale.R.val m)) q53)) :); have q67 := (Tropic.Mag.weak _ _ _ q47 _ _ (Tropic.spot_intro q3 q29 2 q12 15 rfl rfl) _ _ (Tropic.spot_intro q3 q29 6 q21 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q34) q46 (Tropic.Mag.twoMark q3
     (Scale.v T)) :); have q70 := (fun (q57 : Tropic.Cmp q3 q47 q24 q5) => have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q29 11 q24 15 rfl rfl) _ _ (Tropic.spot_intro q3 q29 1 q5 15 rfl rfl) q57 q61 (Tropic.Mag.twoMark q3
     (Scale.v T)) :); have q63 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q3 q29 11 q24 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q58 _ q62) (@Tropic.checked q3 q29 _ 15 rfl rfl) :); have q64 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q3 q29 1 q5 15 rfl rfl) _ _ (Tropic.spot_intro q3 q29 4 q14 15 rfl rfl) (Classical.byContradiction q38) q43 q63 :); have q65 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 q29 _ _ (@Tropic.Mag.ofMul q3 q29 q12 _
     (@Tropic.spot_intro q3 q29 2 q12 15 rfl rfl) q13 _ (@Tropic.spot_intro q3 q29 3 q13 15 rfl rfl) q14 _ (Tropic.spot_intro q3 q29 4 q14 15 rfl rfl) (Tropic.Op.divRow q3 q12 (Scale.R.val m)) (@Tropic.Step.cmp_link q3 q4 q5 q14
     (Classical.byContradiction q38) q43))) _ q64 :); have q68 := (Tropic.Mag.plus _ _ _ _ q65 _ (Tropic.Mag.plus _ _ _ _ q66 _ q67) :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q29 12 q26 15 rfl rfl) _ _
     (Tropic.spot_intro q3 q29 1 q5 15 rfl rfl) q35 q53 _ q68 (@Tropic.checked q3 q29 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q69 :) :); have q71 := (Tropic.Mag.weak _ _ _ q47 _ _ (Tropic.spot_intro q3 q29 11 q24 15 rfl rfl) _ _
     (Tropic.spot_intro q3 q29 13 q4 15 rfl rfl) (Tropic.Step.cost_ub _ _ q70) q61 (Tropic.Mag.twoMark q3 q55) :); have q83 := (Tropic.Mag.plus _ _ _ _ q56 _ (Tropic.Mag.plus _ _ _ _ q71 _ q82) :);
     have q84 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q3 q29 11 q24 15 rfl rfl) _ q83 (@Tropic.checked q3 q29 _ 15 rfl rfl) :); have q85 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q29 1 q5 15 rfl rfl) _ _
     (Tropic.spot_intro q3 q29 4 q14 15 rfl rfl) (Classical.byContradiction q38) q43 q84 :); have q86 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 q29 _ _ (@Tropic.Mag.ofMul q3 q29 q12 _
     (@Tropic.spot_intro q3 q29 2 q12 15 rfl rfl) q13 _ (@Tropic.spot_intro q3 q29 3 q13 15 rfl rfl) q14 _ (@Tropic.spot_intro q3 q29 4 q14 15 rfl rfl) (Tropic.Op.divRow q3 q12 (Scale.R.val m)) (@Tropic.Step.cmp_link q3 q4 q5 q14
     (Classical.byContradiction q38) q43))) _ q85 :); have q87 := (Tropic.Mag.ofUnit _ _ q55 _ (@Tropic.Mag.negUnit q3 q29 _ (@Tropic.Mag.ofMul q3 q29 q21 _ (Tropic.spot_intro q3 q29 6 q21 15 rfl rfl) q13 _
     (@Tropic.spot_intro q3 q29 3 q13 15 rfl rfl) q26 _ (Tropic.spot_intro q3 q29 12 q26 15 rfl rfl) (Tropic.Op.divRow q3 q21 (Scale.R.val m)) q53)) :); have q88 := (Tropic.Mag.weak _ _ _ q47 _ _
     (Tropic.spot_intro q3 q29 2 q12 15 rfl rfl) _ _ (Tropic.spot_intro q3 q29 6 q21 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q34) q46 (Tropic.Mag.twoMark q3 q55) :); have q89 := (Tropic.Mag.plus _ _ _ _ q86 _
     (Tropic.Mag.plus _ _ _ _ q87 _ q88) :); have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q29 12 q26 15 rfl rfl) _ _ (Tropic.spot_intro q3 q29 1 q5 15 rfl rfl) q35 q53 _ q89 (@Tropic.checked q3 q29 _ 15 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q90 q96) :) :); have q99 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q29 6 q21 15 rfl rfl) q98 :); have q100 := (Tropic.Lin.plus _ _ _ _ _ q33 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 6))) q99 :); have q103 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q29 1 q5 15 rfl rfl) _ _ (Tropic.spot_intro q3 q29 4 q14 15 rfl rfl) (Classical.byContradiction q38) q43
     (Tropic.Mag.rootMark q3 q4) :); have q104 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 q29 q4 _ (@Tropic.Mag.ofMul q3 q29 q12 _ (Tropic.spot_intro q3 q29 2 q12 15 rfl rfl) q13 _ (@Tropic.spot_intro q3 q29 3 q13 15 rfl rfl) q14 _
     (Tropic.spot_intro q3 q29 4 q14 15 rfl rfl) (Tropic.Op.divRow q3 q12 (Scale.R.val m)) (@Tropic.Step.cmp_link q3 q4 q5 q14 (Classical.byContradiction q38) q43))) _ q103 :); have q110 := (fun (q101 : Tropic.Promo q3 true q12 q22) =>
     have q105 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q3 q29 7 q22 15 rfl rfl) _ _ (Tropic.spot_intro q3 q29 3 q13 15 rfl rfl) _ _ (@Tropic.spot_intro q3 q29 17 _ 15 rfl rfl) (Tropic.Op.divRow q3 q22 (Scale.R.val m))
     (@Tropic.Step.prod_nz q3 q22 q13 _ (Tropic.Op.divRow q3 q22 (Scale.R.val m)) (@Tropic.Step.cmp_link q3 q47 q12 q22 (@Tropic.Step.promo_cmp q3 q12 q22 _ q101) q46) q52) :); have q106 := (Tropic.Mag.ofUnit _ _ q4 _
     (Tropic.Mag.negUnit _ _ _ q105) :); have q107 := (Tropic.Mag.weak _ _ _ q47 _ _ (Tropic.spot_intro q3 q29 2 q12 15 rfl rfl) _ _ (Tropic.spot_intro q3 q29 7 q22 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q101) q46
     (Tropic.Mag.twoMark q3 q4) :); have q108 := (Tropic.Mag.plus _ _ _ _ q104 _ (Tropic.Mag.plus _ _ _ _ q106 _ q107) :); have q109 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q3 q29 17 _ 15 rfl rfl) _ _
     (Tropic.spot_intro q3 q29 1 q5 15 rfl rfl) q102 (@Tropic.Step.prod_nz q3 q22 q13 _ (@Tropic.Op.divRow q3 q22 _) (@Tropic.Step.cmp_link q3 q47 q12 q22 (@Tropic.Step.promo_cmp q3 q12 q22 _ q101) q46) q52) _ q108
     (@Tropic.checked q3 q29 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q109 :) :); have q111 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q29 7 q22 15 rfl rfl) q110 :); have q124 := (fun
     (q119 : Tropic.Good q3 true true q12) => have q122 := (Tropic.Step.prod_left q3 q12 q13 q14 (Tropic.Op.divRow q3 q12 (Scale.R.val m)) (Tropic.Step.sign_zero _ _ q121 q119) :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q38) q43 q122 :) :); have q126 := (fun (q11 : ¬Tropic.Promo q3 true q12 q8) => have q112 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q29 5 q8 15 rfl rfl) q11 :);
     have q117 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q112 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))) q116 :); have q118 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 7))) q111 _ q117 :); (Tropic.Lin.finish q3 q29 true q12 true (Tropic.Pack.spot (Nat.pow 15 2)) (@Tropic.spot_intro q3 _ 2 q12 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8))
     (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 2)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 10)))))) (Tropic.Lin.plus _ _ _ _ _ q100 _ q118) 0 (@Tropic.checked q3 q29 _ 15 rfl rfl) q124 :) :); have q127 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q126) :);
     have q128 := (Tropic.Step.prod_nz q3 q8 q13 q9 (Tropic.Op.divRow q3 q8 (Scale.R.val m)) (Tropic.Step.cmp_link _ q47 _ _ q127 q46) q52 :); have q129 := (Tropic.Mag.ofUnit _ _ q4 _ (@Tropic.Mag.negUnit q3 q29 _
     (@Tropic.Mag.ofMul q3 q29 q8 _ (Tropic.spot_intro q3 q29 5 q8 15 rfl rfl) q13 _ (Tropic.spot_intro q3 q29 3 q13 15 rfl rfl) q9 _ (@Tropic.spot_intro q3 q29 0 q9 15 rfl rfl) (Tropic.Op.divRow q3 q8 (Scale.R.val m)) q128)) :);
     have q130 := (Tropic.Mag.weak _ _ _ q47 _ _ (Tropic.spot_intro q3 q29 2 q12 15 rfl rfl) _ _ (Tropic.spot_intro q3 q29 5 q8 15 rfl rfl) q127 q46 (Tropic.Mag.twoMark q3 q4) :); have q131 := (Tropic.Mag.plus _ _ _ _ q104 _
     (Tropic.Mag.plus _ _ _ _ q129 _ q130) :); have q132 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) q10 q128 _ q131 (@Tropic.checked q3 q29 _ 15 rfl rfl) :);
     (Tropic.Mag.finish _ _ q132 :)
   exact Classical.byContradiction q133)

/-- Binning within budgets. Grading costs little on average at any Near vertex. -/
structure Weir (L : Scale) (X : Board A V) (m : G.R) : Prop where
  count : ledgerD.Mod g.n
  shifts : ledgerD.Mod g.k
  start : ledgerD.Mod g.a
  mesh : ledgerD.Mod g.h
  loss : ∀ s, Near g X s → ∀ u v, Small L m (bill g X s u v)

set_option maxHeartbeats 4000000 in
theorem arch (h : Surf T f X m) (flat : Smooth T X m)
    {j} (r : Ridge T j)
    (n : ℕˢ) (a b : ℝˢ) (mn : ledgerD.Mod n) (ma : ledgerD.Mod a) (mb : T.Mod b)
    (pos : 0 < b) (big : ¬ T.Tiny b) :
    ∃ k : Bins G, k.n = n ∧ k.a = a ∧ k.h = b ∧ Weir k (QS j) X m := by
  obtain ⟨c,cn,mc,z⟩ := drag_bound h
  let price := ledgerD.v*(1+c.val)*(1+m.val⁻¹)
  have pn : 1 ≤ price := by unfold price; (set_option backward.isDefEq.respectTransparency false in
                                           rename_i qi1
                                           let q2 := Scale.v ledgerD
                                           let q3 := 1 + Scale.R.val c
                                           let q4 := q2 * q3
                                           let q5 := 1 + (Scale.R.val m)⁻¹
                                           let q6 := q4 * q5
                                           have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                           let q9 := Tropic.Step.zero q8
                                           let q10 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val c)
                                           let q11 := Tropic.Step.one q8
                                           have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                           let q13 := Tropic.Op.sub q8 2 q2
                                           let q14 := Tropic.Step.cost q8 q2
                                           let q15 := Q 510000000
                                           let q16 : (Tropic.Basis q8) := { base := 17, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q10) (Tropic.fork q8 1 (fun h => Scale.R.val c) fun h => q9)) (Tropic.fork q8 4
                                                                              (Tropic.fork q8 3 (fun h => q11) fun h => q3) (Tropic.fork q8 5 (fun h => 2) fun h => q13))) (Tropic.fork q8 10 (Tropic.fork q8 8 (Tropic.fork q8 7 (fun h => q2)
                                             fun h => (Scale.R.val m)⁻¹) (Tropic.fork q8 9 (fun h => q5) fun h => Tropic.Op.sub q8 q11 q6)) (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => q6) fun h => q14) (Tropic.fork q8 13 (fun h => q4)
                                             fun h => q15))) }
                                           have q17 := Tropic.spot_intro q8 q16 1 (Scale.R.val c) 17 rfl rfl
                                           have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q16 0 q10 17 rfl rfl) _ _ q17 _ _ (Tropic.spot_intro q8 q16 2 q9 17 rfl rfl) (Tropic.Op.subRow q8 q9 (Scale.R.val c))
                                           have q19 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzNeg _ _ _ q18)
                                           have q20 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q9)
                                           have q21 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q8 q16 2 q9 17 rfl rfl) q20
                                           have q22 := @Iff.mp _ (Tropic.Good q8 true false (Scale.R.val c)) (@RTrop.le G 0 c) cn
                                           have q23 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) q21 (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q17 q22)
                                           have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q16 _ (@Tropic.Lin.radd q8 q16 q11 _ (Tropic.spot_intro q8 q16 3 q11 17 rfl rfl) _ _ q17 q3 _
                                             (@Tropic.spot_intro q8 q16 4 q3 17 rfl rfl) rfl)) _ q18
                                           have q26 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q9)
                                           have q27 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q8 q16 2 q9 17 rfl rfl) q26
                                           have q28 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q25) (Tropic.Pack.spot (Nat.pow 17 2)) q27
                                           let q31 := Tropic.Step.two q8
                                           have q34 := fun (q32 : Tropic.Good q8 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q8 true true q15) (Tropic.Op.ltNot q8 q9 q15) (@And.left _ _ (@Q_large _))
                                             (Tropic.Step.of_zero q8 q15 true q32)
                                           have q35 := Tropic.Step.cmp_link q8 q2 q15 q11 (@And.right _ _ (@QS_cmp _)) q34
                                           have q36 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q16 3 q11 17 rfl rfl)
                                           have q37 := Tropic.Mag.ofUnit _ _ q31 _ (Tropic.Mag.negUnit _ _ _ q36)
                                           have q40 := fun (q38 : Tropic.Good q8 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q38)
                                           have q44 := @Iff.mp _ (¬Tropic.Cmp q8 q31 q15 q11) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                           have q45 := Tropic.checked q8 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 17 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 14))))) 17 rfl rfl
                                           have q47 := fun (q30 : Tropic.Cmp q8 q31 q14 q11) => have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q16 12 q14 17 rfl rfl) _ _ (Tropic.spot_intro q8 q16 3 q11 17 rfl rfl) q30 q40
                                             (Tropic.Mag.rootMark q8 q31) :); have q42 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q16 12 q14 17 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q37 _ q41)
                                             (@Tropic.checked q8 q16 _ 17 rfl rfl) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q16 14 q15 17 rfl rfl) _ _ (Tropic.spot_intro q8 q16 3 q11 17 rfl rfl) (@And.right _ _
                                             (@QS_cmp _)) q34 q42 :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q16 3 q11 17 rfl rfl) _ _ (Tropic.spot_intro q8 q16 14 q15 17 rfl rfl) q44 q35 _ q43 q45 :);
                                             (Tropic.Mag.finish _ _ q46 :)
                                           have q49 := Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.rzPlus q8 q16 _ (@Tropic.Lin.rscale q8 q16 _ _ (@Tropic.spot_intro q8 q16 5 _ 17 rfl rfl) q11 _
                                             (Tropic.spot_intro q8 q16 3 q11 17 rfl rfl) 1 2 (@Tropic.Op.castRow q8 2)) _ (@Tropic.Lin.radd q8 q16 q13 _ (@Tropic.spot_intro q8 q16 6 q13 17 rfl rfl) q2 _
                                             (Tropic.spot_intro q8 q16 7 q2 17 rfl rfl) _ _ (@Tropic.spot_intro q8 q16 5 _ 17 rfl rfl) (@Tropic.Op.subRow q8 _ q2)))
                                           have q51 := @Iff.mp _ (Tropic.Good q8 true true q13) (Tropic.Op.leSub q8 2 q2) (Scale.two_le (QS 510000000))
                                           have q52 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q8 q16 6 q13 17 rfl rfl) q51
                                           have q55 := fun (q48 : ¬Tropic.Promo q8 true q11 q2) => have q50 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q16 7 q2 17 rfl rfl) q48 :); have q53 := (Tropic.Lin.plus _ _ _ _
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) q50 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) q52 :);
                                             (Tropic.Lin.finish q8 q16 true q11 true (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.spot_intro q8 q16 3 q11 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                (Tropic.Pack.spot (Nat.pow 17 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 3)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6))
                                                (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 17 6))))) (Tropic.Lin.plus _ _ _ _ _ q49 _ q53) 1 (@Tropic.checked q8 q16 _ 17 rfl rfl) (Tropic.Step.pos_one q8) :)
                                           have q56 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q55)
                                           have q62 := Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.rzNeg q8 q16 _ (@Tropic.Lin.radd q8 q16 q11 _ (Tropic.spot_intro q8 q16 3 q11 17 rfl rfl) _ _
                                             (@Tropic.spot_intro q8 q16 8 _ 17 rfl rfl) q5 _ (Tropic.spot_intro q8 q16 9 q5 17 rfl rfl) rfl))
                                           have q63 := Tropic.spot_intro q8 q16 8 ((Scale.R.val m)⁻¹) 17 rfl rfl
                                           have q65 := Iff.mp (@RTrop.lt G 0 m) (@Surf.pos _ _ _ _ _ qi1 _ _ _ _ h)
                                           have q67 := fun (q64 : ¬Tropic.Good q8 true false (Scale.R.val m)⁻¹) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val m)) (¬Tropic.Good q8 true true (Scale.R.val m))
                                             (Tropic.Op.ltNot q8 q9 (Scale.R.val m)) q65 (@Iff.mp _ _ (@Tropic.Step.inv_good q8 _ _ rfl _ _) (@Tropic.Step.sign_cover q8 _ q64))
                                           have q68 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ q63 (Classical.byContradiction q67)
                                           have q72 := fun (q61 : ¬Tropic.Promo q8 true q11 q5) => have q69 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q16 9 q5 17 rfl rfl) q61 :); have q70 := (Tropic.Lin.plus _ _ _ _
                                             (Tropic.Pack.spot (Nat.pow 17 8)) q68 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9))) q69 :);
                                             (Tropic.Lin.finish q8 q16 true q11 true (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.spot_intro q8 q16 3 q11 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9))))) (Tropic.Lin.plus _ _ _ _ _ q62 _ q70) 0 (@Tropic.checked q8 q16 _ 17 rfl rfl) (Tropic.Step.pos_one q8) :)
                                           have q73 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q72)
                                           have q78 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q8 q16 3 q11 17 rfl rfl) _ _ (Tropic.spot_intro q8 q16 9 q5 17 rfl rfl) q73 q35 (Tropic.Mag.rootMark q8 q31)
                                           have q80 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzNeg q8 q16 _ (@Tropic.Lin.radd q8 q16 _ _ (@Tropic.spot_intro q8 q16 10 _ 17 rfl rfl) q6 _
                                             (Tropic.spot_intro q8 q16 11 q6 17 rfl rfl) q11 _ (Tropic.spot_intro q8 q16 3 q11 17 rfl rfl) (@Tropic.Op.subRow q8 q11 q6)))
                                           have q90 := fun (q88 : ¬Tropic.Good q8 true false q2) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q55) (Tropic.Step.sign_cover _ _ q88)
                                           have q97 := fun (q95 : ¬Tropic.Good q8 true false q5) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q72) (Tropic.Step.sign_cover _ _ q95)
                                           have q117 := fun (q1 : ¬1 ≤ q6) => have q84 := (fun (q82 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q11 q6)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q11 q6)
                                             (@Tropic.Step.sign_cover q8 _ q82)) :); have q85 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro q8 q16 10 _ 17 rfl rfl) (Classical.byContradiction q84) :); have q109 := (fun
                                             (q29 : Tropic.Promo q8 true q11 q3) => have q57 := (Tropic.Step.cmp_link _ q31 _ _ (Tropic.Step.promo_cmp _ _ _ _ q29) q35 :); have q58 := (Tropic.Step.prod_nz q8 q2 q3 q4 rfl
                                             (Tropic.Step.cmp_link _ q31 _ _ q56 q35) q57 :); have q59 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q16 7 q2 17 rfl rfl) _ _ (Tropic.spot_intro q8 q16 4 q3 17 rfl rfl) _ _
                                             (Tropic.spot_intro q8 q16 13 q4 17 rfl rfl) rfl q58 :); have q60 := (Tropic.Mag.ofUnit _ _ q31 _ (Tropic.Mag.negUnit _ _ _ q59) :); have q74 := (Tropic.Step.prod_nz q8 q4 q5 q6 rfl q58
                                             (Tropic.Step.cmp_link _ q31 _ _ q73 q35) :); have q75 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q16 13 q4 17 rfl rfl) _ _ (Tropic.spot_intro q8 q16 9 q5 17 rfl rfl) _ _
                                             (Tropic.spot_intro q8 q16 11 q6 17 rfl rfl) rfl q74 :); have q76 := (Tropic.Mag.ofUnit _ _ q31 _ (Tropic.Mag.negUnit _ _ _ q75) :); have q77 := (Tropic.Mag.plus _ _ _ _
                                             (Tropic.Mag.ofUnit _ _ q31 _ q36) _ (Tropic.Mag.plus _ _ _ _ q60 _ q76) :); have q93 := (fun (q91 : ¬Tropic.Good q8 true false q3) => Tropic.Step.promo_sign _ _ _ _ q29
                                             (Tropic.Step.sign_cover _ _ q91) :); have q94 := (Tropic.Step.prod_sign q8 q2 q3 q4 rfl false false (Classical.byContradiction q90) (Classical.byContradiction q93) :);
                                             have q98 := (Tropic.Step.prod_sign q8 q4 q5 q6 rfl false false q94 (Classical.byContradiction q97) :); have q100 := (fun (q87 : Tropic.Good q8 true true q6) =>
                                             Tropic.Step.prod_nz q8 q4 q5 q6 rfl q58 (Tropic.Step.cmp_link _ q31 _ _ q73 q35) (Tropic.Step.sign_zero _ _ q98 q87) :); have q102 := (fun (q79 : ¬Tropic.Cmp q8 q31 q6 q11) =>
                                             have q81 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q16 3 q11 17 rfl rfl) q79 :); have q86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 17 3))) q81 (Tropic.Pack.spot (Nat.pow 17 10)) q85 :); (Tropic.Lin.finish q8 q16 true q6 true (Tropic.Pack.spot (Nat.pow 17 11)) (Tropic.spot_intro q8 q16 11 q6 17 rfl rfl)
                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.Pack.spot (Nat.pow 17 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 17 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.spot (Nat.pow 17 10)))) (Tropic.Lin.plus _ _ _ _ _ q80 _ q86) 0
                                             (@Tropic.checked q8 q16 _ 17 rfl rfl) q100 :) :); have q103 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q16 11 q6 17 rfl rfl) _ _ (Tropic.spot_intro q8 q16 3 q11 17 rfl rfl)
                                             (Classical.byContradiction q102) q74 (Tropic.Mag.rootMark q8 q31) :); have q104 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q16 q31 _ (@Tropic.Mag.weak q8 q16 q31 q31 q14 _
                                             (Tropic.spot_intro q8 q16 12 q14 17 rfl rfl) q2 _ (Tropic.spot_intro q8 q16 7 q2 17 rfl rfl) (@Tropic.Step.cost_ub q8 q2 q47) q40 (Tropic.Mag.rootMark q8 q31)) _
                                             (@Tropic.Mag.weak q8 q16 q31 q31 q11 _ (Tropic.spot_intro q8 q16 3 q11 17 rfl rfl) q3 _ (Tropic.spot_intro q8 q16 4 q3 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q29) q35
                                             (Tropic.Mag.rootMark q8 q31))) _ (Tropic.Mag.plus _ _ _ _ q78 _ q103) :); have q105 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q16 12 q14 17 rfl rfl) _
                                             (Tropic.Mag.plus _ _ _ _ q77 _ q104) (@Tropic.checked q8 q16 _ 17 rfl rfl) :); have q106 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q8 q16 12 q14 17 rfl rfl) q105 :);
                                             have q107 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q31 _ q36) _ q106 :); have q108 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q16 3 q11 17 rfl rfl) _ _
                                             (Tropic.spot_intro q8 q16 12 q14 17 rfl rfl) q47 q35 _ q107 (@Tropic.checked q8 q16 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q108 :) :); have q110 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                             (Tropic.spot_intro q8 q16 4 q3 17 rfl rfl) q109 :); have q114 := (fun (q24 : ¬Tropic.Promo q8 true q11 q10) => have q111 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                             (Tropic.spot_intro q8 q16 0 q10 17 rfl rfl) q24 :); have q112 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))) q110 (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 17 0))) q111 :); (Tropic.Lin.finish q8 q16 true q11 true (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.spot_intro q8 q16 3 q11 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.spot (Nat.pow 17 2)))
                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q112) 0
                                             (@Tropic.checked q8 q16 _ 17 rfl rfl) (Tropic.Step.pos_one q8) :) :); have q115 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q114) :);
                                             (Tropic.Lin.finish q8 q16 true q10 true (Tropic.Pack.spot (Nat.pow 17 0)) (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 17 2))) (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q23) 0 (@Tropic.checked q8 q16 _ 17 rfl rfl) q115 :)
                                           exact Classical.byContradiction q117)
  obtain ⟨v,vl,vr⟩ : ∃ v : ℕˢ, price ≤ v ∧ (v:ℝˢ) ≤ price + 1 := by
    generalize price = y at pn ⊢
    (suffices q0 : ∀ (y : ℝ), 1 ≤ y → ∃ v, y ≤ Nat.cast v ∧ Nat.cast v ≤ y + 1 from (by
        set_option backward.isDefEq.respectTransparency false in
        have q29 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 1) :); have q27 := (fun
          (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 y q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q5 :); have q26 := (fun
          (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 1 ≤ q2 (q7.run i)) => have q22 := (fun (q9 : NSA.Obj.El (fixed ℕ)) (q10 : Reidx q7.stage) (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q10.stage q9 q11) =>
          have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ (fun i => q2 (q7.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q7) q10) :); have q14 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ q9 _ q11 (@Transfer.Prog.models_empty q10.stage) q12 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q9) _ q14 :); have q16 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q9) _ (fun i => Nat.cast (q11 i)) q13 q15 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
          (hnatCast q9) _ (fun i => Nat.cast (q11 i)) (@Transfer.Prog.models_empty q10.stage) q15 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd y 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q13
          (@Transfer.tr_std _ ℝ _)) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (y + 1) _ (fun i => q2 (q7.run (q10.run i)) + 1) q18 q19 :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q20 :); (Transfer.tr_and _ _ _ _ q17 q21 :) :); have q23 := (@Transfer.tr_ex q7.stage (fixed ℕ) (fun i => ℕ) (fun v => y ≤ hnatCast v ∧ hnatCast v ≤ y + 1) (fun i v => q2 (q7.run i) ≤ Nat.cast v ∧ Nat.cast v ≤ q2
          (q7.run i) + 1) (@Transfer.tr_std q7.stage Type ℕ) q22 :); have q25 := (Transfer.finish _ _ q23 (fun (q24 : ShelfModel.Sample) => q0 _ (q8 q24)) :); (Transfer.doneBase q7.stage _ q25 :) :);
          (Transfer.dischargeProof _ _ _ pn _ q6 q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q27 :)
        exact Transfer.doneClose _ _ q29); clear y pn; intro y pn); exact ⟨_,Nat.le_ceil y,(Nat.ceil_lt_add_one (by positivity)).le⟩
  have mv : ledgerD.Mod v := by
    unfold price at *
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 : (Hy ℝ) := hnatCast v
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Q 510000000
     let q7 := Tropic.Step.zero q5
     have q9 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q7 q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q3)
     let q10 := Scale.v ledgerD
     let q11 := Tropic.Step.one q5
     have q12 := Tropic.Step.cmp_link q5 q10 q6 q11 (@And.right _ _ (@QS_cmp _)) q9
     let q14 := 1 + Scale.R.val c
     let q15 := 1 + (Scale.R.val m)⁻¹
     let q16 := q10 * q14 * q15
     let q17 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val c)
     have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q19 := Tropic.Op.sub q5 2 q10
     let q20 := Tropic.Op.sub q5 q2 (q16 + 1)
     let q21 : (Tropic.Basis q5) := { base := 27, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q11) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q10) fun h => q10))
                                        (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Scale.R.val c) fun h => Scale.R.val m) (Tropic.fork q5 6 (fun h => q14) fun h => q10 * q14))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8
       (fun h => (Scale.R.val m)⁻¹) fun h => q15) (Tropic.fork q5 10 (fun h => q16) fun h => q17)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => 2) fun h => q19) (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => q16 + 1)
       fun h => q20)))) }
     have q22 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q21 12 2 27 rfl rfl) _ _ (Tropic.spot_intro q5 q21 0 q11 27 rfl rfl) _ _ (Tropic.Op.castRow q5 2)
     have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q21 13 q19 27 rfl rfl) _ _ (Tropic.spot_intro q5 q21 3 q10 27 rfl rfl) _ _ (Tropic.spot_intro q5 q21 12 2 27 rfl rfl) (Tropic.Op.subRow q5 2 q10)
     have q24 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q23)
     have q26 := @Iff.mp _ (Tropic.Good q5 true true q19) (Tropic.Op.leSub q5 2 q10) (Scale.two_le (QS 510000000))
     have q27 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q5 q21 13 q19 27 rfl rfl) q26
     have q30 := fun (q13 : ¬Tropic.Promo q5 true q11 q10) => have q25 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q21 3 q10 27 rfl rfl) q13 :); have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 27 3))) q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))) q27 :); (Tropic.Lin.finish q5 q21 true q11 true (Tropic.Pack.spot (Nat.pow 27 0)) (@Tropic.spot_intro q5 _ 0 q11 27 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                             (Nat.pow 27 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap
                                                                                             (Tropic.Pack.spot (Nat.pow 27 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 27 13))))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q28) 1 (@Tropic.checked q5 q21 _ 27 rfl rfl) (Tropic.Step.pos_one q5) :)
     have q31 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q30)
     let q32 := Tropic.Step.two q5
     have q33 := Tropic.spot_intro q5 q21 2 (Tropic.Step.cost q5 q10) 27 rfl rfl
     have q34 := Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q5 q21 3 q10 27 rfl rfl) _ _ q33 (Tropic.Step.cost_lb q5 q10) (Tropic.Step.cmp_link _ q32 _ _ q31 q12) (Tropic.Mag.twoMark q5 q10)
     have q35 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ q10 q10 _ (@Tropic.spot_intro q5 _ 2 _ 27 rfl rfl) (@Tropic.Mag.rootMark q5 q10)) _ q34
     have q36 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q10 _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q11 27 rfl rfl))) _ q35
     have q37 := Tropic.spot_intro q5 q21 4 (Scale.R.val c) 27 rfl rfl
     have q39 := Tropic.Lin.ofZero _ _ false q17 _ (@Tropic.Lin.rzNeg q5 q21 _ (@Tropic.Lin.radd q5 q21 q17 _ (Tropic.spot_intro q5 q21 11 q17 27 rfl rfl) _ _ q37 q7 _ (@Tropic.spot_intro q5 q21 14 q7 27 rfl rfl)
       (@Tropic.Op.subRow q5 q7 _)))
     have q40 := Tropic.Lin.ofGood _ _ false q17 true _ _ (Tropic.spot_intro q5 q21 14 q7 27 rfl rfl) rfl
     have q43 := Tropic.Lin.ofZero _ _ false q14 _ (@Tropic.Lin.rzPlus q5 q21 _ (@Tropic.Lin.radd q5 q21 q17 _ (Tropic.spot_intro q5 q21 11 q17 27 rfl rfl) _ _ q37 q7 _ (Tropic.spot_intro q5 q21 14 q7 27 rfl rfl)
       (@Tropic.Op.subRow q5 q7 _)) _ (@Tropic.Lin.rzNeg q5 q21 _ (@Tropic.Lin.radd q5 q21 q11 _ (Tropic.spot_intro q5 q21 0 q11 27 rfl rfl) _ _ q37 q14 _ (Tropic.spot_intro q5 q21 6 q14 27 rfl rfl) rfl)))
     have q44 := Tropic.Lin.ofGood _ _ false q14 false _ _ (Tropic.spot_intro q5 q21 14 q7 27 rfl rfl) rfl
     have q45 := Tropic.Lin.plus _ _ _ _ _ q43 (Tropic.Pack.spot (Nat.pow 27 14)) q44
     have q47 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q21 0 q11 27 rfl rfl)
     have q48 := Tropic.Mag.marked _ _ _ _ _ q33 (Tropic.Mag.rootMark q5 q10)
     have q49 := Tropic.Mag.ofUnit _ _ q10 _ q47
     have q50 := Tropic.spot_intro q5 q21 5 (Scale.R.val m) 27 rfl rfl
     have q53 := fun (q51 : ¬Tropic.Cmp q5 q10 q11 (Scale.R.val m)) => @Iff.mp _ (¬¬Grow q10 1 (Scale.R.val m)) (Iff.refl (¬Scale.Tiny ledgerD (Scale.R.val m))) (@Surf.big _ _ _ _ _ qi1 _ _ _ _ h) (@Iff.mpr _ _ (@Iff.refl _) q51)
     have q54 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 0 q11 27 rfl rfl) _ _ q50 (Classical.byContradiction q53) q12 (Tropic.Mag.rootMark q5 q10)
     have q57 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzPlus q5 q21 _ (@Tropic.Lin.radd q5 q21 q16 _ (@Tropic.spot_intro q5 q21 10 q16 27 rfl rfl) q11 _ (Tropic.spot_intro q5 q21 0 q11 27 rfl rfl) _ _
       (@Tropic.spot_intro q5 q21 15 _ 27 rfl rfl) rfl) _ (@Tropic.Lin.radd q5 q21 q20 _ (@Tropic.spot_intro q5 q21 16 q20 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q21 15 _ 27 rfl rfl) q2 _ (Tropic.spot_intro q5 q21 1 q2 27 rfl rfl)
       (@Tropic.Op.subRow q5 q2 _)))
     have q64 := @Iff.mp _ (Tropic.Good q5 true true q20) (@Tropic.Op.leSub q5 q2 _) vr
     have q65 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q21 16 q20 27 rfl rfl) q64
     have q79 := Tropic.spot_intro q5 q21 8 ((Scale.R.val m)⁻¹) 27 rfl rfl
     have q80 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q53) q12
     have q81 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofInv _ _ _ _ q50 _ _ q79 rfl q80)
     have q83 := Tropic.Mag.ofUnit _ _ q10 _ q81
     have q91 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q47)
     have q139 := Tropic.checked q5 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 27 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 27 11))))))))) 27 rfl rfl
     have q141 := fun (q1 : ¬Scale.Mod ledgerD q2) => have q60 := (fun (q58 : Tropic.Cmp q5 q32 q2 q11) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q5 q21 q10 q10 q11 _ (Tropic.spot_intro q5 q21 0 q11 27 rfl rfl) q2 _
       (Tropic.spot_intro q5 q21 1 q2 27 rfl rfl) q1 q12 _ (@Tropic.Mag.weak q5 q21 q10 q32 q2 _ (Tropic.spot_intro q5 q21 1 q2 27 rfl rfl) q11 _ (Tropic.spot_intro q5 q21 0 q11 27 rfl rfl) q58 (@Tropic.Step.cmp_z q5 q10 q2 q11 q1)
       (Tropic.Mag.twoMark q5 q10)) (@Tropic.checked q5 q21 _ 27 rfl rfl)) :); have q61 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q21 0 q11 27 rfl rfl) q60 :); have q62 := (Tropic.Lin.plus _ _ _ _ _ q57
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q61 :); have q69 := (fun (q67 : Tropic.Good q5 true true q2) => have q68 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast v) q67 :); (Tropic.Step.cmp_z q5 q10 q2 q11 q1 q68 :) :);
       have q71 := (fun (q56 : ¬Tropic.Promo q5 true q2 q16) => have q63 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q21 10 q16 27 rfl rfl) q56 :); have q66 := (Tropic.Lin.plus q5 q21 true q2 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 27 10))) q63 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16))) q65 :); (Tropic.Lin.finish q5 q21 true q2 true (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.spot_intro q5 q21 1 q2 27 rfl rfl)
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15)))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 16)) (Tropic.Pack.spot (Nat.pow 27 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16))))) (Tropic.Lin.plus _ _ _ _ _ q62 _ q66) 0 (@Tropic.checked q5 q21 _ 27 rfl rfl) q69 :) :); have q72 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction q71) :); have q74 := (fun (q55 : Tropic.Good q5 false false (q10 * q14)) => Tropic.Step.cmp_link _ q32 _ _ q72 (Tropic.Step.cmp_z q5 q10 q2 q11 q1) (@Tropic.Step.prod_left q5 _ q15 q16 rfl q55) :);
       have q75 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q21 3 q10 27 rfl rfl) _ _ (Tropic.spot_intro q5 q21 6 q14 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q21 7 _ 27 rfl rfl) rfl q74 :);
       have q76 := (Tropic.Mag.ofUnit _ _ q10 _ q75 :); have q77 := (Tropic.Mag.plus _ _ _ _ q34 _ (Tropic.Mag.plus _ _ _ _ q54 _ q76) :); have q78 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q49 _ q48) _ q77 :);
       have q82 := (Tropic.Mag.ofUnit _ _ q10 _ (@Tropic.Mag.ofMul q5 q21 _ _ (@Tropic.spot_intro q5 q21 7 _ 27 rfl rfl) q15 _ (@Tropic.spot_intro q5 q21 9 q15 27 rfl rfl) q16 _ (Tropic.spot_intro q5 q21 10 q16 27 rfl rfl) rfl
       (@Tropic.Step.cmp_link q5 q32 q2 q16 q72 (Tropic.Step.cmp_z q5 q10 q2 q11 q1))) :); have q84 := (Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q5 q21 1 q2 27 rfl rfl) _ _ (Tropic.spot_intro q5 q21 10 q16 27 rfl rfl) q72
       (Tropic.Step.cmp_z q5 q10 q2 q11 q1) (Tropic.Mag.twoMark q5 q10) :); have q87 := (fun (q85 : Tropic.Good q5 false false q14) => Tropic.Step.cmp_link _ q32 _ _ q72 (Tropic.Step.cmp_z q5 q10 q2 q11 q1)
       (@Tropic.Step.prod_left q5 _ q15 q16 rfl (@Tropic.Step.prod_right q5 q10 q14 _ rfl q85)) :); have q92 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q91 _ q48) _ (@Tropic.Mag.plus q5 q21 q10 _ q34 _ q76) :); have q95 := (fun
       (q93 : Tropic.Good q5 false false q15) => Tropic.Step.cmp_link _ q32 _ _ q72 (Tropic.Step.cmp_z q5 q10 q2 q11 q1) (@Tropic.Step.prod_right q5 _ q15 q16 rfl q93) :); have q109 := (fun (q46 : Tropic.Cmp q5 q32 q14 q11) =>
       have q88 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 6 q14 27 rfl rfl) _ _ (Tropic.spot_intro q5 q21 0 q11 27 rfl rfl) q46 q87 (Tropic.Mag.twoMark q5 q10) :); have q99 := (fun (q90 : Tropic.Cmp q5 q32 q15 q11) =>
       have q96 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 9 q15 27 rfl rfl) _ _ (Tropic.spot_intro q5 q21 0 q11 27 rfl rfl) q90 q95 (Tropic.Mag.twoMark q5 q10) :); have q97 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.plus q5 q21 q10 _ q82 _ q84) _ (Tropic.Mag.plus _ _ _ _ q88 _ q96) :); have q98 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 0 q11 27 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q2 27 rfl rfl) q1 q12 _
       (Tropic.Mag.plus _ _ _ _ q92 _ q97) (@Tropic.checked q5 q21 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q98 :) :); have q100 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q21 0 q11 27 rfl rfl) q99 :);
       have q104 := (fun (q89 : ¬Tropic.Cmp q5 q32 q15 (Scale.R.val m)⁻¹) => have q101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 0)) q100 (Tropic.Pack.spot (Nat.pow 27 8))
       (Tropic.Lin.ofSmall _ _ false _ false _ _ q79 q89) :); have q102 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q21 _ q15 _ (@Tropic.Lin.rzNeg q5 q21 _ (@Tropic.Lin.radd q5 q21 q11 _
       (Tropic.spot_intro q5 q21 0 q11 27 rfl rfl) _ _ q79 q15 _ (Tropic.spot_intro q5 q21 9 q15 27 rfl rfl) rfl))) _ q101 :); (Tropic.Lin.finish q5 q21 false q15 false (Tropic.Pack.spot (Nat.pow 27 9))
       (Tropic.spot_intro q5 q21 9 q15 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 27 9))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 8)))) q102 0 (@Tropic.checked q5 q21 _ 27 rfl rfl) q95 :) :); have q105 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q5 q21 9 q15 27 rfl rfl) _ _ q79 (Classical.byContradiction q104) q95 (Tropic.Mag.twoMark q5 q10) :); have q106 := (Tropic.Mag.plus _ _ _ _ q84 _ (Tropic.Mag.plus _ _ _ _ q88 _ q105) :);
       have q107 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q83 _ q82) _ q106 :); have q108 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 0 q11 27 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q2 27 rfl rfl) q1 q12 _
       (Tropic.Mag.plus _ _ _ _ q78 _ q107) (@Tropic.checked q5 q21 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q108 :) :); have q110 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q21 0 q11 27 rfl rfl) q109 :);
       have q114 := (fun (q42 : ¬Tropic.Cmp q5 q32 q14 q17) => have q111 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q21 11 q17 27 rfl rfl) q42 :); have q112 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 27 0)) q110 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) q111 :); (Tropic.Lin.finish q5 q21 false q14 false (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.spot_intro q5 q21 6 q14 27 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14)))) (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))))) (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))))) (Tropic.Lin.plus _ _ _ _ _ q45 _ q112) 0 (@Tropic.checked q5 q21 _ 27 rfl rfl) q87 :) :); have q115 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q114) q87 :);
       have q117 := (fun (q38 : ¬Tropic.Cmp q5 q32 q17 (Scale.R.val c)) => have q41 := (Tropic.Lin.plus q5 q21 false q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14))) q40 (Tropic.Pack.spot (Nat.pow 27 4))
       (Tropic.Lin.ofSmall _ _ false _ false _ _ q37 q38) :); (Tropic.Lin.finish q5 q21 false q17 true (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.spot_intro q5 q21 11 q17 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.spot
       (Nat.pow 27 4)))) (Tropic.Lin.plus _ _ _ _ _ q39 _ q41) 0 (@Tropic.checked q5 q21 _ 27 rfl rfl) q115 :) :); have q118 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q117) q115 :);
       have q119 := (Tropic.Mag.weak _ _ _ _ _ _ q37 _ _ (Tropic.spot_intro q5 q21 0 q11 27 rfl rfl) mc q118 (Tropic.Mag.rootMark q5 q10) :); have q120 := (Tropic.Mag.plus _ _ _ _ q119 _ (Tropic.Mag.plus _ _ _ _ q54 _ q76) :);
       have q121 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 6 q14 27 rfl rfl) _ _ (Tropic.spot_intro q5 q21 11 q17 27 rfl rfl) (Classical.byContradiction q114) q87 (Tropic.Mag.twoMark q5 q10) :); have q127 := (fun
       (q123 : Tropic.Cmp q5 q32 q15 q11) => have q124 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q21 q10 _ q82 _ q84) _ (@Tropic.Mag.plus q5 q21 q10 _ q121 _ (@Tropic.Mag.plus q5 q21 q10 _ (@Tropic.Mag.weak q5 q21 q10 q32 q15 _
       (Tropic.spot_intro q5 q21 9 q15 27 rfl rfl) q11 _ (Tropic.spot_intro q5 q21 0 q11 27 rfl rfl) q123 q95 (Tropic.Mag.twoMark q5 q10)) _ (@Tropic.Mag.weak q5 q21 q10 q32 q17 _ (Tropic.spot_intro q5 q21 11 q17 27 rfl rfl) _ _ q37
       (Classical.byContradiction q117) q115 (Tropic.Mag.twoMark q5 q10)))) :); have q125 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q21 q10 _ (Tropic.Mag.plus _ _ _ _ q91 _ q48) _ (@Tropic.Mag.plus q5 q21 q10 _ q34 _
       (@Tropic.Mag.plus q5 q21 q10 _ q119 _ q76))) _ q124 :); have q126 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 0 q11 27 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q2 27 rfl rfl) q1 q12 _ q125
       (@Tropic.checked q5 q21 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q126 :) :); have q128 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q21 0 q11 27 rfl rfl) q127 :); have q133 := (fun (q122 : ¬Tropic.Cmp q5 q32 q15
       (Scale.R.val m)⁻¹) => have q129 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q79 q122 :); have q130 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 0)) q128 (Tropic.Pack.spot (Nat.pow 27 8)) q129 :);
       have q131 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q21 _ q15 _ (@Tropic.Lin.rzNeg q5 q21 _ (@Tropic.Lin.radd q5 q21 q11 _ (Tropic.spot_intro q5 q21 0 q11 27 rfl rfl) _ _ q79 q15 _
       (Tropic.spot_intro q5 q21 9 q15 27 rfl rfl) rfl))) _ q130 :); (Tropic.Lin.finish q5 q21 false q15 false (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.spot_intro q5 q21 9 q15 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot
       (Nat.pow 27 8)))) q131 0 (@Tropic.checked q5 q21 _ 27 rfl rfl) q95 :) :); have q134 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 9 q15 27 rfl rfl) _ _ q79 (Classical.byContradiction q133) q95
       (Tropic.Mag.twoMark q5 q10) :); have q135 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 11 q17 27 rfl rfl) _ _ q37 (Classical.byContradiction q117) q115 (Tropic.Mag.twoMark q5 q10) :);
       have q136 := (Tropic.Mag.plus _ _ _ _ q121 _ (Tropic.Mag.plus _ _ _ _ q134 _ q135) :); have q137 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q21 q10 _ q83 _ (@Tropic.Mag.plus q5 q21 q10 _ q82 _ q84)) _ q136 :);
       have q138 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q36 _ q120) _ q137 :); have q140 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 0 q11 27 rfl rfl) _ _
       (Tropic.spot_intro q5 q21 1 q2 27 rfl rfl) q1 q12 _ q138 q139 :); (Tropic.Mag.finish _ _ q140 :)
     exact Classical.byContradiction q141)
  have bd := mb.mono r.far.le
  let k : Bins G := ⟨n,v,a,b,mn.mono h.coarse,mv.mono h.coarse,ma.mono h.coarse,
    bd.mono h.coarse,by (set_option backward.isDefEq.respectTransparency false in
                         have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                         let q4 : (Hy ℝ) := hnatCast v
                         let q8 := Tropic.Step.zero q3
                         have q9 := Tropic.Op.aliasEq q3 (hnatCast 0) q8 Cash.NSARules.nat_zero
                         have q10 := @Cash.Proof.mzr (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)))
                         have q11 := Tropic.X.NF.scale q3 q8 (hnatCast 0) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q3)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q3)) 0 1 0 0 rfl q9 rfl q10
                         let q12 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))
                         let q13 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) q12
                         have q14 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q3) q13
                         have q15 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 q4 (hnatCast 0)) (Tropic.X.NF.atom q3 q4) q11 q14
                         have q17 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q18 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         let q20 := Tropic.Step.one q3
                         have q22 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) price (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q23 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)))
                         have q24 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q22 q23
                         have q25 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 q20 price) (Tropic.X.NF.one q3) (Tropic.X.NF.atom q3 price) q24
                         have q26 := @Iff.mp (1 ≤ price) (Tropic.Good q3 true true (Tropic.Op.sub q3 q20 price)) (Tropic.Op.leSub q3 q20 price) pn
                         have q27 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q28 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q3))
                         have q29 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q27 q22 q28
                         have q30 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q20 _ _ _ q25 q26) q29
                         have q31 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) price (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                           (Tropic.X.NF.setup q3))))
                         have q32 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q18 q31
                         have q33 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 price q4) (Tropic.X.NF.atom q3 price) (Tropic.X.NF.atom q3 q4) q32
                         have q34 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 price q4)) (Tropic.Op.leSub q3 price q4) vl
                         have q35 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) price (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q36 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q35 q18 q28
                         have q37 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q20 _ _ _ q33 q34) q36
                         have q38 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)))
                         have q39 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q35 q38
                         have q40 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))) q13
                         have q41 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q39 q40
                         have q42 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q18 q38
                         have q44 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q46 := fun (q1 : ¬0 < v) => have q7 := (fun (q5 : ¬Tropic.Good q3 true true (Tropic.Op.sub q3 q4 (hnatCast 0))) => q1 (@Iff.mpr _ _ (@Tropic.X.Map.strict q3 _ _ v _) q5) :);
                           have q16 := (Tropic.X.D.good _ _ q4 _ _ _ q15 (Classical.byContradiction q7) :); have q19 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q16 q17) (Tropic.X.NF.atom q3 q4) q18 :);
                           have q21 := (Tropic.X.D.good _ _ q20 _ _ q13 (Tropic.X.NF.atom q3 q4) q19 :); have q43 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q21 q17) (Tropic.X.D.plus _ _ _ _ _ _ q30 q37 q41) q42 :);
                           have q45 := (Tropic.X.D.doneNeg _ _ _ _ _ q43 (Tropic.X.NF.one q3) q44 :); (Tropic.Step.pos_one _ q45 :)
                         exact Classical.byContradiction q46),pos.le⟩
  refine ⟨k,rfl,rfl,rfl,mn,mv,ma,bd,brake k h flat r ?_ ?_ ?_⟩
  · simp only [Bins.ht,k]; (set_option backward.isDefEq.respectTransparency false in
                            rename_i qi1
                            have q2 := @Bins.mh G k
                            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                            let q6 := Tropic.Step.one q5
                            let q8 := Q 510000000
                            let q9 := Tropic.Step.zero q5
                            have q11 := fun (q7 : Tropic.Good q5 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 q9 q8) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q8 true q7)
                            have q12 := Tropic.Step.cmp_link q5 (Scale.v ledgerD) q8 q6 (@And.right _ _ (@QS_cmp _)) q11
                            have q15 := fun (q13 : ¬Tropic.Cmp q5 (Scale.v T) q6 b) => @Iff.mp _ (¬¬Grow (Scale.v T) 1 b) (Iff.refl (¬Scale.Tiny T b)) big (@Iff.mpr _ _ (@Iff.refl _) q13)
                            have q16 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q15) q12
                            have q17 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Scale.v G) (Scale.v T))
                            let q18 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val (Scale.res' G b q2))
                            let q19 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => b - Scale.R.val (Scale.res G b)) (Tropic.fork q5 1 (fun h => q6) fun h => b)) (Tropic.fork q5 4 (Tropic.fork q5 3
                              (fun h => Scale.v ledgerD) fun h => q18) (Tropic.fork q5 5 (fun h => Scale.R.val (Scale.res G b)) fun h => q9)) }
                            have q20 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 2 b 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) mb q16 (Tropic.Mag.rightMark _ _ _ _ q17)
                            have q22 := Tropic.spot_intro q5 q19 3 (Scale.v ledgerD) 11 rfl rfl
                            have q23 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v T) (Scale.v ledgerD) q6) (@Iff.refl _) (Ridge.far r)
                            have q24 := Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) (@Surf.coarse _ _ _ _ _ qi1 _ _ _ _ h) (Tropic.Step.cmp_z _ _ _ _ q23) (Tropic.Mag.leftMark _ _ _ _ q17)
                            have q25 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) _ _ q22 (@Iff.mp _ _ (@Iff.refl _) (@Ridge.far T j r)) q12 _ q24 (@Tropic.checked q5 q19 _ 11 rfl rfl)
                            have q27 := fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) b q6) => have q21 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q6 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 2 b 11 rfl rfl) q3 q12 _ q20
                              (@Tropic.checked q5 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q21 q25) :)
                            have q28 := Tropic.Op.impApp _ _ (@Scale.res_approx G b) (Classical.byContradiction q27)
                            have q29 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 (b - Scale.R.val (Scale.res G b))) (@Iff.refl _) q28
                            have q31 := Tropic.spot_intro q5 q19 0 (b - Scale.R.val (Scale.res G b)) 11 rfl rfl
                            have q32 := Tropic.spot_intro q5 q19 5 (Scale.R.val (Scale.res G b)) 11 rfl rfl
                            have q33 := Tropic.Op.subRow q5 b (Scale.R.val (Scale.res G b))
                            have q34 := Tropic.Lin.radd _ _ _ _ q31 _ _ q32 _ _ (Tropic.spot_intro q5 q19 2 b 11 rfl rfl) q33
                            have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q19 _ (@Tropic.Lin.radd q5 q19 q18 _ (@Tropic.spot_intro q5 q19 4 q18 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 5 _ 11 rfl rfl) q9 _
                              (@Tropic.spot_intro q5 q19 6 q9 11 rfl rfl) (@Tropic.Op.subRow q5 q9 _))) _ q34
                            have q36 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q9)
                            have q37 := Tropic.Lin.ofGood _ _ _ b _ _ _ (Tropic.spot_intro q5 q19 6 q9 11 rfl rfl) q36
                            have q38 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true b _ q35) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) q37
                            have q41 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q9)
                            have q42 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q5 q19 6 q9 11 rfl rfl) q41
                            have q55 := @Iff.mp (0 < b) (¬Tropic.Good q5 true true b) (Tropic.Op.ltNot q5 q9 b) pos
                            have q62 := fun (q1 : ¬0 < Scale.res' G b q2) => have q45 := (fun (q43 : ¬Tropic.Good q5 true true (Scale.R.val (Scale.res G b))) => q1 (@Iff.mpr _ _ (@RTrop.lt G _ _) (@Iff.mpr _ _
                              (@Tropic.Op.ltNot q5 q9 _) q43)) :); have q46 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q32 (Classical.byContradiction q45) :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 6)) q42
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q46 :); have q48 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q19 _ q18 _ (@Tropic.Lin.radd q5 q19 q18 _
                              (Tropic.spot_intro q5 q19 4 q18 11 rfl rfl) _ _ q32 q9 _ (Tropic.spot_intro q5 q19 6 q9 11 rfl rfl) (@Tropic.Op.subRow q5 q9 _))) _ q47 :); have q50 := (fun (q40 : ¬Tropic.Good q5 true false q18) =>
                              Tropic.Lin.finish q5 q19 true q18 false (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q5 q19 4 q18 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4))
                              (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) q48 0
                              (@Tropic.checked q5 q19 _ 11 rfl rfl) q40 :); have q52 := (fun (q39 : Tropic.Promo q5 false b q18) => Tropic.Step.promo_sign _ _ _ _ q39 (Classical.byContradiction q50) :);
                              have q53 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q19 4 q18 11 rfl rfl) q52 :); have q57 := (fun (q30 : ¬Tropic.Promo q5 true b (b - Scale.R.val (Scale.res G b))) =>
                              have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 4)) q53 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q31 q30) :);
                              (Tropic.Lin.finish q5 q19 true b true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q5 q19 2 b 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                              (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))) (Tropic.Pack.plus (Tropic.Pack.spot
                              (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Lin.plus _ _ _ _ _ q38 _ q54) 0 (@Tropic.checked q5 q19 _ 11 rfl rfl) q55 :) :); have q58 := (Tropic.Step.promo_cmp _ _ _ _
                              (Classical.byContradiction q57) :); have q59 := (Tropic.Step.cmp_link _ (Tropic.Step.two q5) _ _ q58 q16 :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _
                              (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q29 q59 _ (@Tropic.Mag.plus q5 q19 _ _ (@Tropic.Mag.weak q5 q19 _ _ q6 _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) b _ (Tropic.spot_intro q5 q19 2 b 11 rfl rfl)
                              (Classical.byContradiction q15) q12 (Tropic.Mag.rightMark _ _ _ _ q17)) _ (@Tropic.Mag.weak q5 q19 _ _ b _ (Tropic.spot_intro q5 q19 2 b 11 rfl rfl) _ _ q31 q58 q16 (@Tropic.Mag.twoMark q5 _)))
                              (@Tropic.checked q5 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q60 q25) :)
                            exact Classical.byContradiction q62)
  · simp only [Bins.ht,k]; (set_option backward.isDefEq.respectTransparency false in
                            rename_i qi1
                            have q2 := @Bins.mh G k
                            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                            let q6 := Tropic.Step.one q5
                            let q8 := Q 510000000
                            let q9 := Tropic.Step.zero q5
                            have q11 := fun (q7 : Tropic.Good q5 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 q9 q8) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q8 true q7)
                            have q12 := Tropic.Step.cmp_link q5 (Scale.v ledgerD) q8 q6 (@And.right _ _ (@QS_cmp _)) q11
                            have q15 := fun (q13 : ¬Tropic.Cmp q5 (Scale.v T) q6 b) => @Iff.mp _ (¬¬Grow (Scale.v T) 1 b) (Iff.refl (¬Scale.Tiny T b)) big (@Iff.mpr _ _ (@Iff.refl _) q13)
                            have q16 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q15) q12
                            let q17 := Tropic.Mag.join q5 (Scale.v G) (Scale.v T)
                            have q18 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q17)
                            let q19 := Scale.R.val (Scale.res G b)
                            let q20 := b - q19
                            let q21 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q20) fun h => q6) (Tropic.fork q5 2 (fun h => b) (Tropic.fork q5 3 (fun h => Scale.v ledgerD) fun h => q19)) }
                            have q22 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 2 b 7 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q6 7 rfl rfl) mb q16 q18
                            have q24 := Tropic.spot_intro q5 q21 3 (Scale.v ledgerD) 7 rfl rfl
                            have q25 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v T) (Scale.v ledgerD) q6) (@Iff.refl _) (Ridge.far r)
                            have q26 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q17)
                            have q27 := Tropic.Mag.weak _ _ _ _ _ _ q24 _ _ (Tropic.spot_intro q5 q21 1 q6 7 rfl rfl) (@Surf.coarse _ _ _ _ _ qi1 _ _ _ _ h) (Tropic.Step.cmp_z _ _ _ _ q25) q26
                            have q28 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 1 q6 7 rfl rfl) _ _ q24 (@Iff.mp _ _ (@Iff.refl _) (@Ridge.far T j r)) q12 _ q27 (@Tropic.checked q5 q21 _ 7 rfl rfl)
                            have q30 := fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) b q6) => have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q6 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 2 b 7 rfl rfl) q3 q12 _ q22
                              (@Tropic.checked q5 q21 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q23 q28) :)
                            have q31 := Tropic.Op.impApp _ _ (@Scale.res_approx G b) (Classical.byContradiction q30)
                            have q32 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q20) (@Iff.refl _) q31
                            let q38 := Tropic.Step.two q5
                            have q46 := @Iff.mp (0 < b) (¬Tropic.Good q5 true true b) (Tropic.Op.ltNot q5 q9 b) pos
                            have q50 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 1 q6 7 rfl rfl) _ _ (Tropic.spot_intro q5 q21 2 b 7 rfl rfl) (Classical.byContradiction q15) q12 q18
                            have q52 := Tropic.checked q5 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                              (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                            have q55 := fun (q1 : ¬¬Scale.Tiny T (Scale.R.val (Scale.res' G b q2))) => have q36 := (fun (q35 : ¬¬Grow (Scale.v T) 1 (Scale.R.val (Scale.res' G b q2))) => q1 (@Iff.mpr _ _ (@Iff.refl _) q35) :);
                              have q37 := (@Iff.mp _ (¬Tropic.Cmp q5 (Scale.v T) q6 q19) (@Iff.refl _) (Classical.byContradiction q36) :); have q41 := (fun (q34 : Tropic.Promo q5 true b q19) => have q39 := (Tropic.Step.cmp_link _ q38 _ _
                              (Tropic.Step.promo_cmp _ _ _ _ q34) q16 :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 4 q19 7 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q6 7 rfl rfl) q37 q39 _
                              (@Tropic.Mag.plus q5 q21 _ _ (@Tropic.Mag.weak q5 q21 _ _ q6 _ (Tropic.spot_intro q5 q21 1 q6 7 rfl rfl) b _ (Tropic.spot_intro q5 q21 2 b 7 rfl rfl) (Classical.byContradiction q15) q12
                              (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 q21 _ q38 b _ (Tropic.spot_intro q5 q21 2 b 7 rfl rfl) q19 _ (Tropic.spot_intro q5 q21 4 q19 7 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q34) q16
                              (@Tropic.Mag.twoMark q5 _))) (@Tropic.checked q5 q21 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q40 :) :); have q42 := (Tropic.Lin.ofNotPromo q5 q21 b true q19 (Tropic.Pack.spot (Nat.pow 7 4))
                              (Tropic.spot_intro q5 q21 4 q19 7 rfl rfl) q41 :); have q48 := (fun (q33 : ¬Tropic.Promo q5 true b q20) => have q43 := (Tropic.Lin.ofNotPromo q5 q21 b true q20 (Tropic.Pack.spot (Nat.pow 7 0))
                              (Tropic.spot_intro q5 q21 0 q20 7 rfl rfl) q33 :); have q44 := (Tropic.Lin.plus q5 q21 true b (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))) q42 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q43 :);
                              have q45 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q21 _ b _ (@Tropic.Lin.radd q5 q21 q20 _ (@Tropic.spot_intro q5 q21 0 q20 7 rfl rfl) q19 _ (@Tropic.spot_intro q5 q21 4 q19 7 rfl rfl) b _
                              (Tropic.spot_intro q5 q21 2 b 7 rfl rfl) (@Tropic.Op.subRow q5 b q19))) _ q44 :); (Tropic.Lin.finish q5 q21 true b true (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.spot_intro q5 q21 2 b 7 rfl rfl)
                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) q45 0 (@Tropic.checked q5 q21 _ 7 rfl rfl) q46 :) :); have q49 := (Tropic.Step.promo_cmp _ _ _ _
                              (Classical.byContradiction q48) :); have q51 := (Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q5 q21 2 b 7 rfl rfl) _ _ (Tropic.spot_intro q5 q21 0 q20 7 rfl rfl) q49 q16 (Tropic.Mag.twoMark q5 q17) :);
                              have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 0 q20 7 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q6 7 rfl rfl) q32 (Tropic.Step.cmp_link _ q38 _ _ q49 q16) _
                              (Tropic.Mag.plus _ _ _ _ q50 _ q51) q52 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q53 q28) :)
                            exact Classical.byContradiction q55)
  intro u; simp only [Bins.err,Bins.error,k]
  unfold price at vl
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := b / hnatCast v
   have q3 := Eq.ndrec (@Bins.me G k) (@id (Bins.error k = q2) rfl)
   let q4 := Scale.res' G q2 q3
   let q5 := q4 * dragFee X u
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q9 := Tropic.Step.one q8
   let q11 := Q 510000000
   let q12 := Tropic.Step.zero q8
   have q14 := fun (q10 : Tropic.Good q8 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q8 true true q11) (Tropic.Op.ltNot q8 q12 q11) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q8 q11 true q10)
   let q15 := Scale.v ledgerD
   have q16 := Tropic.Step.cmp_link q8 q15 q11 q9 (@And.right _ _ (@QS_cmp _)) q14
   let q18 := Scale.R.val (dragFee X u)
   let q23 := Scale.R.val (Scale.res G q2)
   let q24 := q2 - q23
   let q25 := Tropic.Op.inv q8 (Scale.R.val m)
   let q26 := 1 + Scale.R.val c
   let q27 := q15 * q26
   let q28 := 1 + (Scale.R.val m)⁻¹
   let q29 := q27 * q28
   let q30 := Tropic.Op.inv q8 (hnatCast v)
   have q31 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q32 : (Tropic.Basis q8) := { base := 33, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => Tropic.Step.cost q8 q15) fun h => q9) (Tropic.fork q8 2 (fun h => q15) (Tropic.fork q8 3 (fun h => q24)
                                      fun h => q23))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q18) (Tropic.fork q8 6 (fun h => Scale.R.val q4 * q18) fun h => q25)) (Tropic.fork q8 8 (fun h => Scale.R.val q5 / Scale.R.val m)
                                      (Tropic.fork q8 9 (fun h => q26) fun h => q27)))) (Tropic.fork q8 15 (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => q28) fun h => q29) (Tropic.fork q8 13 (fun h => hnatCast v) (Tropic.fork q8 14
     (fun h => q2) fun h => b))) (Tropic.fork q8 18 (Tropic.fork q8 16 (fun h => q30) (Tropic.fork q8 17 (fun h => Tropic.Op.sub q8 q18 (Scale.R.val c)) fun h => Scale.R.val c)) (Tropic.fork q8 19 (fun h => Tropic.Op.sub q8 q29
     (hnatCast v)) (Tropic.fork q8 20 (fun h => 2) fun h => Tropic.Op.sub q8 2 q15)))) }
   have q33 := Tropic.spot_intro q8 q32 6 (Scale.R.val q4 * q18) 33 rfl rfl
   have q37 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v T) q15 q9) (@Iff.refl _) (Ridge.far r)
   have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q32 _ _ (@Tropic.spot_intro q8 q32 17 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q8 q32 18 _ 33 rfl rfl) q18 _ (Tropic.spot_intro q8 q32 5 q18 33 rfl rfl)
     (@Tropic.Op.subRow q8 q18 _)) _ (@Tropic.Lin.rzNeg q8 q32 _ (@Tropic.Lin.radd q8 q32 q9 _ (Tropic.spot_intro q8 q32 1 q9 33 rfl rfl) _ _ (@Tropic.spot_intro q8 q32 18 _ 33 rfl rfl) q26 _
     (Tropic.spot_intro q8 q32 9 q26 33 rfl rfl) rfl))
   have q40 := @Iff.mp _ (Tropic.Good q8 true false q18) (@RTrop.le G 0 (dragFee X u)) (And.left (z u))
   have q41 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q8 q32 5 q18 33 rfl rfl) q40
   have q42 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q39) (Tropic.Pack.spot (Nat.pow 33 5)) q41
   have q43 := Tropic.spot_intro q8 q32 17 (Tropic.Op.sub q8 q18 (Scale.R.val c)) 33 rfl rfl
   have q44 := Iff.mp (@RTrop.le G (dragFee X u) c) (And.right (z u))
   have q45 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q18 (Scale.R.val c))) (Tropic.Op.leSub q8 q18 (Scale.R.val c)) q44
   have q49 := fun (q38 : ¬Tropic.Promo q8 true q9 q26) => have q46 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q32 9 q26 33 rfl rfl) q38 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 17))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q43 q45) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) q46 :);
     (Tropic.Lin.finish q8 q32 true q9 true (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.spot_intro q8 q32 1 q9 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 33 17)) (Tropic.Pack.spot (Nat.pow 33 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.spot (Nat.pow 33 18)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))))) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))))
        (Tropic.Lin.plus _ _ _ _ _ q42 _ q47) 0 (@Tropic.checked q8 q32 _ 33 rfl rfl) (Tropic.Step.pos_one q8) :)
   have q50 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q49)
   let q51 := Tropic.Step.two q8
   have q52 := Tropic.Step.prod_nz q8 q15 q26 q27 rfl (Tropic.Step.cmp_z _ _ _ _ q37) (Tropic.Step.cmp_link _ q51 _ _ q50 q16)
   have q53 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q32 2 q15 33 rfl rfl) _ _ (Tropic.spot_intro q8 q32 9 q26 33 rfl rfl) _ _ (Tropic.spot_intro q8 q32 10 q27 33 rfl rfl) rfl q52
   have q54 := Tropic.Mag.ofUnit _ _ (Scale.v T) _ (Tropic.Mag.negUnit _ _ _ q53)
   have q56 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzNeg q8 q32 _ (@Tropic.Lin.radd q8 q32 q9 _ (Tropic.spot_intro q8 q32 1 q9 33 rfl rfl) q25 _ (@Tropic.spot_intro q8 q32 7 q25 33 rfl rfl) q28 _
     (Tropic.spot_intro q8 q32 11 q28 33 rfl rfl) rfl))
   have q58 := Iff.mp (@RTrop.lt G 0 m) (@Surf.pos _ _ _ _ _ qi1 _ _ _ _ h)
   have q60 := fun (q57 : ¬Tropic.Good q8 true false q25) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val m)) (¬Tropic.Good q8 true true (Scale.R.val m)) (Tropic.Op.ltNot q8 q12 (Scale.R.val m)) q58 (@Iff.mp _ _
     (@Tropic.Step.inv_good q8 _ q25 rfl _ _) (@Tropic.Step.sign_cover q8 q25 q57))
   have q61 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q8 q32 7 q25 33 rfl rfl) (Classical.byContradiction q60)
   have q65 := fun (q55 : ¬Tropic.Promo q8 true q9 q28) => have q62 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q32 11 q28 33 rfl rfl) q55 :); have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 7)) q61
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11))) q62 :); (Tropic.Lin.finish q8 q32 true q9 true (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.spot_intro q8 q32 1 q9 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11))))) (Tropic.Pack.plus
                                                                      (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11))))) (Tropic.Lin.plus _ _ _ _ _ q56 _ q63) 0 (@Tropic.checked q8 q32 _ 33 rfl rfl)
                                                                      (Tropic.Step.pos_one q8) :)
   have q66 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q65)
   have q67 := Tropic.Step.prod_nz q8 q27 q28 q29 rfl q52 (Tropic.Step.cmp_link _ q51 _ _ q66 q16)
   have q68 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q32 10 q27 33 rfl rfl) _ _ (Tropic.spot_intro q8 q32 11 q28 33 rfl rfl) _ _ (Tropic.spot_intro q8 q32 12 q29 33 rfl rfl) rfl q67
   have q69 := Tropic.Mag.ofUnit _ _ (Scale.v T) _ (Tropic.Mag.negUnit _ _ _ q68)
   have q70 := Tropic.spot_intro q8 q32 0 (Tropic.Step.cost q8 q15) 33 rfl rfl
   have q72 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q32 1 q9 33 rfl rfl)
   have q73 := Tropic.Mag.ofUnit _ _ (Scale.v T) _ (Tropic.Mag.negUnit _ _ _ q72)
   have q74 := Tropic.Step.cmp_link _ q51 _ _ (Tropic.Step.cost_lb q8 q15) (Tropic.Step.cmp_z _ _ _ _ q37)
   have q77 := Tropic.Mag.weak _ _ _ q51 _ _ (Tropic.spot_intro q8 q32 2 q15 33 rfl rfl) _ _ q70 (Tropic.Step.cost_lb q8 q15) (Tropic.Step.cmp_z _ _ _ _ q37) (Tropic.Mag.twoMark q8 (Scale.v T))
   have q79 := Tropic.Mag.ofUnit _ _ (Scale.v T) _ q72
   have q81 := fun (q71 : Tropic.Cmp q8 q51 (Tropic.Step.cost q8 q15) q9) => have q75 := (Tropic.Mag.weak _ _ _ _ _ _ q70 _ _ (Tropic.spot_intro q8 q32 1 q9 33 rfl rfl) q71 q74 (Tropic.Mag.twoMark q8 (Scale.v T)) :);
     have q76 := (Tropic.Mag.forceMark _ _ _ _ _ q70 _ (Tropic.Mag.plus _ _ _ _ q73 _ q75) (@Tropic.checked q8 q32 _ 33 rfl rfl) :); have q78 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q70 q76) _ q77 :);
     have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q32 1 q9 33 rfl rfl) _ _ (Tropic.spot_intro q8 q32 2 q15 33 rfl rfl) q37 q16 _ (Tropic.Mag.plus _ _ _ _ q79 _ q78) (@Tropic.checked q8 q32 _ 33 rfl rfl) :);
     (Tropic.Mag.finish _ _ q80 :)
   have q82 := Tropic.Mag.weak _ _ _ q51 _ _ q70 _ _ (Tropic.spot_intro q8 q32 2 q15 33 rfl rfl) (Tropic.Step.cost_ub _ _ q81) q74 (Tropic.Mag.twoMark q8 (Scale.v T))
   have q83 := Tropic.Mag.plus _ _ _ _ q54 _ (Tropic.Mag.plus _ _ _ _ q69 _ q82)
   have q89 := Tropic.spot_intro q8 q32 13 (hnatCast v) 33 rfl rfl
   have q91 := Tropic.spot_intro q8 q32 19 (Tropic.Op.sub q8 q29 (hnatCast v)) 33 rfl rfl
   have q92 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q29 (hnatCast v))) (Tropic.Op.leSub q8 q29 (hnatCast v)) vl
   have q97 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q8 q32 _ (@Tropic.Lin.rscale q8 q32 _ _ (@Tropic.spot_intro q8 q32 20 _ 33 rfl rfl) q9 _ (Tropic.spot_intro q8 q32 1 q9 33 rfl rfl) 1 2 (@Tropic.Op.castRow q8 2)) _
     (@Tropic.Lin.radd q8 q32 _ _ (@Tropic.spot_intro q8 q32 21 _ 33 rfl rfl) q15 _ (Tropic.spot_intro q8 q32 2 q15 33 rfl rfl) _ _ (@Tropic.spot_intro q8 q32 20 _ 33 rfl rfl) (@Tropic.Op.subRow q8 _ q15)))
   have q99 := Tropic.spot_intro q8 q32 21 (Tropic.Op.sub q8 2 q15) 33 rfl rfl
   have q100 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 2 q15)) (Tropic.Op.leSub q8 2 q15) (Scale.two_le (QS 510000000))
   have q103 := fun (q96 : ¬Tropic.Good q8 true false q15) => have q98 := (Tropic.Lin.ofGood _ _ true q9 true _ _ (Tropic.spot_intro q8 q32 2 q15 33 rfl rfl) (Tropic.Step.sign_cover _ _ q96) :); have q101 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))) q98 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 21))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q99 q100) :);
     (Tropic.Lin.finish q8 q32 true q9 true (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.spot_intro q8 q32 1 q9 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 20)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 21)) (Tropic.Pack.spot (Nat.pow 33 2))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 33 20))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 21))))) (Tropic.Lin.plus _ _ _ _ _ q97 _ q101) 1 (@Tropic.checked q8 q32 _ 33 rfl rfl)
        (Tropic.Step.pos_one q8) :)
   have q106 := fun (q104 : ¬Tropic.Good q8 true false q26) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q49) (Tropic.Step.sign_cover _ _ q104)
   have q107 := Tropic.Step.prod_sign q8 q15 q26 q27 rfl false false (Classical.byContradiction q103) (Classical.byContradiction q106)
   have q110 := fun (q108 : ¬Tropic.Good q8 true false q28) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q65) (Tropic.Step.sign_cover _ _ q108)
   have q111 := Tropic.Step.prod_sign q8 q27 q28 q29 rfl false false q107 (Classical.byContradiction q110)
   have q113 := fun (q95 : Tropic.Good q8 true true q29) => Tropic.Step.prod_nz q8 q27 q28 q29 rfl q52 (Tropic.Step.cmp_link _ q51 _ _ q66 q16) (Tropic.Step.sign_zero _ _ q111 q95)
   have q115 := fun (q90 : ¬Tropic.Cmp q8 q51 q29 (hnatCast v)) => have q93 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q89 q90) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 19))) (Tropic.Lin.ofGood _ _ _ q29 _ _ _ q91 q92) :); have q94 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q32 _ q29 _ (@Tropic.Lin.radd q8 q32 _ _
     (@Tropic.spot_intro q8 q32 19 _ 33 rfl rfl) _ _ q89 q29 _ (Tropic.spot_intro q8 q32 12 q29 33 rfl rfl) (@Tropic.Op.subRow q8 q29 _))) _ q93 :);
     (Tropic.Lin.finish q8 q32 true q29 true (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.spot_intro q8 q32 12 q29 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 19)) (Tropic.Pack.spot
        (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 19))))) q94 0
        (@Tropic.checked q8 q32 _ 33 rfl rfl) q113 :)
   have q116 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q115) q67
   have q117 := Tropic.Mag.ofInv _ _ _ _ q89 _ _ (Tropic.spot_intro q8 q32 16 q30 33 rfl rfl) rfl q116
   have q118 := Tropic.Mag.ofUnit _ _ (Scale.v T) _ (Tropic.Mag.negUnit _ _ _ q117)
   have q120 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q32 12 q29 33 rfl rfl) _ _ q89 (Classical.byContradiction q115) q67 (Tropic.Mag.twoMark q8 (Scale.v T))
   have q124 := fun (q122 : ¬Tropic.Good q8 true false q9) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q122)
   have q125 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q8 q32 1 q9 33 rfl rfl) (Classical.byContradiction q124)
   have q131 := fun (q129 : Tropic.Good q8 true true q25) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val m)) (¬Tropic.Good q8 true true (Scale.R.val m)) (Tropic.Op.ltNot q8 q12 (Scale.R.val m)) q58 (@Iff.mp _ _
     (@Tropic.Step.inv_good q8 _ q25 rfl _ _) q129)
   have q133 := fun (q121 : ¬Tropic.Cmp q8 q51 q25 q28) => have q126 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q32 11 q28 33 rfl rfl) q121 :); have q127 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 33 1)) q125 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11))) q126 :); have q128 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q32 _ q25 _ (@Tropic.Lin.rzNeg q8 q32 _ (@Tropic.Lin.radd q8 q32 q9 _
     (Tropic.spot_intro q8 q32 1 q9 33 rfl rfl) q25 _ (Tropic.spot_intro q8 q32 7 q25 33 rfl rfl) q28 _ (Tropic.spot_intro q8 q32 11 q28 33 rfl rfl) rfl))) _ q127 :);
     (Tropic.Lin.finish q8 q32 true q25 true (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.spot_intro q8 q32 7 q25 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1))
        (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11))))) q128 0
        (@Tropic.checked q8 q32 _ 33 rfl rfl) q131 :)
   have q136 := fun (q134 : Tropic.Good q8 false false q25) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val m)) (¬Tropic.Good q8 true true (Scale.R.val m)) (Tropic.Op.ltNot q8 q12 (Scale.R.val m)) q58
     (@Iff.mp _ _ (@Tropic.Step.inv_good q8 _ q25 rfl _ _) (@Tropic.Step.of_zero q8 q25 _ q134))
   have q137 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q32 7 q25 33 rfl rfl) _ _ (Tropic.spot_intro q8 q32 11 q28 33 rfl rfl) (Classical.byContradiction q133) q136 (Tropic.Mag.twoMark q8 (Scale.v T))
   have q144 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q8 q32 1 q9 33 rfl rfl) (Classical.byContradiction q124)
   have q145 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q32 _ q18 _ q39) (Tropic.Pack.spot (Nat.pow 33 1)) q144
   have q146 := Tropic.checked q8 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 17)) (Tropic.Pack.spot (Nat.pow 33 18))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.spot (Nat.pow 33 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))))) (Tropic.Pack.spot
     (Nat.pow 33 1))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 5))) 1))) 33 rfl rfl
   have q167 := Tropic.checked q8 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))))) 33 rfl rfl
   have q173 := Tropic.Lin.ofZero _ _ false q23 _ (@Tropic.Lin.rzNeg q8 q32 _ (@Tropic.Lin.radd q8 q32 q24 _ (@Tropic.spot_intro q8 q32 3 q24 33 rfl rfl) q23 _ (Tropic.spot_intro q8 q32 4 q23 33 rfl rfl) q2 _
     (Tropic.spot_intro q8 q32 14 q2 33 rfl rfl) (@Tropic.Op.subRow q8 q2 q23)))
   have q191 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q8 (Scale.v G) (Scale.v T)) _ (Tropic.Mag.negUnit _ _ _ q72)
   have q195 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 (Scale.v G) (Scale.v T))
   have q197 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q8 (Scale.v G) (Scale.v T)) _ (Tropic.Mag.negUnit _ _ _ q53)
   have q198 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q8 (Scale.v G) (Scale.v T)) _ (Tropic.Mag.negUnit _ _ _ q68)
   have q200 := Tropic.Mag.scaleLB _ _ (Tropic.Mag.join q8 (Scale.v G) (Scale.v T)) _ _ q70
   have q201 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 (Scale.v G) (Scale.v T))
   have q202 := Tropic.Mag.weak _ _ _ q51 _ _ q70 _ _ (Tropic.spot_intro q8 q32 2 q15 33 rfl rfl) (Tropic.Step.cost_ub _ _ q81) q74 q201
   have q203 := Tropic.Mag.plus _ _ _ _ q191 _ (@Tropic.Mag.plus q8 q32 _ _ q202 _ (@Tropic.Mag.weak q8 q32 _ _ q15 _ (Tropic.spot_intro q8 q32 2 q15 33 rfl rfl) q9 _ (Tropic.spot_intro q8 q32 1 q9 33 rfl rfl)
     (@Surf.coarse G κ C V A qi1 T f X m h) (Tropic.Step.cmp_z _ _ _ _ q37) (@Tropic.Mag.leftMark q8 _ _ _ q195)))
   have q204 := Tropic.Mag.forceMark _ _ _ _ _ q70 _ q203 (@Tropic.checked q8 q32 _ 33 rfl rfl)
   have q205 := Tropic.Mag.weak _ _ _ _ _ _ q89 _ _ (Tropic.spot_intro q8 q32 1 q9 33 rfl rfl) mv q116 q204
   have q206 := Tropic.Mag.plus _ _ _ _ q200 _ (Tropic.Mag.plus _ _ _ _ q202 _ q205)
   have q211 := fun (q1 : ¬Small T m q5) => have q20 := (fun (q19 : ¬Tropic.Cmp q8 (Scale.v T) q9 (Scale.R.val q5 / Scale.R.val m)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q19) :); have q22 := (fun (q17 : Tropic.Good q8 false false
     (Scale.R.val q4 * q18)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) q16 (@Tropic.Step.prod_left q8 _ _ _ (@Tropic.Op.divRow q8 _ _) q17) :); have q34 := (Tropic.Mag.ofMul _ _ _ _
     (Tropic.spot_intro q8 q32 4 q23 33 rfl rfl) _ _ (Tropic.spot_intro q8 q32 5 q18 33 rfl rfl) _ _ q33 (@Eq.refl (Hy ℝ) (Scale.R.val q4 * q18)) q22 :); have q35 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q32 _ _
     (@Tropic.Mag.ofMul q8 q32 _ _ q33 q25 _ (@Tropic.spot_intro q8 q32 7 q25 33 rfl rfl) _ _ (@Tropic.spot_intro q8 q32 8 _ 33 rfl rfl) (@Tropic.Op.divRow q8 _ _) (@Tropic.Step.cmp_link q8 _ q9 _ (Classical.byContradiction q20) q16))) _
     (@Tropic.Mag.weak q8 q32 _ _ q9 _ (@Tropic.spot_intro q8 q32 1 q9 33 rfl rfl) _ _ (@Tropic.spot_intro q8 q32 8 _ 33 rfl rfl) (Classical.byContradiction q20) q16 (@Tropic.Mag.rootMark q8 _)) :); have q36 := (Tropic.Mag.ofUnit _ _
     (Scale.v T) _ q34 :); have q84 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q36 _ q35) _ q83 :); have q141 := (fun (q139 : Tropic.Good q8 true true q18) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) q16
     (@Tropic.Step.prod_left q8 _ q25 _ (@Tropic.Op.divRow q8 _ _) (@Tropic.Step.prod_right q8 q23 q18 _ (@Eq.refl (Hy ℝ) (Scale.R.val q4 * q18)) (@Tropic.Step.sign_zero q8 q18 q40 q139))) :); have q148 := (fun
     (q138 : ¬Tropic.Cmp q8 q51 q18 q26) => have q142 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q32 9 q26 33 rfl rfl) q138 :); have q143 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 17))) (@Tropic.Lin.ofGood q8 q32 _ q18 _ _ _ q43 q45) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) q142 :); (Tropic.Lin.finish q8 q32 true q18 true (Tropic.Pack.spot (Nat.pow 33 5))
     (Tropic.spot_intro q8 q32 5 q18 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 17)) (Tropic.Pack.spot (Nat.pow 33 18))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.spot (Nat.pow 33 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))))) (Tropic.Pack.spot
     (Nat.pow 33 1))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))))) (Tropic.Lin.plus _ _ _ _ _ q145 _ q143) 0 q146 q141 :) :); have q151 := (fun
     (q149 : Tropic.Good q8 false false q18) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) q16 (@Tropic.Step.prod_left q8 _ q25 _ (@Tropic.Op.divRow q8 _ _) (@Tropic.Step.prod_right q8 q23 q18 _ (@Eq.refl (Hy ℝ)
     (Scale.R.val q4 * q18)) q149)) :); have q152 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q32 5 q18 33 rfl rfl) _ _ (Tropic.spot_intro q8 q32 9 q26 33 rfl rfl) (Classical.byContradiction q148) q151 (Tropic.Mag.twoMark q8
     (Scale.v T)) :); have q156 := (fun (q154 : Tropic.Good q8 false false q23) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) q16 (@Tropic.Step.prod_left q8 _ q25 _ (@Tropic.Op.divRow q8 _ _)
     (@Tropic.Step.prod_left q8 q23 q18 _ (@Eq.refl (Hy ℝ) (Scale.R.val q4 * q18)) q154)) :); have q157 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q32 4 q23 33 rfl rfl) _ _ (Tropic.spot_intro q8 q32 1 q9 33 rfl rfl)
     (@Scale.R.mod G (Scale.res G q2)) q156 (Tropic.Mag.rootMark q8 (Scale.v G)) :); have q169 := (fun (q6 : ¬Tropic.Cmp q8 (Scale.v G) q2 q9) => have q87 := (fun (q85 : Tropic.Good q8 false false b) =>
     have q86 := (Tropic.Step.prod_left q8 b q30 q2 (Tropic.Op.divRow q8 b (hnatCast v)) q85 :); (Tropic.Step.cmp_z _ _ _ _ q6 q86 :) :); have q88 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q32 15 b 33 rfl rfl) _ _
     (Tropic.spot_intro q8 q32 1 q9 33 rfl rfl) mb q87 (Tropic.Mag.rootMark q8 (Scale.v T)) :); have q119 := (Tropic.Mag.plus _ _ _ _ q118 _ (@Tropic.Mag.ofUnit q8 q32 _ _ (@Tropic.Mag.ofMul q8 q32 b _
     (Tropic.spot_intro q8 q32 15 b 33 rfl rfl) q30 _ (Tropic.spot_intro q8 q32 16 q30 33 rfl rfl) q2 _ (@Tropic.spot_intro q8 q32 14 q2 33 rfl rfl) (Tropic.Op.divRow q8 b (hnatCast v)) (@Tropic.Step.cmp_z q8 _ q2 q9 q6))) :);
     have q160 := (fun (q153 : Tropic.Cmp q8 q51 q2 q23) => have q158 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q32 14 q2 33 rfl rfl) _ _ (Tropic.spot_intro q8 q32 4 q23 33 rfl rfl) q153 (Tropic.Step.cmp_z _ _ _ _ q6)
     (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q159 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q32 1 q9 33 rfl rfl) _ _ (Tropic.spot_intro q8 q32 14 q2 33 rfl rfl) q6 q16 _ (Tropic.Mag.plus _ _ _ _ q157 _ q158)
     (@Tropic.checked q8 q32 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q159 :) :); have q161 := (Tropic.Mag.strong _ _ (Scale.v T) _ _ _ (Tropic.spot_intro q8 q32 4 q23 33 rfl rfl) _ _
     (Tropic.spot_intro q8 q32 14 q2 33 rfl rfl) q160 q156 :); have q162 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q120 _ q137) _ (Tropic.Mag.plus _ _ _ _ q152 _ q161) :); have q163 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q88 _ q119) _ q162 :); have q164 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q8 _ 0 _ 33 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q84 _ q163) (@Tropic.checked q8 q32 _ 33 rfl rfl) :);
     have q165 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q70 q164) _ q77 :); have q166 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ (@Tropic.spot_intro q8 _ 1 q9 33 rfl rfl))) _ q165 :);
     have q168 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q32 1 q9 33 rfl rfl) _ _ (Tropic.spot_intro q8 q32 2 q15 33 rfl rfl) q37 q16 _ q166 q167 :); (Tropic.Mag.finish _ _ q168 :) :); have q170 := (Tropic.Op.impApp _ _
     (@Scale.res_approx G q2) (Classical.byContradiction q169) :); have q171 := (@Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q9 q24) (@Iff.refl _) q170 :); have q175 := (Tropic.Mag.plus _ _ _ _ q36 _ (@Tropic.Mag.ofUnit q8 q32 _ _
     (@Tropic.Mag.ofMul q8 q32 _ _ q33 q25 _ (Tropic.spot_intro q8 q32 7 q25 33 rfl rfl) _ _ (@Tropic.spot_intro q8 q32 8 _ 33 rfl rfl) (@Tropic.Op.divRow q8 _ _) (@Tropic.Step.cmp_link q8 _ q9 _ (Classical.byContradiction q20) q16))) :);
     have q176 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q79 _ q175) _ (@Tropic.Mag.plus q8 q32 _ _ (@Tropic.Mag.weak q8 q32 _ _ q9 _ (Tropic.spot_intro q8 q32 1 q9 33 rfl rfl) _ _ (@Tropic.spot_intro q8 q32 8 _ 33 rfl rfl)
     (Classical.byContradiction q20) q16 (Tropic.Mag.rootMark q8 (Scale.v T))) _ (@Tropic.Mag.plus q8 q32 _ _ q54 _ q69)) :); have q184 := (fun (q174 : Tropic.Cmp q8 q51 q23 q2) => have q179 := (fun (q177 : Tropic.Good q8 false false b) =>
     have q178 := (Tropic.Step.prod_left q8 b q30 q2 (Tropic.Op.divRow q8 b (hnatCast v)) q177 :); (Tropic.Step.cmp_link _ _ _ _ q174 q156 q178 :) :); have q180 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q32 15 b 33 rfl rfl) _ _
     (Tropic.spot_intro q8 q32 1 q9 33 rfl rfl) mb q179 (Tropic.Mag.rootMark q8 (Scale.v T)) :); have q181 := (Tropic.Mag.plus _ _ _ _ q118 _ (@Tropic.Mag.ofUnit q8 q32 _ _ (@Tropic.Mag.ofMul q8 q32 b _
     (Tropic.spot_intro q8 q32 15 b 33 rfl rfl) q30 _ (Tropic.spot_intro q8 q32 16 q30 33 rfl rfl) q2 _ (Tropic.spot_intro q8 q32 14 q2 33 rfl rfl) (Tropic.Op.divRow q8 b (hnatCast v)) (@Tropic.Step.cmp_link q8 q51 q23 q2 q174 q156))) :);
     have q182 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q180 _ q181) _ (@Tropic.Mag.plus q8 q32 _ _ (@Tropic.Mag.plus q8 q32 _ _ (@Tropic.Mag.weak q8 q32 _ q51 q23 _ (Tropic.spot_intro q8 q32 4 q23 33 rfl rfl) q2 _
     (Tropic.spot_intro q8 q32 14 q2 33 rfl rfl) q174 q156 (Tropic.Mag.twoMark q8 (Scale.v T))) _ q120) _ (@Tropic.Mag.plus q8 q32 _ _ q137 _ q152)) :); have q183 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q32 1 q9 33 rfl rfl) _ _ (Tropic.spot_intro q8 q32 2 q15 33 rfl rfl) q37 q16 _ (Tropic.Mag.plus _ _ _ _ q176 _ q182) (@Tropic.checked q8 q32 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q183 :) :);
     have q185 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q32 14 q2 33 rfl rfl) q184 :); have q189 := (fun (q172 : ¬Tropic.Cmp q8 q51 q23 q24) => have q186 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q8 q32 3 q24 33 rfl rfl) q172 :); have q187 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))) q185 (Tropic.Pack.spot (Nat.pow 33 3)) q186 :); (Tropic.Lin.finish q8 q32 false q23 true
     (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.spot_intro q8 q32 4 q23 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))) (Tropic.Pack.spot (Nat.pow 33 3)))) (Tropic.Lin.plus _ _ _ _ _ q173 _ q187) 0
     (@Tropic.checked q8 q32 _ 33 rfl rfl) q156 :) :); have q190 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q189) q156 :); have q192 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q8 (Scale.v G) (Scale.v T)) _ q34 :);
     have q193 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q8 (Scale.v G) (Scale.v T)) _ (@Tropic.Mag.ofMul q8 q32 _ _ q33 q25 _ (Tropic.spot_intro q8 q32 7 q25 33 rfl rfl) _ _ (@Tropic.spot_intro q8 q32 8 _ 33 rfl rfl)
     (@Tropic.Op.divRow q8 _ _) (@Tropic.Step.cmp_link q8 _ q9 _ (Classical.byContradiction q20) q16)) :); have q194 := (Tropic.Mag.plus _ _ _ _ q191 _ (Tropic.Mag.plus _ _ _ _ q192 _ q193) :); have q196 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q32 1 q9 33 rfl rfl) _ _ (@Tropic.spot_intro q8 q32 8 _ 33 rfl rfl) (Classical.byContradiction q20) q16 (Tropic.Mag.rightMark _ _ _ _ q195) :); have q199 := (Tropic.Mag.plus _ _ _ _ q196 _
     (Tropic.Mag.plus _ _ _ _ q197 _ q198) :); have q207 := (Tropic.Mag.plus _ _ _ _ q206 _ (@Tropic.Mag.plus q8 q32 _ _ (@Tropic.Mag.plus q8 q32 _ _ (@Tropic.Mag.weak q8 q32 _ q51 q23 _ (Tropic.spot_intro q8 q32 4 q23 33 rfl rfl) q24 _
     (Tropic.spot_intro q8 q32 3 q24 33 rfl rfl) (Classical.byContradiction q189) q156 q201) _ (@Tropic.Mag.weak q8 q32 _ q51 q29 _ (Tropic.spot_intro q8 q32 12 q29 33 rfl rfl) _ _ q89 (Classical.byContradiction q115) q67 q201)) _
     (@Tropic.Mag.plus q8 q32 _ _ (@Tropic.Mag.weak q8 q32 _ q51 q25 _ (Tropic.spot_intro q8 q32 7 q25 33 rfl rfl) q28 _ (Tropic.spot_intro q8 q32 11 q28 33 rfl rfl) (Classical.byContradiction q133) q136 q201) _
     (@Tropic.Mag.weak q8 q32 _ q51 q18 _ (Tropic.spot_intro q8 q32 5 q18 33 rfl rfl) q26 _ (Tropic.spot_intro q8 q32 9 q26 33 rfl rfl) (Classical.byContradiction q148) q151 q201))) :); have q208 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q194 _ q199) _ q207 :); have q209 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 3 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 33 rfl rfl) q171 q190 _ q208
     (@Tropic.checked q8 q32 _ 33 rfl rfl) :); have q210 := (Tropic.Mag.joinOut _ _ _ _ q209 (@Tropic.Mag.forceOut q8 q32 _ _ q9 _ (Tropic.spot_intro q8 q32 1 q9 33 rfl rfl) q15 _ (Tropic.spot_intro q8 q32 2 q15 33 rfl rfl) q37 q16 _
     (@Tropic.Mag.weak q8 q32 _ _ q15 _ (Tropic.spot_intro q8 q32 2 q15 33 rfl rfl) q9 _ (Tropic.spot_intro q8 q32 1 q9 33 rfl rfl) (@Surf.coarse G κ C V A qi1 T f X m h) (Tropic.Step.cmp_z _ _ _ _ q37) (@Tropic.Mag.leftMark q8 _ _ _ q195))
     (@Tropic.checked q8 q32 _ 33 rfl rfl)) :); (Tropic.Mag.finish _ _ q210 :)
   exact Classical.byContradiction q211)
