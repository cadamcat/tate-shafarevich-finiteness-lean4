-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Surf
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Two

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

/-- Cut arrays, preordered by low expected leakage. -/
structure Fish (V : C.Obj) (I : NSA.Obj.{0}) (_ : G.R) where
  cut : I → V.Sub
  legal : Legal cut

namespace Fish
variable {I : NSA.Obj.{0}} [Testable I] [Nonempty I] {m : G.R}
local notation "F" => Fish V I m


def loss (a b : F) := ravg fun i => (a.cut i).leak (b.cut i)

theorem nn (a b : F) : 0 ≤ loss a b := by
  unfold loss; (suffices q0 : ∀ (i : NSA.Obj.El I), 0 ≤ Sub.leak (a.cut i) (b.cut i) from (by
                   set_option backward.isDefEq.respectTransparency false in
                   rename_i qi1 qi2
                   have q1 := @instHFiniteOfTestable _ qi1
                   have q2 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif I)) qi1
                   have q3 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q2) 0 rfl
                   have q10 := fun (q4 : Probe) (q5 : NSA.Obj.El q4.obj → NSA.Obj.El I) (q6 : Plot q5) => have q7 := (Plot.app (@Sub.legal_leak G κ C q4) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q4) :); have q8 := (Plot.app q7
                     (Plot.app (@legal G κ C V I m a q4) q6) :); (Plot.app q8 (Plot.app (@legal G κ C V I m b q4) q6) :)
                   have q11 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.leak
                     (a.cut i) (b.cut i)) q10
                   have q12 := @instModMassMeasure I G (HDist.unif I)
                   have q13 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval (HDist.measure (HDist.unif I))) (fun i => Sub.leak (a.cut i) (b.cut i)) q11
                   have q14 := @instSupportSupp I (HDist.measure (HDist.unif I))
                   have q15 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q2 q12 _ q14
                   have q16 := @Scale.instIsStrictOrderedRingR G
                   exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q3 q13 True.intro q0)); intro; exact Sub.leak_nonneg ..

instance : Preorder F where
  le a b := Small pebble m (loss a b)
  le_refl a := by
    simp [Small,loss]
    (set_option backward.isDefEq.respectTransparency false in
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     let q5 := Tropic.Step.one q4
     let q6 := Tropic.Step.zero q4
     let q9 := Q 5
     have q11 := fun (q8 : Tropic.Good q4 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q4 true true q9) (Tropic.Op.ltNot q4 q6 q9) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q9 true q8)
     have q12 := Tropic.Step.cmp_link q4 (Scale.v pebble) q9 q5 (@And.right _ _ (@QS_cmp _)) q11
     have q14 := fun (q1 : ¬Scale.Tiny pebble 0) => have q7 := (fun (q2 : ¬Tropic.Cmp q4 (Scale.v pebble) q5 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q2) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q7) q12 rfl :)
     exact Classical.byContradiction q14)
  le_trans a b c h k := by
    have t : loss a c ≤ loss a b + loss b c := by
      unfold loss; (suffices q0 : ∀ (i : NSA.Obj.El I), Sub.leak (a.cut i) (c.cut i) ≤ Sub.leak (a.cut i) (b.cut i) + Sub.leak (b.cut i) (c.cut i) from (by
                       set_option backward.isDefEq.respectTransparency false in
                       rename_i qi1 qi2
                       have q7 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q4 := (Plot.app (@Sub.legal_leak G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q5 := (Plot.app q4
                         (Plot.app (@legal G κ C V I m a q1) q3) :); (Plot.app q5 (Plot.app (@legal G κ C V I m c q1) q3) :)
                       let q8 : (Space.{1}) := Space.witness (internalSpace Dyn)
                       have q9 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.leak (a.cut i) (c.cut i)) q7
                       have q10 := @instHFiniteOfTestable _ qi1
                       let q11 := HDist.measure (HDist.unif I)
                       have q12 := @HMeasure.slim_of_testable _ q11 qi1
                       have q13 := @instModMassMeasure I G (HDist.unif I)
                       have q14 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => Sub.leak (a.cut i) (c.cut i)) q9
                       have q21 := fun (q15 : Probe) (q16 : NSA.Obj.El q15.obj → NSA.Obj.El I) (q17 : Plot q16) => have q18 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q15 :); have q19 := (Plot.app (Plot.app
                         (@Sub.legal_leak G κ C q15) q18) (Plot.app (@legal G κ C V I m a q15) q17) :); (Plot.app q19 (Plot.app (@legal G κ C V I m b q15) q17) :)
                       have q22 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.leak (a.cut i) (b.cut i)) q21
                       have q23 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => Sub.leak (a.cut i) (b.cut i)) q22
                       have q30 := fun (q24 : Probe) (q25 : NSA.Obj.El q24.obj → NSA.Obj.El I) (q26 : Plot q25) => have q27 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q24 :); have q28 := (Plot.app (Plot.app
                         (@Sub.legal_leak G κ C q24) q27) (Plot.app (@legal G κ C V I m b q24) q26) :); (Plot.app q28 (Plot.app (@legal G κ C V I m c q24) q26) :)
                       have q31 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.leak (b.cut i) (c.cut i)) q30
                       have q32 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => Sub.leak (b.cut i) (c.cut i)) q31
                       have q33 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q12 q13 _ (@instSupportSupp I q11)
                       have q34 := @Scale.instIsStrictOrderedRingR G
                       exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q14 (Sums.add _ q23 q32) True.intro q0)); intro; exact Sub.leak_triangle ..
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
     let q4 := Scale.R.val (loss b c)
     let q6 := Scale.R.val (loss a c)
     let q7 := q4 / Scale.R.val m
     let q8 := Tropic.Step.one q3
     let q9 := Tropic.Op.inv q3 (Scale.R.val m)
     let q10 := q6 / Scale.R.val m
     let q11 := Scale.R.val (loss a b)
     let q12 := q11 + q4
     let q13 := Tropic.Op.sub q3 q6 q12
     let q14 := q11 / Scale.R.val m
     let q15 : (Tropic.Basis q3) := { base := 13, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q8) (Tropic.fork q3 2 (fun h => q6) (Tropic.fork q3 3 (fun h => q9) fun h => q10))) (Tropic.fork q3 6
       (Tropic.fork q3 5 (fun h => q4) fun h => q11) (Tropic.fork q3 7 (fun h => q12) (Tropic.fork q3 8 (fun h => q13) fun h => q14))) }
     have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q15 6 q11 13 rfl rfl) _ _ (Tropic.spot_intro q3 q15 5 q4 13 rfl rfl) _ _ (Tropic.spot_intro q3 q15 7 q12 13 rfl rfl) (@Eq.refl (Hy ℝ) q12)
     have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q15 8 q13 13 rfl rfl) _ _ (Tropic.spot_intro q3 q15 7 q12 13 rfl rfl) _ _ (Tropic.spot_intro q3 q15 2 q6 13 rfl rfl) (Tropic.Op.subRow q3 q6 q12)
     have q18 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
     let q22 := Scale.v pebble
     let q25 := Q 5
     have q27 := fun (q24 : Tropic.Good q3 false false q25) => @Iff.mp (0 < q25) (¬Tropic.Good q3 true true q25) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q25) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q3 q25 true q24)
     have q28 := Tropic.Step.cmp_link q3 q22 q25 q8 (@And.right _ _ (@QS_cmp _)) q27
     let q32 := Tropic.Step.two q3
     have q46 := @Iff.mp _ (¬Tropic.Cmp q3 q22 q8 q14) (@Iff.refl _) h
     have q47 := Tropic.checked q3 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9))))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 13 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) 13 rfl rfl
     have q53 := @Iff.mp (q6 ≤ Scale.R.val (loss a b + loss b c)) (Tropic.Good q3 true true q13) (Tropic.Op.leSub q3 q6 q12) (@Iff.mp _ _ (@RTrop.le G _ _) t)
     have q54 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q3 q15 8 q13 13 rfl rfl) q53
     have q57 := @Iff.mp _ (Tropic.Good q3 true false q6) (@RTrop.le G 0 (loss a c)) (@nn G κ C V _ qi1 qi2 m a c)
     have q68 := @Iff.mp _ (¬Tropic.Cmp q3 q22 q8 q7) (@Iff.refl _) k
     have q69 := Tropic.checked q3 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) 13 rfl rfl
     have q71 := fun (q1 : ¬Small pebble m (loss a c)) => have q23 := (fun (q21 : ¬Tropic.Cmp q3 q22 q8 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q21) :); have q31 := (fun (q20 : Tropic.Good q3 false false q6) =>
       have q29 := (Tropic.Step.prod_left q3 q6 q9 q10 (Tropic.Op.divRow q3 q6 (Scale.R.val m)) q20 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) q28 q29 :) :); have q37 := (fun (q34 : Tropic.Good q3 false false q9) =>
       have q35 := (Tropic.Step.prod_right _ q6 _ q10 (Tropic.Op.divRow q3 q6 (Scale.R.val m)) q34 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) q28 q35 :) :); have q39 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q3 q15 1 q8 13 rfl rfl) _ _ (Tropic.spot_intro q3 q15 4 q10 13 rfl rfl) (Classical.byContradiction q23) q28 (Tropic.Mag.rootMark q3 q22) :); have q40 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q23) q28 :); have q41 := (Tropic.Mag.ofMul q3 q15 q6 (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q3 q15 2 q6 13 rfl rfl) q9 (Tropic.Pack.spot (Nat.pow 13 3))
       (Tropic.spot_intro q3 q15 3 q9 13 rfl rfl) q10 (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.spot_intro q3 q15 4 q10 13 rfl rfl) (Tropic.Op.divRow q3 q6 (Scale.R.val m)) q40 :); have q42 := (Tropic.Mag.ofUnit q3 q15 q22 (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) q41 :); have q49 := (fun (q19 : Tropic.Promo q3 true q6 q11) =>
       have q33 := (Tropic.Step.cmp_link _ q32 _ _ (Tropic.Step.promo_cmp _ _ _ _ q19) q31 :); have q38 := (Tropic.Step.prod_nz _ q11 _ q14 (Tropic.Op.divRow q3 q11 (Scale.R.val m)) q33 q37 :); have q43 := (Tropic.Mag.weak _ _ _ q32 _ _
       (Tropic.spot_intro q3 q15 2 q6 13 rfl rfl) _ _ (Tropic.spot_intro q3 q15 6 q11 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q19) q31 (Tropic.Mag.twoMark q3 q22) :); have q44 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 q15 q22 _
       (@Tropic.Mag.negUnit q3 q15 _ (@Tropic.Mag.ofMul q3 q15 q11 _ (Tropic.spot_intro q3 q15 6 q11 13 rfl rfl) q9 _ (Tropic.spot_intro q3 q15 3 q9 13 rfl rfl) q14 _ (Tropic.spot_intro q3 q15 9 q14 13 rfl rfl) (Tropic.Op.divRow q3 q11
       (Scale.R.val m)) q38))) _ q43 :); have q45 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q42 _ q39) _ q44 :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q15 9 q14 13 rfl rfl) _ _
       (Tropic.spot_intro q3 q15 1 q8 13 rfl rfl) q46 q38 _ q45 q47 :); (Tropic.Mag.finish _ _ q48 :) :); have q50 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q15 6 q11 13 rfl rfl) q49 :);
       have q51 := (Tropic.Lin.plus _ _ _ _ _ q18 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) q50 :); have q60 := (fun (q56 : Tropic.Good q3 true true q6) => have q58 := (Tropic.Step.prod_left q3 q6 q9 q10 (Tropic.Op.divRow q3 q6
       (Scale.R.val m)) (Tropic.Step.sign_zero _ _ q57 q56) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) q28 q58 :) :); have q62 := (fun (q5 : ¬Tropic.Promo q3 true q6 q4) =>
       have q52 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q15 5 q4 13 rfl rfl) q5 :); have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q52 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 8))) q54 :); (Tropic.Lin.finish q3 q15 true q6 true (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q3 _ 2 q6 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.spot (Nat.pow 13 7)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 8))))) (Tropic.Lin.plus _ _ _ _ _ q51 _ q55) 0 (@Tropic.checked q3 q15 _ 13 rfl rfl) q60 :) :); have q63 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q62) :); have q64 := (Tropic.Step.prod_nz q3 q4 q9 q7
       (Tropic.Op.divRow q3 q4 (Scale.R.val m)) (Tropic.Step.cmp_link _ q32 _ _ q63 q31) q37 :); have q65 := (Tropic.Mag.ofUnit _ _ q22 _ (@Tropic.Mag.negUnit q3 q15 _ (@Tropic.Mag.ofMul q3 q15 q4 _
       (Tropic.spot_intro q3 q15 5 q4 13 rfl rfl) q9 _ (Tropic.spot_intro q3 q15 3 q9 13 rfl rfl) q7 _ (@Tropic.spot_intro q3 q15 0 q7 13 rfl rfl) (Tropic.Op.divRow q3 q4 (Scale.R.val m)) q64)) :); have q66 := (Tropic.Mag.weak _ _ _ q32 _ _
       (Tropic.spot_intro q3 q15 2 q6 13 rfl rfl) _ _ (Tropic.spot_intro q3 q15 5 q4 13 rfl rfl) q63 q31 (Tropic.Mag.twoMark q3 q22) :); have q67 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q42 _ q39) _
       (Tropic.Mag.plus _ _ _ _ q65 _ q66) :); have q70 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q15 0 q7 13 rfl rfl) _ _ (Tropic.spot_intro q3 q15 1 q8 13 rfl rfl) q68 q64 _ q67 q69 :); (Tropic.Mag.finish _ _ q70 :)
     exact Classical.byContradiction q71)

theorem mono (a b : F) (h : ∀ i, a.cut i ≤ b.cut i) : a ≤ b := by
  have v : loss a b = 0 := by
    unfold loss; (suffices q0 : ∀ (i : NSA.Obj.El I), Sub.leak (a.cut i) (b.cut i) = 0 from (by
                     set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1 qi2
                     have q7 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q4 := (Plot.app (@Sub.legal_leak G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q5 := (Plot.app q4
                       (Plot.app (@legal G κ C V I m a q1) q3) :); (Plot.app q5 (Plot.app (@legal G κ C V I m b q1) q3) :)
                     have q8 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.leak
                       (a.cut i) (b.cut i)) q7
                     have q9 := @instHFiniteOfTestable _ qi1
                     have q10 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif I)) qi1
                     have q11 := @instModMassMeasure I G (HDist.unif I)
                     have q12 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval (HDist.measure (HDist.unif I))) (fun i => Sub.leak (a.cut i) (b.cut i)) q8
                     have q13 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q10) 0 rfl
                     have q14 := @instSupportSupp I (HDist.measure (HDist.unif I))
                     have q15 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q10 q11 _ q14
                     have q16 := @Scale.instIsStrictOrderedRingR G
                     exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ q12 q13 True.intro q0)); intro i; simpa using h i
  change Small pebble m (loss a b); rw [v,Small,zero_div]; simp; (set_option backward.isDefEq.respectTransparency false in
                                                                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                  let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                  let q5 := Tropic.Step.one q4
                                                                  let q6 := Tropic.Step.zero q4
                                                                  let q9 := Q 5
                                                                  have q11 := fun (q8 : Tropic.Good q4 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q4 true true q9) (Tropic.Op.ltNot q4 q6 q9) (@And.left _ _ (@Q_large _))
                                                                    (Tropic.Step.of_zero q4 q9 true q8)
                                                                  have q12 := Tropic.Step.cmp_link q4 (Scale.v pebble) q9 q5 (@And.right _ _ (@QS_cmp _)) q11
                                                                  have q14 := fun (q1 : ¬Scale.Tiny pebble 0) => have q7 := (fun (q2 : ¬Tropic.Cmp q4 (Scale.v pebble) q5 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q2) :);
                                                                    (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q7) q12 rfl :)
                                                                  exact Classical.byContradiction q14)

def plus (a b : F) : F := ⟨_, show Legal (fun i => a.cut i ⊔ b.cut i) by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Sub.legal_sup J) (legal_auto V J)) (Plot.app (a.legal J) ‹Plot x›)) (Plot.app
  (b.legal J) ‹Plot x›)⟩
def meet (a b : F) : F := ⟨_, show Legal (fun i => a.cut i ⊓ b.cut i) by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Sub.legal_inf J) (legal_auto V J)) (Plot.app (a.legal J) ‹Plot x›)) (Plot.app
  (b.legal J) ‹Plot x›)⟩

theorem plus_mono {a b c d : F} (h : a ≤ c) (k : b ≤ d) : plus a b ≤ plus c d := by
  have t : loss (plus a b) (plus c d) ≤ loss a c + loss b d := by
    unfold loss; (suffices q0 : ∀ (i : NSA.Obj.El I), Sub.leak ((plus a b).cut i) ((plus c d).cut i) ≤ Sub.leak (a.cut i) (c.cut i) + Sub.leak (b.cut i) (d.cut i) from (by
                     set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1 qi2
                     have q7 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q4 := (Plot.app (@Sub.legal_leak G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q5 := (Plot.app q4
                       (Plot.app (@legal G κ C V I m (plus a b) q1) q3) :); (Plot.app q5 (Plot.app (@legal G κ C V I m (plus c d) q1) q3) :)
                     let q8 : (Space.{1}) := Space.witness (internalSpace Dyn)
                     have q9 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.leak ((plus a b).cut i)
                       ((plus c d).cut i)) q7
                     have q10 := @instHFiniteOfTestable _ qi1
                     let q11 := HDist.measure (HDist.unif I)
                     have q12 := @HMeasure.slim_of_testable _ q11 qi1
                     have q13 := @instModMassMeasure I G (HDist.unif I)
                     have q14 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => Sub.leak ((plus a b).cut i) ((plus c d).cut i)) q9
                     have q21 := fun (q15 : Probe) (q16 : NSA.Obj.El q15.obj → NSA.Obj.El I) (q17 : Plot q16) => have q18 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q15 :); have q19 := (Plot.app (Plot.app
                       (@Sub.legal_leak G κ C q15) q18) (Plot.app (@legal G κ C V I m a q15) q17) :); (Plot.app q19 (Plot.app (@legal G κ C V I m c q15) q17) :)
                     have q22 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.leak (a.cut i) (c.cut i)) q21
                     have q23 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => Sub.leak (a.cut i) (c.cut i)) q22
                     have q30 := fun (q24 : Probe) (q25 : NSA.Obj.El q24.obj → NSA.Obj.El I) (q26 : Plot q25) => have q27 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q24 :); have q28 := (Plot.app (Plot.app
                       (@Sub.legal_leak G κ C q24) q27) (Plot.app (@legal G κ C V I m b q24) q26) :); (Plot.app q28 (Plot.app (@legal G κ C V I m d q24) q26) :)
                     have q31 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.leak (b.cut i) (d.cut i)) q30
                     have q32 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => Sub.leak (b.cut i) (d.cut i)) q31
                     have q33 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q12 q13 _ (@instSupportSupp I q11)
                     have q34 := @Scale.instIsStrictOrderedRingR G
                     exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q14 (Sums.add _ q23 q32) True.intro q0)); intro; exact Sub.leak_sup_le ..
  change Small pebble m (loss _ _)
  change Small pebble m (loss _ _) at h k
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := loss (plus a b) (plus c d)
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Scale.R.val (loss b d)
   let q7 := Scale.R.val q2
   let q8 := q5 / Scale.R.val m
   let q9 := Tropic.Step.one q4
   let q10 := Tropic.Op.inv q4 (Scale.R.val m)
   let q11 := q7 / Scale.R.val m
   let q12 := Scale.R.val (loss a c)
   let q13 := q12 + q5
   let q14 := Tropic.Op.sub q4 q7 q13
   let q15 := q12 / Scale.R.val m
   let q16 : (Tropic.Basis q4) := { base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q8) fun h => q9) (Tropic.fork q4 2 (fun h => q7) (Tropic.fork q4 3 (fun h => q10) fun h => q11))) (Tropic.fork q4 6
     (Tropic.fork q4 5 (fun h => q5) fun h => q12) (Tropic.fork q4 7 (fun h => q13) (Tropic.fork q4 8 (fun h => q14) fun h => q15))) }
   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q16 6 q12 13 rfl rfl) _ _ (Tropic.spot_intro q4 q16 5 q5 13 rfl rfl) _ _ (Tropic.spot_intro q4 q16 7 q13 13 rfl rfl) (@Eq.refl (Hy ℝ) q13)
   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q16 8 q14 13 rfl rfl) _ _ (Tropic.spot_intro q4 q16 7 q13 13 rfl rfl) _ _ (Tropic.spot_intro q4 q16 2 q7 13 rfl rfl) (Tropic.Op.subRow q4 q7 q13)
   have q19 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q18)
   let q23 := Scale.v pebble
   let q26 := Q 5
   have q28 := fun (q25 : Tropic.Good q4 false false q26) => @Iff.mp (0 < q26) (¬Tropic.Good q4 true true q26) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q26) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q26 true q25)
   have q29 := Tropic.Step.cmp_link q4 q23 q26 q9 (@And.right _ _ (@QS_cmp _)) q28
   let q33 := Tropic.Step.two q4
   have q47 := @Iff.mp _ (¬Tropic.Cmp q4 q23 q9 q15) (@Iff.refl _) h
   have q48 := Tropic.checked q4 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9))))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 13 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) 13 rfl rfl
   have q54 := @Iff.mp (q7 ≤ Scale.R.val (loss a c + loss b d)) (Tropic.Good q4 true true q14) (Tropic.Op.leSub q4 q7 q13) (@Iff.mp _ _ (@RTrop.le G q2 _) t)
   have q55 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q4 q16 8 q14 13 rfl rfl) q54
   have q58 := @Iff.mp _ (Tropic.Good q4 true false q7) (@RTrop.le G 0 q2) (@nn G κ C V _ qi1 qi2 m (plus a b) (plus c d))
   have q69 := @Iff.mp _ (¬Tropic.Cmp q4 q23 q9 q8) (@Iff.refl _) k
   have q70 := Tropic.checked q4 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) 13 rfl rfl
   have q72 := fun (q1 : ¬Small pebble m q2) => have q24 := (fun (q22 : ¬Tropic.Cmp q4 q23 q9 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q22) :); have q32 := (fun (q21 : Tropic.Good q4 false false q7) =>
     have q30 := (Tropic.Step.prod_left q4 q7 q10 q11 (Tropic.Op.divRow q4 q7 (Scale.R.val m)) q21 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q29 q30 :) :); have q38 := (fun (q35 : Tropic.Good q4 false false q10) =>
     have q36 := (Tropic.Step.prod_right _ q7 _ q11 (Tropic.Op.divRow q4 q7 (Scale.R.val m)) q35 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q29 q36 :) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q16 1 q9 13 rfl rfl) _ _ (Tropic.spot_intro q4 q16 4 q11 13 rfl rfl) (Classical.byContradiction q24) q29 (Tropic.Mag.rootMark q4 q23) :); have q41 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q24) q29 :); have q42 := (Tropic.Mag.ofMul q4 q16 q7 (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q4 q16 2 q7 13 rfl rfl) q10 (Tropic.Pack.spot (Nat.pow 13 3))
     (Tropic.spot_intro q4 q16 3 q10 13 rfl rfl) q11 (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.spot_intro q4 q16 4 q11 13 rfl rfl) (Tropic.Op.divRow q4 q7 (Scale.R.val m)) q41 :); have q43 := (Tropic.Mag.ofUnit q4 q16 q23 (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) q42 :); have q50 := (fun (q20 : Tropic.Promo q4 true q7 q12) =>
     have q34 := (Tropic.Step.cmp_link _ q33 _ _ (Tropic.Step.promo_cmp _ _ _ _ q20) q32 :); have q39 := (Tropic.Step.prod_nz _ q12 _ q15 (Tropic.Op.divRow q4 q12 (Scale.R.val m)) q34 q38 :); have q44 := (Tropic.Mag.weak _ _ _ q33 _ _
     (Tropic.spot_intro q4 q16 2 q7 13 rfl rfl) _ _ (Tropic.spot_intro q4 q16 6 q12 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q20) q32 (Tropic.Mag.twoMark q4 q23) :); have q45 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q16 q23 _
     (@Tropic.Mag.negUnit q4 q16 _ (@Tropic.Mag.ofMul q4 q16 q12 _ (Tropic.spot_intro q4 q16 6 q12 13 rfl rfl) q10 _ (Tropic.spot_intro q4 q16 3 q10 13 rfl rfl) q15 _ (Tropic.spot_intro q4 q16 9 q15 13 rfl rfl) (Tropic.Op.divRow q4 q12
     (Scale.R.val m)) q39))) _ q44 :); have q46 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q43 _ q40) _ q45 :); have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 9 q15 13 rfl rfl) _ _
     (Tropic.spot_intro q4 q16 1 q9 13 rfl rfl) q47 q39 _ q46 q48 :); (Tropic.Mag.finish _ _ q49 :) :); have q51 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q16 6 q12 13 rfl rfl) q50 :);
     have q52 := (Tropic.Lin.plus _ _ _ _ _ q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) q51 :); have q61 := (fun (q57 : Tropic.Good q4 true true q7) => have q59 := (Tropic.Step.prod_left q4 q7 q10 q11 (Tropic.Op.divRow q4 q7
     (Scale.R.val m)) (Tropic.Step.sign_zero _ _ q58 q57) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q29 q59 :) :); have q63 := (fun (q6 : ¬Tropic.Promo q4 true q7 q5) => have q53 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q4 q16 5 q5 13 rfl rfl) q6 :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q53 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) q55 :);
     (Tropic.Lin.finish q4 q16 true q7 true (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q4 _ 2 q7 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8)))))
     (Tropic.Lin.plus _ _ _ _ _ q52 _ q56) 0 (@Tropic.checked q4 q16 _ 13 rfl rfl) q61 :) :); have q64 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q63) :); have q65 := (Tropic.Step.prod_nz q4 q5 q10 q8
     (Tropic.Op.divRow q4 q5 (Scale.R.val m)) (Tropic.Step.cmp_link _ q33 _ _ q64 q32) q38 :); have q66 := (Tropic.Mag.ofUnit _ _ q23 _ (@Tropic.Mag.negUnit q4 q16 _ (@Tropic.Mag.ofMul q4 q16 q5 _
     (Tropic.spot_intro q4 q16 5 q5 13 rfl rfl) q10 _ (Tropic.spot_intro q4 q16 3 q10 13 rfl rfl) q8 _ (@Tropic.spot_intro q4 q16 0 q8 13 rfl rfl) (Tropic.Op.divRow q4 q5 (Scale.R.val m)) q65)) :); have q67 := (Tropic.Mag.weak _ _ _ q33 _ _
     (Tropic.spot_intro q4 q16 2 q7 13 rfl rfl) _ _ (Tropic.spot_intro q4 q16 5 q5 13 rfl rfl) q64 q32 (Tropic.Mag.twoMark q4 q23) :); have q68 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q43 _ q40) _
     (Tropic.Mag.plus _ _ _ _ q66 _ q67) :); have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 0 q8 13 rfl rfl) _ _ (Tropic.spot_intro q4 q16 1 q9 13 rfl rfl) q69 q65 _ q68 q70 :); (Tropic.Mag.finish _ _ q71 :)
   exact Classical.byContradiction q72)

theorem meet_mono {a b c d : F} (h : a ≤ c) (k : b ≤ d) : meet a b ≤ meet c d := by
  have t : loss (meet a b) (meet c d) ≤ loss a c + loss b d := by
    unfold loss; (suffices q0 : ∀ (i : NSA.Obj.El I), Sub.leak ((meet a b).cut i) ((meet c d).cut i) ≤ Sub.leak (a.cut i) (c.cut i) + Sub.leak (b.cut i) (d.cut i) from (by
                     set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1 qi2
                     have q7 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q4 := (Plot.app (@Sub.legal_leak G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q5 := (Plot.app q4
                       (Plot.app (@legal G κ C V I m (meet a b) q1) q3) :); (Plot.app q5 (Plot.app (@legal G κ C V I m (meet c d) q1) q3) :)
                     let q8 : (Space.{1}) := Space.witness (internalSpace Dyn)
                     have q9 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.leak ((meet a b).cut i)
                       ((meet c d).cut i)) q7
                     have q10 := @instHFiniteOfTestable _ qi1
                     let q11 := HDist.measure (HDist.unif I)
                     have q12 := @HMeasure.slim_of_testable _ q11 qi1
                     have q13 := @instModMassMeasure I G (HDist.unif I)
                     have q14 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => Sub.leak ((meet a b).cut i) ((meet c d).cut i)) q9
                     have q21 := fun (q15 : Probe) (q16 : NSA.Obj.El q15.obj → NSA.Obj.El I) (q17 : Plot q16) => have q18 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q15 :); have q19 := (Plot.app (Plot.app
                       (@Sub.legal_leak G κ C q15) q18) (Plot.app (@legal G κ C V I m a q15) q17) :); (Plot.app q19 (Plot.app (@legal G κ C V I m c q15) q17) :)
                     have q22 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.leak (a.cut i) (c.cut i)) q21
                     have q23 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => Sub.leak (a.cut i) (c.cut i)) q22
                     have q30 := fun (q24 : Probe) (q25 : NSA.Obj.El q24.obj → NSA.Obj.El I) (q26 : Plot q25) => have q27 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q24 :); have q28 := (Plot.app (Plot.app
                       (@Sub.legal_leak G κ C q24) q27) (Plot.app (@legal G κ C V I m b q24) q26) :); (Plot.app q28 (Plot.app (@legal G κ C V I m d q24) q26) :)
                     have q31 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.leak (b.cut i) (d.cut i)) q30
                     have q32 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => Sub.leak (b.cut i) (d.cut i)) q31
                     have q33 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q12 q13 _ (@instSupportSupp I q11)
                     have q34 := @Scale.instIsStrictOrderedRingR G
                     exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q14 (Sums.add _ q23 q32) True.intro q0)); intro; exact Sub.leak_inf_le ..
  change Small pebble m (loss _ _)
  change Small pebble m (loss _ _) at h k
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := loss (meet a b) (meet c d)
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Scale.R.val (loss b d)
   let q7 := Scale.R.val q2
   let q8 := q5 / Scale.R.val m
   let q9 := Tropic.Step.one q4
   let q10 := Tropic.Op.inv q4 (Scale.R.val m)
   let q11 := q7 / Scale.R.val m
   let q12 := Scale.R.val (loss a c)
   let q13 := q12 + q5
   let q14 := Tropic.Op.sub q4 q7 q13
   let q15 := q12 / Scale.R.val m
   let q16 : (Tropic.Basis q4) := { base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q8) fun h => q9) (Tropic.fork q4 2 (fun h => q7) (Tropic.fork q4 3 (fun h => q10) fun h => q11))) (Tropic.fork q4 6
     (Tropic.fork q4 5 (fun h => q5) fun h => q12) (Tropic.fork q4 7 (fun h => q13) (Tropic.fork q4 8 (fun h => q14) fun h => q15))) }
   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q16 6 q12 13 rfl rfl) _ _ (Tropic.spot_intro q4 q16 5 q5 13 rfl rfl) _ _ (Tropic.spot_intro q4 q16 7 q13 13 rfl rfl) (@Eq.refl (Hy ℝ) q13)
   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q16 8 q14 13 rfl rfl) _ _ (Tropic.spot_intro q4 q16 7 q13 13 rfl rfl) _ _ (Tropic.spot_intro q4 q16 2 q7 13 rfl rfl) (Tropic.Op.subRow q4 q7 q13)
   have q19 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q18)
   let q23 := Scale.v pebble
   let q26 := Q 5
   have q28 := fun (q25 : Tropic.Good q4 false false q26) => @Iff.mp (0 < q26) (¬Tropic.Good q4 true true q26) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q26) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q26 true q25)
   have q29 := Tropic.Step.cmp_link q4 q23 q26 q9 (@And.right _ _ (@QS_cmp _)) q28
   let q33 := Tropic.Step.two q4
   have q47 := @Iff.mp _ (¬Tropic.Cmp q4 q23 q9 q15) (@Iff.refl _) h
   have q48 := Tropic.checked q4 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9))))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 13 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) 13 rfl rfl
   have q54 := @Iff.mp (q7 ≤ Scale.R.val (loss a c + loss b d)) (Tropic.Good q4 true true q14) (Tropic.Op.leSub q4 q7 q13) (@Iff.mp _ _ (@RTrop.le G q2 _) t)
   have q55 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q4 q16 8 q14 13 rfl rfl) q54
   have q58 := @Iff.mp _ (Tropic.Good q4 true false q7) (@RTrop.le G 0 q2) (@nn G κ C V _ qi1 qi2 m (meet a b) (meet c d))
   have q69 := @Iff.mp _ (¬Tropic.Cmp q4 q23 q9 q8) (@Iff.refl _) k
   have q70 := Tropic.checked q4 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) 13 rfl rfl
   have q72 := fun (q1 : ¬Small pebble m q2) => have q24 := (fun (q22 : ¬Tropic.Cmp q4 q23 q9 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q22) :); have q32 := (fun (q21 : Tropic.Good q4 false false q7) =>
     have q30 := (Tropic.Step.prod_left q4 q7 q10 q11 (Tropic.Op.divRow q4 q7 (Scale.R.val m)) q21 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q29 q30 :) :); have q38 := (fun (q35 : Tropic.Good q4 false false q10) =>
     have q36 := (Tropic.Step.prod_right _ q7 _ q11 (Tropic.Op.divRow q4 q7 (Scale.R.val m)) q35 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q29 q36 :) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q16 1 q9 13 rfl rfl) _ _ (Tropic.spot_intro q4 q16 4 q11 13 rfl rfl) (Classical.byContradiction q24) q29 (Tropic.Mag.rootMark q4 q23) :); have q41 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q24) q29 :); have q42 := (Tropic.Mag.ofMul q4 q16 q7 (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q4 q16 2 q7 13 rfl rfl) q10 (Tropic.Pack.spot (Nat.pow 13 3))
     (Tropic.spot_intro q4 q16 3 q10 13 rfl rfl) q11 (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.spot_intro q4 q16 4 q11 13 rfl rfl) (Tropic.Op.divRow q4 q7 (Scale.R.val m)) q41 :); have q43 := (Tropic.Mag.ofUnit q4 q16 q23 (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) q42 :); have q50 := (fun (q20 : Tropic.Promo q4 true q7 q12) =>
     have q34 := (Tropic.Step.cmp_link _ q33 _ _ (Tropic.Step.promo_cmp _ _ _ _ q20) q32 :); have q39 := (Tropic.Step.prod_nz _ q12 _ q15 (Tropic.Op.divRow q4 q12 (Scale.R.val m)) q34 q38 :); have q44 := (Tropic.Mag.weak _ _ _ q33 _ _
     (Tropic.spot_intro q4 q16 2 q7 13 rfl rfl) _ _ (Tropic.spot_intro q4 q16 6 q12 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q20) q32 (Tropic.Mag.twoMark q4 q23) :); have q45 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q16 q23 _
     (@Tropic.Mag.negUnit q4 q16 _ (@Tropic.Mag.ofMul q4 q16 q12 _ (Tropic.spot_intro q4 q16 6 q12 13 rfl rfl) q10 _ (Tropic.spot_intro q4 q16 3 q10 13 rfl rfl) q15 _ (Tropic.spot_intro q4 q16 9 q15 13 rfl rfl) (Tropic.Op.divRow q4 q12
     (Scale.R.val m)) q39))) _ q44 :); have q46 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q43 _ q40) _ q45 :); have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 9 q15 13 rfl rfl) _ _
     (Tropic.spot_intro q4 q16 1 q9 13 rfl rfl) q47 q39 _ q46 q48 :); (Tropic.Mag.finish _ _ q49 :) :); have q51 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q16 6 q12 13 rfl rfl) q50 :);
     have q52 := (Tropic.Lin.plus _ _ _ _ _ q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) q51 :); have q61 := (fun (q57 : Tropic.Good q4 true true q7) => have q59 := (Tropic.Step.prod_left q4 q7 q10 q11 (Tropic.Op.divRow q4 q7
     (Scale.R.val m)) (Tropic.Step.sign_zero _ _ q58 q57) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q29 q59 :) :); have q63 := (fun (q6 : ¬Tropic.Promo q4 true q7 q5) => have q53 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q4 q16 5 q5 13 rfl rfl) q6 :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q53 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) q55 :);
     (Tropic.Lin.finish q4 q16 true q7 true (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q4 _ 2 q7 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8)))))
     (Tropic.Lin.plus _ _ _ _ _ q52 _ q56) 0 (@Tropic.checked q4 q16 _ 13 rfl rfl) q61 :) :); have q64 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q63) :); have q65 := (Tropic.Step.prod_nz q4 q5 q10 q8
     (Tropic.Op.divRow q4 q5 (Scale.R.val m)) (Tropic.Step.cmp_link _ q33 _ _ q64 q32) q38 :); have q66 := (Tropic.Mag.ofUnit _ _ q23 _ (@Tropic.Mag.negUnit q4 q16 _ (@Tropic.Mag.ofMul q4 q16 q5 _
     (Tropic.spot_intro q4 q16 5 q5 13 rfl rfl) q10 _ (Tropic.spot_intro q4 q16 3 q10 13 rfl rfl) q8 _ (@Tropic.spot_intro q4 q16 0 q8 13 rfl rfl) (Tropic.Op.divRow q4 q5 (Scale.R.val m)) q65)) :); have q67 := (Tropic.Mag.weak _ _ _ q33 _ _
     (Tropic.spot_intro q4 q16 2 q7 13 rfl rfl) _ _ (Tropic.spot_intro q4 q16 5 q5 13 rfl rfl) q64 q32 (Tropic.Mag.twoMark q4 q23) :); have q68 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q43 _ q40) _
     (Tropic.Mag.plus _ _ _ _ q66 _ q67) :); have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 0 q8 13 rfl rfl) _ _ (Tropic.spot_intro q4 q16 1 q9 13 rfl rfl) q69 q65 _ q68 q70 :); (Tropic.Mag.finish _ _ q71 :)
   exact Classical.byContradiction q72)
end Fish

/-- Quotient lattice: approximate incidence as exact incidence. -/
abbrev Shoal (V : C.Obj) (I : NSA.Obj.{0}) [Testable I] [Nonempty I] (m : G.R) :=
  Antisymmetrization (Fish V I m) (· ≤ ·)

variable {I : NSA.Obj.{0}} [Testable I] [Nonempty I] {m : G.R}

namespace Shoal
open Fish

local notation "F" => Fish V I m
local notation "QF" => Shoal V I m
local notation "q" => toAntisymmetrization (α := Fish V I m) (· ≤ ·)

private theorem onto (x : QF) : ∃ a, q a = x := ⟨_,toAntisymmetrization_ofAntisymmetrization _ _⟩

instance : Lattice QF where
  sup := Quotient.map₂ plus (fun _ _ h _ _ k => ⟨plus_mono h.1 k.1, plus_mono h.2 k.2⟩)
  inf := Quotient.map₂ meet (fun _ _ h _ _ k => ⟨meet_mono h.1 k.1, meet_mono h.2 k.2⟩)
  le_sup_left a b := by (obtain ⟨a,fish_a⟩ := onto a; rw [← fish_a]); (obtain ⟨b,fish_b⟩ := onto b; rw [← fish_b]); exact mono _ (plus a b) (fun _ => le_sup_left)
  le_sup_right a b := by (obtain ⟨a,fish_a⟩ := onto a; rw [← fish_a]); (obtain ⟨b,fish_b⟩ := onto b; rw [← fish_b]); exact mono _ (plus a b) (fun _ => le_sup_right)
  sup_le a b c := by
    (obtain ⟨a,fish_a⟩ := onto a; rw [← fish_a]); (obtain ⟨b,fish_b⟩ := onto b; rw [← fish_b]); (obtain ⟨c,fish_c⟩ := onto c; rw [← fish_c])
    change a ≤ c → b ≤ c → plus a b ≤ c
    exact fun h k => (plus_mono h k).trans (mono _ _ (fun _ => sup_le le_rfl le_rfl))
  inf_le_left a b := by (obtain ⟨a,fish_a⟩ := onto a; rw [← fish_a]); (obtain ⟨b,fish_b⟩ := onto b; rw [← fish_b]); exact mono (meet a b) _ (fun _ => inf_le_left)
  inf_le_right a b := by (obtain ⟨a,fish_a⟩ := onto a; rw [← fish_a]); (obtain ⟨b,fish_b⟩ := onto b; rw [← fish_b]); exact mono (meet a b) _ (fun _ => inf_le_right)
  le_inf a b c := by
    (obtain ⟨a,fish_a⟩ := onto a; rw [← fish_a]); (obtain ⟨b,fish_b⟩ := onto b; rw [← fish_b]); (obtain ⟨c,fish_c⟩ := onto c; rw [← fish_c])
    change a ≤ b → a ≤ c → a ≤ meet b c
    exact fun h k => (mono _ _ (fun _ => le_inf le_rfl le_rfl)).trans (meet_mono h k)

instance : BoundedOrder QF where
  bot := q ⟨fun _ => ⊥, by exact fun I_1 => plot_fun fun J r x a => legal_auto ⊥ J⟩
  top := q ⟨fun _ => ⊤, by exact fun I_1 => plot_fun fun J r x a => legal_auto ⊤ J⟩
  bot_le x := by (obtain ⟨x,fish_x⟩ := onto x; rw [← fish_x]); exact mono ⟨fun _ => ⊥, by exact fun I_1 => plot_fun fun J r x a => legal_auto ⊥ J⟩ x (fun _ => bot_le)
  le_top x := by (obtain ⟨x,fish_x⟩ := onto x; rw [← fish_x]); exact mono x ⟨fun _ => ⊤, by exact fun I_1 => plot_fun fun J r x a => legal_auto ⊤ J⟩ (fun _ => le_top)



theorem q_le (a b : F) : q a ≤ q b ↔ a ≤ b := Iff.rfl
theorem qs (a b : F) : q a ⊔ q b = q (plus a b) := rfl
theorem qi (a b : F) : q a ⊓ q b = q (meet a b) := rfl

instance : IsModularLattice QF := by
  constructor; intro x y z h
  rw [show x = x ⊓ z from (inf_eq_left.mpr h).symm]
  (obtain ⟨x,fish_x⟩ := onto x; rw [← fish_x]); (obtain ⟨y,fish_y⟩ := onto y; rw [← fish_y]); (obtain ⟨z,fish_z⟩ := onto z; rw [← fish_z])
  simp only [qi,qs,q_le]
  apply mono; intro i
  exact IsModularLattice.sup_inf_le_assoc_of_le (y.cut i) (show x.cut i ⊓ z.cut i ≤ _ from inf_le_right)

theorem fano (h : Two V) (x y z d : QF) : Fano x y z d := by
  (obtain ⟨x,fish_x⟩ := onto x; rw [← fish_x]); (obtain ⟨y,fish_y⟩ := onto y; rw [← fish_y]); (obtain ⟨z,fish_z⟩ := onto z; rw [← fish_z]); (obtain ⟨d,fish_d⟩ := onto d; rw [← fish_d])
  simp only [Fano,qi,qs,q_le]
  apply mono; intro i; exact h.fano (x.cut i) (y.cut i) (z.cut i) (d.cut i)

theorem dual (h : Two V) (x y z d : QF) : Fano (L:=OrderDual QF) x y z d := by
  change (x ⊓ y ⊔ z ⊓ d) ⊓ (x ⊓ z ⊔ d ⊓ y) ⊓ (x ⊓ d ⊔ y ⊓ z) ≤ x ⊔ y ⊓ z ⊓ d
  (obtain ⟨x,fish_x⟩ := onto x; rw [← fish_x]); (obtain ⟨y,fish_y⟩ := onto y; rw [← fish_y]); (obtain ⟨z,fish_z⟩ := onto z; rw [← fish_z]); (obtain ⟨d,fish_d⟩ := onto d; rw [← fish_d])
  simp only [qi,qs,q_le]
  apply mono; intro i; exact h.dual (x.cut i) (y.cut i) (z.cut i) (d.cut i)

def emit (m : G.R) (a : I → V.Sub) (la : Legal a) : Shoal V I m :=
  toAntisymmetrization (· ≤ ·) ⟨a,la⟩

variable {a b : I → V.Sub} {la : Legal a} {lb : Legal b}
theorem pair_le :
    emit m a la ≤ emit m b lb ↔ Small pebble m (ravg fun i => (a i).leak (b i)) := Iff.rfl

theorem emit_mono (h : ∀ i, a i ≤ b i) : emit m a la ≤ emit m b lb :=
  mono ⟨a,la⟩ ⟨b,lb⟩ h

theorem emit_sup : emit m a la ⊔ emit m b lb = emit (la := by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Sub.legal_sup J) (legal_auto V J)) (Plot.app (la J) ‹Plot x›)) (Plot.app (lb J) ‹Plot x›)) m (fun i =>
  a i ⊔ b i) := rfl
theorem emit_inf : emit m a la ⊓ emit m b lb = emit (la := by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Sub.legal_inf J) (legal_auto V J)) (Plot.app (la J) ‹Plot x›)) (Plot.app (lb J) ‹Plot x›)) m (fun i =>
  a i ⊓ b i) := rfl

theorem bot : (⊥ : QF) = emit (la := by exact fun I_1 => plot_fun fun J r x a => legal_auto ⊥ J) m (fun _ => ⊥) := rfl
theorem top : (⊤ : QF) = emit (la := by exact fun I_1 => plot_fun fun J r x a => legal_auto ⊤ J) m (fun _ => ⊤) := rfl


instance : IsModularLattice (QF × OrderDual QF) :=
  ⟨fun y _ h => ⟨IsModularLattice.sup_inf_le_assoc_of_le y.1 h.1,
    IsModularLattice.sup_inf_le_assoc_of_le y.2 h.2⟩⟩
