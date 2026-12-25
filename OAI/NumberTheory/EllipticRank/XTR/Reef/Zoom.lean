-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Winner

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

namespace Winner
variable {f : File} (w : Winner V f)

def zoom : Cube V := fun S x => (w.Z S x).scale w.gain w.mg

theorem legal_zoom : Legal w.zoom := by have l : Legal w.Z := w.raw.legal; unfold zoom; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_scale J_1) (legal_auto V J_1))
                                          (Plot.app (Plot.app (l J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (legal_auto (gain w) J_1)) (plot_proof fun i => mg w)


theorem zoom_ex (S) (n) :
    ex (w.zoom S) (w.zoom ∅) (w.ampR * G.res (radius w.r n)) = w.ampR^2 * echo w.Z w.r S n := by
  have l : Legal w.Z := w.raw.legal
  unfold zoom echo ex; (suffices q0 : ∀ (i : NSA.Obj.El Vertex), Flag.excess ((fun x => Flag.scale (w.Z S x) (gain w) (mg w)) i) ((fun x => Flag.scale (w.Z ∅ x) (gain w) (mg w)) i) (ampR w * Scale.res G
                          (radius w.r n)) = ampR w ^ 2 * Flag.excess (w.Z S i) (w.Z ∅ i) (Scale.res G (radius w.r n)) from (by
                           set_option backward.isDefEq.respectTransparency false in
                           have q13 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El Vertex) (q3 : Plot q2) => have q4 := (Plot.app (@Flag.legal_excess G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :);
                             have q5 := (Plot.app (@Flag.legal_scale G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q6 := (Plot.app (l q1) (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) S q1) :);
                             have q7 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) (gain w) q1 :); have q9 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q5 (Plot.app q6 q3)) q7) (fun (q8 : NSA.Obj.El q1.obj) => @mg G κ C V f w)
                             (@plot_proof q1 _ (fun (q8 : NSA.Obj.El q1.obj) => @mg G κ C V f w)) :); have q10 := (Plot.app (l q1) (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) ∅ q1) :); have q11 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
                             (Plot.app q5 (Plot.app q10 q3)) q7) (fun (q8 : NSA.Obj.El q1.obj) => @mg G κ C V f w) (@plot_proof q1 _ (fun (q8 : NSA.Obj.El q1.obj) => @mg G κ C V f w)) :); have q12 := (@legal_auto _ _ _
                             (Scale.instAllLegalR G) (ampR w * Scale.res G (radius w.r n)) q1 :); (Plot.app (Plot.app (Plot.app q4 q9) q11) q12 :)
                           have q14 := @mg G κ C V f w
                           have q15 := @legal_fun (NSA.Obj.El Vertex) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn Vertex) (fun x => Scale.instLawRWitnessInternalSpaceDyn G)
                             (fun i => Flag.excess (Flag.scale (w.Z S i) (gain w) q14) (Flag.scale (w.Z ∅ i) (gain w) q14) (ampR w * Scale.res G (radius w.r n))) q13
                           have q16 := @instHFiniteProdObj _ _ (instHFiniteHFin chunks) (instHFiniteHFin height)
                           have q17 := @instHFiniteArr _ _ (instHFiniteHFin cols) (@instHFiniteFixedOfFinite _ Bool.instFinite)
                           have q18 := @instHFiniteArr _ _ q16 q17
                           have q19 := @tape_nonempty Col Row
                           let q20 := HDist.measure (HDist.unif Vertex)
                           have q21 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                           have q22 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                           have q23 := @instAirArrOfSmallRoot _ _ instSmallRootCol (@instAirOfSmallRoot _ q22)
                           have q24 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q21 q23)
                           have q25 := @HMeasure.slim_of_testable _ q20 q24
                           have q26 := @instModMassMeasure Vertex G (HDist.unif Vertex)
                           have q27 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Vertex) ravg (instSummatorRElReval q20) (fun i => Flag.excess (Flag.scale (w.Z S i) (gain w) q14) (Flag.scale (w.Z ∅ i) (gain w) q14)
                             (ampR w * Scale.res G (radius w.r n))) q15
                           have q37 := fun (q28 : Probe) (q29 : NSA.Obj.El q28.obj → NSA.Obj.El Vertex) (q30 : Plot q29) => have q31 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q28 :); have q32 := (@legal_auto _ _ _
                             (NSA.instAllLegalEl Mask) S q28 :); have q33 := (Plot.app (Plot.app (@Flag.legal_excess G κ C q28) q31) (Plot.app (Plot.app (l q28) q32) q30) :); have q34 := (@legal_auto _ _ _
                             (NSA.instAllLegalEl Mask) ∅ q28 :); have q35 := (Plot.app q33 (Plot.app (Plot.app (l q28) q34) q30) :); have q36 := (@legal_auto _ _ _ (Scale.instAllLegalR G) (Scale.res G (radius w.r n)) q28 :);
                             (Plot.app q35 q36 :)
                           have q38 := @legal_fun (NSA.Obj.El Vertex) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn Vertex) (fun x => Scale.instLawRWitnessInternalSpaceDyn G)
                             (fun i => Flag.excess (w.Z S i) (w.Z ∅ i) (Scale.res G (radius w.r n))) q37
                           have q39 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Vertex) ravg (instSummatorRElReval q20) (fun i => Flag.excess (w.Z S i) (w.Z ∅ i) (Scale.res G (radius w.r n))) q38
                           have q40 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q25 q26 _ (@instSupportSupp Vertex q20)
                           have q41 := @Scale.instIsStrictOrderedRingR G
                           exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ q27 (Sums.mul_left _ (ampR w ^ 2 :) q39) True.intro q0)); intro i
  unfold Flag.excess

  have n : 0 ≤ G.res w.gain := zero_le_one.trans w.size.1
  rw [← mul_neg]
  simp only [Flag.tail_def,Flag.finePt_scale, ampR,Arena.Pt.tail_smul _ _ _ n]
  ring

theorem zoom_win : ex (w.zoom w.S) (w.zoom ∅) 1 = w.mass := by
  have e : w.ampR * G.res w.amp = 1 := by
    unfold ampR gain
    rw [← G.res_mul (by (set_option backward.isDefEq.respectTransparency false in
                         let q2 := amp w
                         let q3 := q2⁻¹
                         have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                         let q7 := Q 510000000
                         let q8 := Tropic.Step.zero q6
                         have q10 := fun (q4 : Tropic.Good q6 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 q8 q7) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q7 true q4)
                         let q11 := Tropic.Step.one q6
                         have q12 := Tropic.Step.cmp_link q6 (Scale.v ledgerD) q7 q11 (@And.right _ _ (@QS_cmp _)) q10
                         let q13 := Tropic.Step.cost q6 (Scale.v ledgerD)
                         let q14 := Tropic.Op.sub q6 q11 q2
                         have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                         have q16 := Tropic.spot_intro q6 ({ base := 19, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q13) fun h => q11) (Tropic.fork q6 2 (fun h => Scale.v ledgerD) fun h => q3)) (Tropic.fork q6 5
                           (Tropic.fork q6 4 (fun h => q2) fun h => q14) (Tropic.fork q6 6 (fun h => 2) fun h => Tropic.Op.sub q6 2 (Scale.v ledgerD))) }) 1 q11 19 rfl rfl
                         have q17 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.ofOne _ _ _ q16)
                         have q22 := fun (q18 : Tropic.Good q6 false false q2) => have q19 := (Iff.mpr (Tropic.Step.inv_good q6 q2 q3 rfl false false) q18 :); have q20 := (Iff.mp (Tropic.Step.inv_good q6 q2 q3 rfl true true)
                           (Tropic.Step.of_zero q6 q3 true q19) :); (@Iff.mp (0 < q2) (¬Tropic.Good q6 true true q2) (Tropic.Op.ltNot q6 q8 q2) (@And.left _ _ (@And.right _ _ (@tuning G κ C V f w))) q20 :)
                         have q23 := Tropic.spot_intro q6 ({ base := 19, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q13) fun h => q11) (Tropic.fork q6 2 (fun h => Scale.v ledgerD) fun h => q3)) (Tropic.fork q6 5
                           (Tropic.fork q6 4 (fun h => q2) fun h => q14) (Tropic.fork q6 6 (fun h => 2) fun h => Tropic.Op.sub q6 2 (Scale.v ledgerD))) }) 4 q2 19 rfl rfl
                         have q24 := Tropic.spot_intro q6 ({ base := 19, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q13) fun h => q11) (Tropic.fork q6 2 (fun h => Scale.v ledgerD) fun h => q3)) (Tropic.fork q6 5
                           (Tropic.fork q6 4 (fun h => q2) fun h => q14) (Tropic.fork q6 6 (fun h => 2) fun h => Tropic.Op.sub q6 2 (Scale.v ledgerD))) }) 3 q3 19 rfl rfl
                         have q25 := Tropic.Mag.ofInv _ _ _ _ q23 _ _ q24 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q3) q22
                         have q26 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q25)
                         have q28 := And.right (@And.right _ _ (@And.right _ _ (@tuning G κ C V f w)))
                         have q30 := fun (q27 : ¬Tropic.Cmp q6 (Scale.v ledgerD) q11 q2) => @Iff.mp _ (¬¬Grow (Scale.v ledgerD) 1 q2) (Iff.refl (¬Scale.Tiny ledgerD q2)) q28 (@Iff.mpr _ _ (@Iff.refl _) q27)
                         let q32 := Tropic.Step.two q6
                         have q35 := fun (q33 : Tropic.Good q6 false false q13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q33)
                         have q43 := Tropic.spot_intro q6 ({ base := 19, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q13) fun h => q11) (Tropic.fork q6 2 (fun h => Scale.v ledgerD) fun h => q3)) (Tropic.fork q6 5
                           (Tropic.fork q6 4 (fun h => q2) fun h => q14) (Tropic.fork q6 6 (fun h => 2) fun h => Tropic.Op.sub q6 2 (Scale.v ledgerD))) }) 0 q13 19 rfl rfl
                         have q44 := Tropic.spot_intro q6 ({ base := 19, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q13) fun h => q11) (Tropic.fork q6 2 (fun h => Scale.v ledgerD) fun h => q3)) (Tropic.fork q6 5
                           (Tropic.fork q6 4 (fun h => q2) fun h => q14) (Tropic.fork q6 6 (fun h => 2) fun h => Tropic.Op.sub q6 2 (Scale.v ledgerD))) }) 2 (Scale.v ledgerD) 19 rfl rfl
                         have q47 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ q14 _ (@Tropic.spot_intro q6 _ 5 q14 19 rfl rfl) q2 _ q23 q11 _ q16 (@Tropic.Op.subRow q6 q11 q2))) 2
                         have q48 := Tropic.Lin.rzPlus _ _ _ q47 _ (@Tropic.Lin.rzPlus q6 _ _ (@Tropic.Lin.rscale q6 _ _ _ (@Tropic.spot_intro q6 _ 6 _ 19 rfl rfl) q11 _ q16 1 2 (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 _ _ _
                           (@Tropic.spot_intro q6 _ 7 _ 19 rfl rfl) _ _ q44 _ _ (@Tropic.spot_intro q6 _ 6 _ 19 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
                         have q51 := fun (q49 : ¬Tropic.Good q6 true false q3) => @Iff.mp (0 < q2) (¬Tropic.Good q6 true true q2) (Tropic.Op.ltNot q6 q8 q2) (@And.left _ _ (@And.right _ _ (@tuning G κ C V f w))) (@Iff.mp _ _
                           (Tropic.Step.inv_good q6 q2 q3 rfl true true) (@Tropic.Step.sign_cover q6 q3 q49))
                         have q52 := Iff.mp (Tropic.Step.inv_good q6 q2 q3 rfl true false) (Classical.byContradiction q51)
                         have q53 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q23 q52) 2
                         have q54 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q48) _ q53
                         have q55 := Tropic.spot_intro q6 ({ base := 19, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q13) fun h => q11) (Tropic.fork q6 2 (fun h => Scale.v ledgerD) fun h => q3)) (Tropic.fork q6 5
                           (Tropic.fork q6 4 (fun h => q2) fun h => q14) (Tropic.fork q6 6 (fun h => 2) fun h => Tropic.Op.sub q6 2 (Scale.v ledgerD))) }) 7 (Tropic.Op.sub q6 2 (Scale.v ledgerD)) 19 rfl rfl
                         have q56 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 (Scale.v ledgerD))) (Tropic.Op.leSub q6 2 (Scale.v ledgerD)) (Scale.two_le (QS 510000000))
                         have q59 := And.left (@And.right _ _ (@And.right _ _ (@tuning G κ C V f w)))
                         have q61 := fun (q58 : Tropic.Good q6 true true q14) => @Iff.mp (q2 < 1) _ (Tropic.Op.ltNot q6 q2 q11) q59 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q11 q2) q58)
                         have q63 := fun (q46 : ¬Tropic.Promo q6 true q14 (Scale.v ledgerD)) => have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q44 q46)
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q55 q56) :);
                           (Tropic.Lin.finish q6 ({ base := 19, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q13) fun h => q11) (Tropic.fork q6 2 (fun h => Scale.v ledgerD) fun h => q3)) (Tropic.fork q6 5
                              (Tropic.fork q6 4 (fun h => q2) fun h => q14) (Tropic.fork q6 6 (fun h => 2) fun h => Tropic.Op.sub q6 2 (Scale.v ledgerD))) }) true q14 true (Tropic.Pack.spot (Nat.pow 19 5))
                              (@Tropic.spot_intro q6 _ 5 q14 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5))
                              (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 6)) 1) (Tropic.Pack.swap
                              (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 19 6)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 4)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))
                              (Tropic.Lin.plus _ _ _ _ _ q54 _ q57) 1 (@Tropic.checked q6 _ _ 19 rfl rfl) q61 :)
                         have q64 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q63)
                         have q68 := fun (q65 : Tropic.Good q6 false false q14) => have q66 := (@Iff.mpr _ (Tropic.Good q6 true true q14) (Tropic.Op.leSub q6 q11 q2) (Tropic.Step.of_zero _ _ true q65) :);
                           (@Iff.mp (q2 < 1) _ (Tropic.Op.ltNot q6 q2 q11) q59 q66 :)
                         have q69 := Tropic.Mag.weak _ _ _ _ _ _ q44 _ _ q16 (@coarse G κ C V f w) (Tropic.Step.cmp_link _ q32 _ _ q64 q68) (Tropic.Mag.rootMark q6 (Scale.v G))
                         have q74 := Tropic.checked q6 ({ base := 19, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q13) fun h => q11) (Tropic.fork q6 2 (fun h => Scale.v ledgerD) fun h => q3)) (Tropic.fork q6 5
                           (Tropic.fork q6 4 (fun h => q2) fun h => q14) (Tropic.fork q6 6 (fun h => 2) fun h => Tropic.Op.sub q6 2 (Scale.v ledgerD))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))))) 19 rfl rfl
                         have q76 := fun (q1 : ¬Scale.Mod G q3) => have q42 := (fun (q31 : Tropic.Cmp q6 q32 q13 q11) => have q36 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 q13 19 rfl rfl) _ _ q16 q31 q35
                           (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q37 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.negUnit q6 _ _ (Tropic.Mag.ofOne _ _ _ q16))) _ q36 :);
                           have q38 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 q13 19 rfl rfl) _ q37 (@Tropic.checked q6 _ _ 19 rfl rfl) :); have q39 := (Tropic.Mag.weak _ _ _ _ _ _ q16 _ _ q23
                           (Classical.byContradiction q30) q12 q38 :); have q40 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q17 2) _ (Tropic.Mag.plus _ _ _ _ q26 _ q39) :);
                           have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ q24 q1 q12 _ q40 (@Tropic.checked q6 _ _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q41 :) :); have q45 := (Tropic.Mag.weak _ _ _ q32 _ _ q43 _ _ q44
                           (Tropic.Step.cost_ub _ _ q42) q35 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q70 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.negUnit q6 _ _ (Tropic.Mag.ofOne _ _ _ q16))) _
                           (Tropic.Mag.plus _ _ _ _ q45 _ q69) :); have q71 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 q13 19 rfl rfl) _ q70 (@Tropic.checked q6 _ _ 19 rfl rfl) :);
                           have q72 := (Tropic.Mag.weak _ _ _ _ _ _ q16 _ _ q23 (Classical.byContradiction q30) q12 q71 :); have q73 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q17 2) _ (Tropic.Mag.plus _ _ _ _ q26 _ q72) :);
                           have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ q24 q1 q12 _ q73 q74 :); (Tropic.Mag.finish _ _ q75 :)
                         exact Classical.byContradiction q76)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                    let q2 := amp w
                                                                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                    let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                    let q6 := Q 510000000
                                                                    let q7 := Tropic.Step.zero q5
                                                                    have q9 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q7 q6) (@And.left _ _ (@Q_large _))
                                                                      (Tropic.Step.of_zero q5 q6 true q3)
                                                                    let q10 := Tropic.Step.one q5
                                                                    have q11 := Tropic.Step.cmp_link q5 (Scale.v ledgerD) q6 q10 (@And.right _ _ (@QS_cmp _)) q9
                                                                    have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q10 q2) }) 2
                                                                      (Tropic.Op.sub q5 q10 q2) 7 rfl rfl
                                                                    have q14 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q10 q2) }) 1 q2 7 rfl rfl
                                                                    have q15 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q10 q2) }) 0 q10 7 rfl rfl
                                                                    have q16 := Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 (Tropic.Op.subRow q5 q10 q2)
                                                                    have q17 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzNeg _ _ _ q16)
                                                                    have q19 := And.left (@And.right _ _ (@And.right _ _ (@tuning G κ C V f w)))
                                                                    have q21 := fun (q18 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q10 q2)) => @Iff.mp (q2 < 1) _ (Tropic.Op.ltNot q5 q2 q10) q19 (@Iff.mpr _ _
                                                                      (@Tropic.Op.leSub q5 q10 q2) (@Tropic.Step.sign_cover q5 _ q18))
                                                                    have q22 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ q13 (Classical.byContradiction q21)
                                                                    have q24 := @Iff.mp (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 q7 q2) (@And.left _ _ (@And.right _ _ (@tuning G κ C V f w)))
                                                                    have q26 := fun (q12 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 q10) => have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
                                                                      (Tropic.Lin.ofSmall _ _ true _ true _ _ q15 q12) (Tropic.Pack.spot (Nat.pow 7 2)) q22 :);
                                                                      (Tropic.Lin.finish q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q10 q2) }) true q2 true
                                                                         (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                         (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                         (Nat.pow 7 0))) (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q23) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q24 :)
                                                                    have q29 := fun (q27 : Tropic.Good q5 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 q7 q2) (@And.left _ _ (@And.right _ _
                                                                      (@tuning G κ C V f w))) (Tropic.Step.of_zero q5 q2 true q27)
                                                                    have q30 := Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ q15 (Classical.byContradiction q26) q29 (Tropic.Mag.twoMark q5 (Scale.v G))
                                                                    have q31 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q10 q2) }) (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                                                                    have q33 := fun (q1 : ¬Scale.Mod G q2) => have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ q14 q1 q11 _ q30 q31 :); (Tropic.Mag.finish _ _ q32 :)
                                                                    exact Classical.byContradiction q33))]
    rw [inv_mul_cancel₀ w.tuning.2.1.ne']; (set_option backward.isDefEq.respectTransparency false in
                                            let q2 := Scale.res G 1
                                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                            let q5 := Scale.R.val q2
                                            let q6 := Tropic.Step.one q4
                                            let q7 := Tropic.Op.sub q4 q5 q6
                                            have q8 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q6) (Tropic.fork q4 2 (fun h => q5) fun h => 1 - q5) }) 0 q7 9 rfl rfl
                                            have q9 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q6) (Tropic.fork q4 2 (fun h => q5) fun h => 1 - q5) }) 1 q6 9 rfl rfl
                                            have q10 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q6) (Tropic.fork q4 2 (fun h => q5) fun h => 1 - q5) }) 2 q5 9 rfl rfl
                                            have q11 := Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 (Tropic.Op.subRow q4 q5 q6)
                                            have q12 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 3 _ 9 rfl rfl) q5 _ q10 q6 _ q9 (@Tropic.Op.subRow q4 q6 q5))
                                            have q13 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q11) _ q12
                                            have q19 := Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) q5 (@Scale.R.val G 1)))
                                            have q25 := Tropic.Op.impApp _ _ (@Scale.res_approx G 1) (@Scale.R.mod G 1)
                                            have q26 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q6 (1 - q5)) (Iff.refl (¬Grow (Scale.v G) 1 (1 - q5))) q25
                                            have q29 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q6) (Tropic.fork q4 2 (fun h => q5) fun h => 1 - q5) }) 3 (1 - q5) 9 rfl rfl
                                            have q30 := Tropic.checked q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q6) (Tropic.fork q4 2 (fun h => q5) fun h => 1 - q5) }) (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))))) 9 rfl rfl
                                            have q35 := fun (q1 : ¬q2 = 1) => have q17 := (fun (q15 : Tropic.Good q4 false false q7) => have q16 := (Iff.mpr (@RTrop.eq G q2 1) (@Iff.mpr _ _ (@Tropic.Op.eqSub q4 q5 q6) q15) :);
                                              (q1 q16 :) :); have q21 := (fun (q20 : @Eq (NSA.Obj.El (fixed ℝ)) q5 (@Scale.R.val G 1)) => q1 (Iff.mpr (@RTrop.eq G q2 1) q20) :); have q22 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q2 1)
                                              (Iff.mpr q19 q21) :); have q24 := (fun (q18 : ¬Tropic.Cmp q4 (Scale.v G) q6 q7) => @Iff.mp _ (@Not (@Not (@Grow (NSA.Obj.El (fixed ℝ)) _ _ (Scale.v G) 1 (@HSub.hSub (NSA.Obj.El (fixed ℝ))
                                              (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q5 (@Scale.R.val G 1))))) (@Iff.refl _) q22 (@Iff.mpr _ _ (@Iff.refl _) q18) :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _ q9 _ _ q8
                                              (Classical.byContradiction q24) (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q32 := (fun (q14 : Tropic.Cmp q4 (Tropic.Step.two q4) q7 (1 - q5)) =>
                                              have q28 := (Tropic.Mag.plus _ _ _ _ q27 _ (@Tropic.Mag.weak q4 _ _ _ q7 _ q8 _ _ (@Tropic.spot_intro q4 _ 3 _ 9 rfl rfl) q14 q17 (@Tropic.Mag.twoMark q4 _)) :);
                                              have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ q9 q26 (Tropic.Step.cmp_link _ _ _ _ q14 q17) _ q28 q30 :); (Tropic.Mag.finish _ _ q31 :) :); have q33 := (Tropic.Lin.plus _ _ _ _ _
                                              (Tropic.Lin.ofZero _ _ false q7 _ q13) (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q29 q32) :);
                                              (Tropic.Lin.finish q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q6) (Tropic.fork q4 2 (fun h => q5) fun h => 1 - q5) }) false q7 true (Tropic.Pack.spot
                                                 (Nat.pow 9 0)) (@Tropic.spot_intro _ _ 0 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
                                                 (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3))
                                                 (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))))) (Tropic.Pack.spot (Nat.pow 9 3))) q33 0 (@Tropic.checked q4 _ _ 9 rfl rfl) q17 :)
                                            exact Classical.byContradiction q35)
  rw [← e]; exact w.zoom_ex ..

theorem zoom_fee (S n) (b) (h : w.ampR * G.res (radius w.r n) ≤ b) :
    (ex (w.zoom S) (w.zoom ∅) b / w.mass).val ^ 2 ≼
      ((echo w.Z w.r S n).val / (echo w.Z w.r w.S w.n).val)^2 := by
  have l : Legal w.zoom := w.legal_zoom
  have u : ex (w.zoom S) (w.zoom ∅) b ≤ _ := ex_down (lx := by exact fun I => Plot.app (l I) (legal_auto S I)) (ly := by exact fun I => Plot.app (l I) (legal_auto ∅ I)) h
  rw [zoom_ex] at u
  have v : _ ≤ ex (w.zoom S) (w.zoom ∅) b := ex_nn (lx := by exact fun I => Plot.app (l I) (legal_auto S I)) (ly := by exact fun I => Plot.app (l I) (legal_auto ∅ I)) _
  unfold mass
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q3 := @instHFiniteProdObj _ _ (instHFiniteHFin chunks) (instHFiniteHFin height)
   have q4 := @instHFiniteArr _ _ (instHFiniteHFin cols) (@instHFiniteFixedOfFinite _ Bool.instFinite)
   have q5 := @instHFiniteArr _ _ q3 q4
   have q6 := @tape_nonempty Col Row
   let q7 := ex (zoom w S) (zoom w ∅) b
   let q8 := ampR w ^ 2
   let q9 := q8 * echo w.Z w.r w.S w.n
   let q10 := Scale.R.val (q7 / q9) ^ 2
   let q11 := Scale.R.val (echo w.Z w.r S n)
   let q12 := Scale.R.val (echo w.Z w.r w.S w.n)
   let q13 := (q11 / q12) ^ 2
   have q15 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q16 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q15 }
   let q19 := Scale.R.val q7
   let q20 := Scale.R.val q8 * q12
   let q21 := q19 / Scale.R.val q9
   have q22 := Tropic.spot_intro q16 (({ base := 45, env := Tropic.fork q16 5 (Tropic.fork q16 2 (Tropic.fork q16 0 (fun h => q13) (Tropic.fork q16 1 (fun h => q10) fun h => Scale.R.val (ampR w) ^ 2)) (Tropic.fork q16 3 (fun h => q12)
                                           (Tropic.fork q16 4 (fun h => q20) fun h => Tropic.Op.inv q16 q20))) (Tropic.fork q16 8 (Tropic.fork q16 6 (fun h => q19) (Tropic.fork q16 7 (fun h => q21) fun h => Tropic.Op.inv q16 q12))
     (Tropic.fork q16 10 (Tropic.fork q16 9 (fun h => q11) fun h => q11 / q12) (Tropic.fork q16 11 (fun h => Scale.R.val q8 * q11) fun h => Tropic.Op.sub q16 q19 (Scale.R.val q8 * q11)))) } : (Tropic.Basis q16)) :) 12 (Tropic.Op.sub q16 q19
     (Scale.R.val q8 * q11)) 45 rfl rfl
   have q23 := @Iff.mp (q19 ≤ Scale.R.val (q8 * echo w.Z w.r S n)) (Tropic.Good q16 true true (Tropic.Op.sub q16 q19 (Scale.R.val q8 * q11))) (@Tropic.Op.leSub q16 q19 _) (@Iff.mp _ _ (@RTrop.le G q7 _) u)
   have q24 := Tropic.spot_intro q16 (({ base := 45, env := Tropic.fork q16 5 (Tropic.fork q16 2 (Tropic.fork q16 0 (fun h => q13) (Tropic.fork q16 1 (fun h => q10) fun h => Scale.R.val (ampR w) ^ 2)) (Tropic.fork q16 3 (fun h => q12)
                                           (Tropic.fork q16 4 (fun h => q20) fun h => Tropic.Op.inv q16 q20))) (Tropic.fork q16 8 (Tropic.fork q16 6 (fun h => q19) (Tropic.fork q16 7 (fun h => q21) fun h => Tropic.Op.inv q16 q12))
     (Tropic.fork q16 10 (Tropic.fork q16 9 (fun h => q11) fun h => q11 / q12) (Tropic.fork q16 11 (fun h => Scale.R.val q8 * q11) fun h => Tropic.Op.sub q16 q19 (Scale.R.val q8 * q11)))) } : (Tropic.Basis q16)) :) 11
     (Scale.R.val q8 * q11) 45 rfl rfl
   have q28 := @Iff.mp _ (Tropic.Good q16 true false q19) (@RTrop.le G 0 q7) v
   let q31 := Tropic.Step.two q16
   have q43 := fun (q41 : Tropic.Good q16 false false (Tropic.Op.inv q16 q12)) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q12) (¬Tropic.Good q16 true true q12) (Tropic.Op.ltNot q16 (Tropic.Step.zero q16) q12)
     (@Iff.mp _ _ (@RTrop.lt G _ _) (@And.left _ _ (@shock G κ C V f w))) (@Iff.mp _ _ (@Tropic.Step.inv_good q16 q12 _ rfl _ _) (@Tropic.Step.of_zero q16 _ _ q41))
   have q52 := Tropic.spot_intro q16 (({ base := 45, env := Tropic.fork q16 5 (Tropic.fork q16 2 (Tropic.fork q16 0 (fun h => q13) (Tropic.fork q16 1 (fun h => q10) fun h => Scale.R.val (ampR w) ^ 2)) (Tropic.fork q16 3 (fun h => q12)
                                           (Tropic.fork q16 4 (fun h => q20) fun h => Tropic.Op.inv q16 q20))) (Tropic.fork q16 8 (Tropic.fork q16 6 (fun h => q19) (Tropic.fork q16 7 (fun h => q21) fun h => Tropic.Op.inv q16 q12))
     (Tropic.fork q16 10 (Tropic.fork q16 9 (fun h => q11) fun h => q11 / q12) (Tropic.fork q16 11 (fun h => Scale.R.val q8 * q11) fun h => Tropic.Op.sub q16 q19 (Scale.R.val q8 * q11)))) } : (Tropic.Basis q16)) :) 2 (Scale.R.val
     (ampR w) ^ 2 :) 45 rfl rfl
   have q53 := Tropic.spot_intro q16 (({ base := 45, env := Tropic.fork q16 5 (Tropic.fork q16 2 (Tropic.fork q16 0 (fun h => q13) (Tropic.fork q16 1 (fun h => q10) fun h => Scale.R.val (ampR w) ^ 2)) (Tropic.fork q16 3 (fun h => q12)
                                           (Tropic.fork q16 4 (fun h => q20) fun h => Tropic.Op.inv q16 q20))) (Tropic.fork q16 8 (Tropic.fork q16 6 (fun h => q19) (Tropic.fork q16 7 (fun h => q21) fun h => Tropic.Op.inv q16 q12))
     (Tropic.fork q16 10 (Tropic.fork q16 9 (fun h => q11) fun h => q11 / q12) (Tropic.fork q16 11 (fun h => Scale.R.val q8 * q11) fun h => Tropic.Op.sub q16 q19 (Scale.R.val q8 * q11)))) } : (Tropic.Basis q16)) :) 3 q12 45 rfl rfl
   have q54 := Tropic.spot_intro q16 (({ base := 45, env := Tropic.fork q16 5 (Tropic.fork q16 2 (Tropic.fork q16 0 (fun h => q13) (Tropic.fork q16 1 (fun h => q10) fun h => Scale.R.val (ampR w) ^ 2)) (Tropic.fork q16 3 (fun h => q12)
                                           (Tropic.fork q16 4 (fun h => q20) fun h => Tropic.Op.inv q16 q20))) (Tropic.fork q16 8 (Tropic.fork q16 6 (fun h => q19) (Tropic.fork q16 7 (fun h => q21) fun h => Tropic.Op.inv q16 q12))
     (Tropic.fork q16 10 (Tropic.fork q16 9 (fun h => q11) fun h => q11 / q12) (Tropic.fork q16 11 (fun h => Scale.R.val q8 * q11) fun h => Tropic.Op.sub q16 q19 (Scale.R.val q8 * q11)))) } : (Tropic.Basis q16)) :) 4 q20 45 rfl rfl
   have q62 := Tropic.spot_intro q16 (({ base := 45, env := Tropic.fork q16 5 (Tropic.fork q16 2 (Tropic.fork q16 0 (fun h => q13) (Tropic.fork q16 1 (fun h => q10) fun h => Scale.R.val (ampR w) ^ 2)) (Tropic.fork q16 3 (fun h => q12)
                                           (Tropic.fork q16 4 (fun h => q20) fun h => Tropic.Op.inv q16 q20))) (Tropic.fork q16 8 (Tropic.fork q16 6 (fun h => q19) (Tropic.fork q16 7 (fun h => q21) fun h => Tropic.Op.inv q16 q12))
     (Tropic.fork q16 10 (Tropic.fork q16 9 (fun h => q11) fun h => q11 / q12) (Tropic.fork q16 11 (fun h => Scale.R.val q8 * q11) fun h => Tropic.Op.sub q16 q19 (Scale.R.val q8 * q11)))) } : (Tropic.Basis q16)) :) 6 q19 45 rfl rfl
   have q63 := Tropic.spot_intro q16 (({ base := 45, env := Tropic.fork q16 5 (Tropic.fork q16 2 (Tropic.fork q16 0 (fun h => q13) (Tropic.fork q16 1 (fun h => q10) fun h => Scale.R.val (ampR w) ^ 2)) (Tropic.fork q16 3 (fun h => q12)
                                           (Tropic.fork q16 4 (fun h => q20) fun h => Tropic.Op.inv q16 q20))) (Tropic.fork q16 8 (Tropic.fork q16 6 (fun h => q19) (Tropic.fork q16 7 (fun h => q21) fun h => Tropic.Op.inv q16 q12))
     (Tropic.fork q16 10 (Tropic.fork q16 9 (fun h => q11) fun h => q11 / q12) (Tropic.fork q16 11 (fun h => Scale.R.val q8 * q11) fun h => Tropic.Op.sub q16 q19 (Scale.R.val q8 * q11)))) } : (Tropic.Basis q16)) :) 5
     (Tropic.Op.inv q16 q20) 45 rfl rfl
   have q64 := Tropic.spot_intro q16 (({ base := 45, env := Tropic.fork q16 5 (Tropic.fork q16 2 (Tropic.fork q16 0 (fun h => q13) (Tropic.fork q16 1 (fun h => q10) fun h => Scale.R.val (ampR w) ^ 2)) (Tropic.fork q16 3 (fun h => q12)
                                           (Tropic.fork q16 4 (fun h => q20) fun h => Tropic.Op.inv q16 q20))) (Tropic.fork q16 8 (Tropic.fork q16 6 (fun h => q19) (Tropic.fork q16 7 (fun h => q21) fun h => Tropic.Op.inv q16 q12))
     (Tropic.fork q16 10 (Tropic.fork q16 9 (fun h => q11) fun h => q11 / q12) (Tropic.fork q16 11 (fun h => Scale.R.val q8 * q11) fun h => Tropic.Op.sub q16 q19 (Scale.R.val q8 * q11)))) } : (Tropic.Basis q16)) :) 7 q21 45 rfl rfl
   have q69 := Tropic.Step.inv_good q16 q12 (Tropic.Op.inv q16 q12) rfl true true
   have q72 := fun (q68 : Tropic.Good q16 false false q12) => have q70 := (Iff.mpr (@Tropic.Step.inv_good q16 q12 _ rfl _ _) q68 :);
     (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q12) (¬Tropic.Good q16 true true q12) (Tropic.Op.ltNot q16 (Tropic.Step.zero q16) q12) (@Iff.mp _ _ (@RTrop.lt G _ _) (@And.left _ _ (@shock G κ C V f w))) (Iff.mp q69
     (Tropic.Step.of_zero _ _ true q70)) :)
   have q73 := Tropic.Mag.ofInv _ _ _ _ q53 _ _ (@Tropic.spot_intro q16 _ 8 _ 45 rfl rfl) rfl q72
   have q74 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q31 _ q73) 2
   have q75 := Tropic.spot_intro q16 (({ base := 45, env := Tropic.fork q16 5 (Tropic.fork q16 2 (Tropic.fork q16 0 (fun h => q13) (Tropic.fork q16 1 (fun h => q10) fun h => Scale.R.val (ampR w) ^ 2)) (Tropic.fork q16 3 (fun h => q12)
                                           (Tropic.fork q16 4 (fun h => q20) fun h => Tropic.Op.inv q16 q20))) (Tropic.fork q16 8 (Tropic.fork q16 6 (fun h => q19) (Tropic.fork q16 7 (fun h => q21) fun h => Tropic.Op.inv q16 q12))
     (Tropic.fork q16 10 (Tropic.fork q16 9 (fun h => q11) fun h => q11 / q12) (Tropic.fork q16 11 (fun h => Scale.R.val q8 * q11) fun h => Tropic.Op.sub q16 q19 (Scale.R.val q8 * q11)))) } : (Tropic.Basis q16)) :) 9 q11 45 rfl rfl
   have q76 := Tropic.spot_intro q16 (({ base := 45, env := Tropic.fork q16 5 (Tropic.fork q16 2 (Tropic.fork q16 0 (fun h => q13) (Tropic.fork q16 1 (fun h => q10) fun h => Scale.R.val (ampR w) ^ 2)) (Tropic.fork q16 3 (fun h => q12)
                                           (Tropic.fork q16 4 (fun h => q20) fun h => Tropic.Op.inv q16 q20))) (Tropic.fork q16 8 (Tropic.fork q16 6 (fun h => q19) (Tropic.fork q16 7 (fun h => q21) fun h => Tropic.Op.inv q16 q12))
     (Tropic.fork q16 10 (Tropic.fork q16 9 (fun h => q11) fun h => q11 / q12) (Tropic.fork q16 11 (fun h => Scale.R.val q8 * q11) fun h => Tropic.Op.sub q16 q19 (Scale.R.val q8 * q11)))) } : (Tropic.Basis q16)) :) 8
     (Tropic.Op.inv q16 q12) 45 rfl rfl
   have q77 := Tropic.spot_intro q16 (({ base := 45, env := Tropic.fork q16 5 (Tropic.fork q16 2 (Tropic.fork q16 0 (fun h => q13) (Tropic.fork q16 1 (fun h => q10) fun h => Scale.R.val (ampR w) ^ 2)) (Tropic.fork q16 3 (fun h => q12)
                                           (Tropic.fork q16 4 (fun h => q20) fun h => Tropic.Op.inv q16 q20))) (Tropic.fork q16 8 (Tropic.fork q16 6 (fun h => q19) (Tropic.fork q16 7 (fun h => q21) fun h => Tropic.Op.inv q16 q12))
     (Tropic.fork q16 10 (Tropic.fork q16 9 (fun h => q11) fun h => q11 / q12) (Tropic.fork q16 11 (fun h => Scale.R.val q8 * q11) fun h => Tropic.Op.sub q16 q19 (Scale.R.val q8 * q11)))) } : (Tropic.Basis q16)) :) 10 (q11 / q12) 45 rfl rfl
   have q87 := Tropic.spot_intro q16 (({ base := 45, env := Tropic.fork q16 5 (Tropic.fork q16 2 (Tropic.fork q16 0 (fun h => q13) (Tropic.fork q16 1 (fun h => q10) fun h => Scale.R.val (ampR w) ^ 2)) (Tropic.fork q16 3 (fun h => q12)
                                           (Tropic.fork q16 4 (fun h => q20) fun h => Tropic.Op.inv q16 q20))) (Tropic.fork q16 8 (Tropic.fork q16 6 (fun h => q19) (Tropic.fork q16 7 (fun h => q21) fun h => Tropic.Op.inv q16 q12))
     (Tropic.fork q16 10 (Tropic.fork q16 9 (fun h => q11) fun h => q11 / q12) (Tropic.fork q16 11 (fun h => Scale.R.val q8 * q11) fun h => Tropic.Op.sub q16 q19 (Scale.R.val q8 * q11)))) } : (Tropic.Basis q16)) :) 0 q13 45 rfl rfl
   have q88 := Tropic.spot_intro q16 (({ base := 45, env := Tropic.fork q16 5 (Tropic.fork q16 2 (Tropic.fork q16 0 (fun h => q13) (Tropic.fork q16 1 (fun h => q10) fun h => Scale.R.val (ampR w) ^ 2)) (Tropic.fork q16 3 (fun h => q12)
                                           (Tropic.fork q16 4 (fun h => q20) fun h => Tropic.Op.inv q16 q20))) (Tropic.fork q16 8 (Tropic.fork q16 6 (fun h => q19) (Tropic.fork q16 7 (fun h => q21) fun h => Tropic.Op.inv q16 q12))
     (Tropic.fork q16 10 (Tropic.fork q16 9 (fun h => q11) fun h => q11 / q12) (Tropic.fork q16 11 (fun h => Scale.R.val q8 * q11) fun h => Tropic.Op.sub q16 q19 (Scale.R.val q8 * q11)))) } : (Tropic.Basis q16)) :) 1 q10 45 rfl rfl
   have q89 := Tropic.checked q16 (({ base := 45, env := Tropic.fork q16 5 (Tropic.fork q16 2 (Tropic.fork q16 0 (fun h => q13) (Tropic.fork q16 1 (fun h => q10) fun h => Scale.R.val (ampR w) ^ 2)) (Tropic.fork q16 3 (fun h => q12)
                                        (Tropic.fork q16 4 (fun h => q20) fun h => Tropic.Op.inv q16 q20))) (Tropic.fork q16 8 (Tropic.fork q16 6 (fun h => q19) (Tropic.fork q16 7 (fun h => q21) fun h => Tropic.Op.inv q16 q12))
     (Tropic.fork q16 10 (Tropic.fork q16 9 (fun h => q11) fun h => q11 / q12) (Tropic.fork q16 11 (fun h => Scale.R.val q8 * q11) fun h => Tropic.Op.sub q16 q19 (Scale.R.val q8 * q11)))) } : (Tropic.Basis q16)) :) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 2)) (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4))))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 4)) (Tropic.Pack.spot
     (Nat.pow 45 5)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 6)) (Tropic.Pack.spot (Nat.pow 45 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 7)))) 2)
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 7)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 3)) (Tropic.Pack.spot (Nat.pow 45 8))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 9)) (Tropic.Pack.spot (Nat.pow 45 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 10))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 10)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0))))) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 2)) (Tropic.Pack.spot (Nat.pow 45 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 11)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 11))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6)))) 2)))))) 45 rfl rfl
   have q91 := fun (q1 : ¬Grow 2 q10 q13) => have q32 := (fun (q27 : Tropic.Good q16 true true q19) => have q29 := (Tropic.Step.prod_left q16 q19 (Tropic.Op.inv q16 q20) q21 (Tropic.Op.divRow q16 q19 q20)
     (Tropic.Step.sign_zero _ _ q28 q27) :); have q30 := (@Iff.mpr (Tropic.Good q16 false false q10) (Tropic.Good q16 false false q21) (Tropic.Step.pow_zero_link q16 q21 q10 1 rfl) q29 :); (Tropic.Step.cmp_z q16 q31 q10 q13 q1 q30 :) :);
     have q34 := (fun (q18 : ¬Tropic.Promo q16 true q19 (Scale.R.val q8 * q11)) => have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 11))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q24 q18) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 12))) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q22 q23) :); have q26 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q16 _ _ q19 _ (@Tropic.Lin.radd q16 _ _ _ (@Tropic.spot_intro q16 _ 12 _ 45 rfl rfl) _ _
     (@Tropic.spot_intro q16 _ 11 _ 45 rfl rfl) q19 _ (@Tropic.spot_intro q16 _ 6 q19 45 rfl rfl) (@Tropic.Op.subRow q16 q19 _))) _ q25 :); (Tropic.Lin.finish q16
     (({ base := 45, env := Tropic.fork q16 5 (Tropic.fork q16 2 (Tropic.fork q16 0 (fun h => q13) (Tropic.fork q16 1 (fun h => q10) fun h => Scale.R.val (ampR w) ^ 2)) (Tropic.fork q16 3 (fun h => q12) (Tropic.fork q16 4 (fun h => q20)
           fun h => Tropic.Op.inv q16 q20))) (Tropic.fork q16 8 (Tropic.fork q16 6 (fun h => q19) (Tropic.fork q16 7 (fun h => q21) fun h => Tropic.Op.inv q16 q12)) (Tropic.fork q16 10 (Tropic.fork q16 9 (fun h => q11) fun h => q11 / q12)
     (Tropic.fork q16 11 (fun h => Scale.R.val q8 * q11) fun h => Tropic.Op.sub q16 q19 (Scale.R.val q8 * q11)))) } : (Tropic.Basis q16)) :) true q19 true (Tropic.Pack.spot (Nat.pow 45 6)) (@Tropic.spot_intro q16 _ 6 q19 45 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 12)) (Tropic.Pack.spot (Nat.pow 45 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12))))) q26 0 (@Tropic.checked q16 _ _ 45 rfl rfl) q32 :) :); have q35 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q34) :); have q38 := (fun
     (q36 : Tropic.Good q16 false false q19) => Tropic.Step.cmp_z q16 q31 q10 q13 q1 (@Iff.mpr _ _ (Tropic.Step.pow_zero_link q16 q21 q10 1 rfl) (@Tropic.Step.prod_left q16 q19 _ q21 (Tropic.Op.divRow q16 q19 q20) q36)) :); have q40 := (fun
     (q17 : Tropic.Good q16 false false q11) => Tropic.Step.cmp_link _ q31 _ _ q35 q38 (@Tropic.Step.prod_right q16 _ q11 _ rfl q17) :); have q46 := (fun (q14 : Tropic.Good q16 false false q13) => have q44 := (@Iff.mp
     (Tropic.Good q16 false false q13) (Tropic.Good q16 false false (q11 / q12)) (@Tropic.Step.pow_zero_link q16 _ q13 1 rfl) q14 :); (Tropic.Step.prod_nz q16 q11 (Tropic.Op.inv q16 q12) (q11 / q12)
     (Tropic.Op.divRow q16 q11 q12) q40 q43 q44 :) :); have q51 := (fun (q47 : Tropic.Good q16 false false q20) => have q48 := (Iff.mpr (@Tropic.Step.inv_good q16 q20 _ rfl _ _) q47 :); have q49 := (Tropic.Step.prod_right _ q19 _ q21
     (Tropic.Op.divRow q16 q19 q20) q48 :); have q50 := (@Iff.mpr (Tropic.Good q16 false false q10) (Tropic.Good q16 false false q21) (Tropic.Step.pow_zero_link q16 q21 q10 1 rfl) q49 :); (Tropic.Step.cmp_z q16 q31 q10 q13 q1 q50 :) :);
     have q55 := (Tropic.Mag.ofMul _ _ _ _ q52 _ _ q53 _ _ q54 (@Eq.refl (Hy ℝ) q20) q51 :); have q56 := (Tropic.Mag.ofUnit _ _ q31 _ (Tropic.Mag.negUnit _ _ _ q55) :); have q57 := (Tropic.Mag.ofUnit _ _ q31 _ (@Tropic.Mag.negUnit q16 _ _
     (@Tropic.Mag.ofInv q16 _ q20 _ q54 _ _ (@Tropic.spot_intro q16 _ 5 _ 45 rfl rfl) rfl q51)) :); have q58 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q56 2) _ (Tropic.Mag.times _ _ _ _ q57 2) :); have q61 := (fun
     (q59 : Tropic.Good q16 false false q21) => Tropic.Step.cmp_z q16 q31 q10 q13 q1 (@Iff.mpr _ _ (Tropic.Step.pow_zero_link q16 q21 q10 1 rfl) q59) :); have q65 := (Tropic.Mag.ofMul _ _ _ _ q62 _ _ q63 _ _ q64
     (Tropic.Op.divRow q16 q19 q20) q61 :); have q66 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q31 _ q65) 2 :); have q67 := (Tropic.Mag.plus _ _ _ _ q66 _ (@Tropic.Mag.ofUnit q16 _ q31 _ (@Tropic.Mag.ofPow q16 _ q21 _ q64 q10 _
     (@Tropic.spot_intro q16 _ 1 q10 45 rfl rfl) 2 rfl q61)) :); have q78 := (Tropic.Step.prod_nz q16 q11 (Tropic.Op.inv q16 q12) (q11 / q12) (Tropic.Op.divRow q16 q11 q12) q40 q43 :);
     have q79 := (Tropic.Mag.ofMul _ _ _ _ q75 _ _ q76 _ _ q77 (Tropic.Op.divRow q16 q11 q12) q78 :); have q80 := (Tropic.Mag.ofUnit _ _ q31 _ (Tropic.Mag.negUnit _ _ _ q79) :); have q81 := (Tropic.Mag.plus _ _ _ _ q74 _
     (Tropic.Mag.times _ _ _ _ q80 2) :); have q82 := (Tropic.Mag.ofUnit _ _ q31 _ (@Tropic.Mag.negUnit q16 _ _ (@Tropic.Mag.ofPow q16 _ _ _ q77 q13 _ (@Tropic.spot_intro q16 _ 0 q13 45 rfl rfl) 2 rfl q78)) :);
     have q83 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q16 _ q31 _ (@Tropic.Mag.ofMul q16 _ _ _ q52 q11 _ q75 _ _ q24 rfl (@Tropic.Step.cmp_link q16 q31 q19 _ q35 q38))) 2 :); have q84 := (Tropic.Mag.plus _ _ _ _ q83 _
     (@Tropic.Mag.times q16 _ q31 _ (@Tropic.Mag.weak q16 _ q31 q31 q19 _ q62 _ _ q24 q35 q38 (@Tropic.Mag.rootMark q16 q31)) 2) :); have q85 := (Tropic.Mag.plus _ _ _ _ q81 _ (Tropic.Mag.plus _ _ _ _ q82 _ q84) :);
     have q86 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q58 _ q67) _ q85 :); have q90 := (Tropic.Mag.forceOut _ _ _ q31 _ _ q87 _ _ q88 q1 q46 _ q86 q89 :); (Tropic.Mag.finish _ _ q90 :)
   exact Classical.byContradiction q91)

set_option maxHeartbeats 4000000 in
theorem zoom_escape {S} (m : S ⊆ deck) {k : ℕˢ}
    (h : HFinset.card S = k * HFinset.card w.S) :
    (ex (w.zoom S) (w.zoom ∅) (1/1000000) / w.mass).val ^ 2
    ≼ₐ[pebble.v] ((k:ℝˢ)+1)^3 := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Scale.v (QS 5)
   have q3 := @instHFiniteProdObj _ _ (instHFiniteHFin chunks) (instHFiniteHFin height)
   have q4 := @instHFiniteArr _ _ (instHFiniteHFin cols) (@instHFiniteFixedOfFinite _ Bool.instFinite)
   have q5 := @instHFiniteArr _ _ q3 q4
   have q6 := @tape_nonempty Col Row
   have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
   let q8 : (Scale.R G) := 1 / 1000000
   let q9 := Scale.R.val (ex (zoom w S) (zoom w ∅) q8 / mass w) ^ 2
   let q10 : (Hy ℝ) := hnatCast k
   let q11 := q10 + 1
   have q12 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q13 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q12 }
   let q14 := Tropic.Step.zero q13
   let q15 := Q 0
   let q16 := Tropic.Op.inv q13 q15
   have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   let q18 := w.n / 4
   let q19 : (Hy ℝ) := hnatCast q18
   let q20 := 1 / q15
   let q21 := q19 + q20
   let q22 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))
   let q23 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q22
   let q24 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))
   let q25 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q24
   let q26 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q25 q23
   let q27 := Tropic.Step.one q13
   have q28 := Tropic.Op.scaleMul _ _ _ q20 _ _ (Tropic.Op.divRow q13 q27 q15) (Tropic.Op.oneRow q13)
   have q29 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q24
   have q30 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 rfl
   have q31 := Tropic.X.NF.scale q13 q16 q20 q25 q25 0 1 0 0 rfl q28 (Tropic.X.NF.atom q13 q16) q30
   have q32 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) q23 q25
   have q33 := Tropic.X.NF.add q13 q19 q20 q21 q23 q25 q26 (@Eq.refl (Hy ℝ) q21) (Tropic.X.NF.atom q13 q19) q31 q32
   have q35 := Q_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
   let q36 := Q 5
   have q37 := @Iff.mp _ (¬Tropic.Cmp q13 q15 q36 q27) (@Iff.refl _) q35
   have q38 := Tropic.Step.cmp_link q13 q2 q36 q27 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q37)
   let q39 := Tropic.Op.pow q13 q11 1
   let q40 := Scale.R.val (echo w.Z w.r w.S w.n)
   let q41 := Scale.R.val (echo w.Z w.r S q18)
   let q42 := q41 / q40
   let q43 := q42 ^ 2
   let q44 : (Hy ℝ) := hnatCast (HFinset.card w.S)
   let q45 := q10 * q44
   let q46 := q41 ^ 2
   let q47 := share S q18
   let q48 := q47 * q46
   let q49 := share w.S w.n
   let q50 := q49 * q40 ^ 2
   let q51 := q21 ^ 2
   let q52 : (Hy ℝ) := hnatCast (HFinset.card S)
   let q53 := q52 + 1
   let q54 := Tropic.Op.pow q13 q53 1
   let q55 := q53 ^ 3
   let q56 := q51 / q55
   let q57 : (Hy ℝ) := hnatCast w.n
   let q58 := q57 + q20
   let q59 := q58 ^ 2
   let q60 := q44 + 1
   let q61 := Tropic.Op.pow q13 q60 1
   let q62 := q60 ^ 3
   let q63 := q59 / q62
   let q64 := q18 * 4
   let q65 : (Hy ℝ) := hnatCast q64
   let q66 := Tropic.Op.sub q13 q65 q57
   have q67 := Tropic.spot_intro q13 (({ base := 133, env := Tropic.fork q13 20 (Tropic.fork q13 9 (Tropic.fork q13 4 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q27) fun h => q15) (Tropic.fork q13 2 (fun h => Tropic.Step.cost q13 q15)
                                           (Tropic.fork q13 3 (fun h => q36) fun h => q11 ^ 3))) (Tropic.fork q13 6 (Tropic.fork q13 5 (fun h => q9) fun h => q11) (Tropic.fork q13 7 (fun h => Tropic.Op.pow q13 q11 2) (Tropic.fork q13 8
                                           (fun h => q39) fun h => q40)))) (Tropic.fork q13 14 (Tropic.fork q13 11 (Tropic.fork q13 10 (fun h => Tropic.Op.inv q13 q40) fun h => q41) (Tropic.fork q13 12 (fun h => q42) (Tropic.fork q13 13
                                           (fun h => q43) fun h => q10))) (Tropic.fork q13 17 (Tropic.fork q13 15 (fun h => q44) (Tropic.fork q13 16 (fun h => q45) fun h => q46)) (Tropic.fork q13 18 (fun h => q47) (Tropic.fork q13 19
                                           (fun h => q48) fun h => q40 ^ 2))))) (Tropic.fork q13 31 (Tropic.fork q13 25 (Tropic.fork q13 22 (Tropic.fork q13 21 (fun h => q49) fun h => q50) (Tropic.fork q13 23 (fun h => q21)
     (Tropic.fork q13 24 (fun h => q51) fun h => q53))) (Tropic.fork q13 28 (Tropic.fork q13 26 (fun h => Tropic.Op.pow q13 q53 2) (Tropic.fork q13 27 (fun h => q54) fun h => q55)) (Tropic.fork q13 29 (fun h => Tropic.Op.inv q13 q55)
     (Tropic.fork q13 30 (fun h => q56) fun h => q58)))) (Tropic.fork q13 36 (Tropic.fork q13 33 (Tropic.fork q13 32 (fun h => q59) fun h => q60) (Tropic.fork q13 34 (fun h => Tropic.Op.pow q13 q60 2) (Tropic.fork q13 35 (fun h => q61)
     fun h => q62))) (Tropic.fork q13 39 (Tropic.fork q13 37 (fun h => Tropic.Op.inv q13 q62) (Tropic.fork q13 38 (fun h => q63) fun h => q19)) (Tropic.fork q13 40 (fun h => q52) (Tropic.fork q13 41 (fun h => q66) fun h =>
     q16))))) } : (Tropic.Basis q13)) :) 2 (Tropic.Step.cost q13 q15) 133 rfl rfl
   let q68 := Tropic.Step.two q13
   let q69 := Tropic.Mag.join q13 (Tropic.Mag.join q13 q68 q15) q2
   have q70 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q13 q69)
   have q71 := Tropic.Mag.marked _ _ _ _ _ q67 (Tropic.Mag.rightMark _ _ _ _ q70)
   have q76 := fun (q72 : Tropic.Good q13 false false q15) => have q73 := (Iff.mpr (Tropic.Step.inv_good q13 q15 q16 rfl false false) q72 :); have q74 := (Iff.mp (Tropic.Step.inv_good q13 q15 q16 rfl true true)
     (Tropic.Step.of_zero _ _ true q73) :); (@Iff.mp (0 < q15) (¬Tropic.Good q13 true true q15) (Tropic.Op.ltNot q13 q14 q15) (@And.left _ _ (@Q_large _)) q74 :)
   have q77 := Tropic.Mag.weak _ _ _ q68 _ _ (@Tropic.spot_intro q13 _ 1 q15 133 rfl rfl) _ _ q67 (Tropic.Step.cost_lb q13 q15) q76 (Tropic.Mag.leftMark _ _ _ _ q70)
   have q78 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 _ _ _ (@Tropic.Mag.ofOne q13 _ _ (@Tropic.spot_intro q13 _ 0 q27 133 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q71 _ q77)
   have q79 := Tropic.spot_intro q13 (({ base := 133, env := Tropic.fork q13 20 (Tropic.fork q13 9 (Tropic.fork q13 4 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q27) fun h => q15) (Tropic.fork q13 2 (fun h => Tropic.Step.cost q13 q15)
                                           (Tropic.fork q13 3 (fun h => q36) fun h => q11 ^ 3))) (Tropic.fork q13 6 (Tropic.fork q13 5 (fun h => q9) fun h => q11) (Tropic.fork q13 7 (fun h => Tropic.Op.pow q13 q11 2) (Tropic.fork q13 8
                                           (fun h => q39) fun h => q40)))) (Tropic.fork q13 14 (Tropic.fork q13 11 (Tropic.fork q13 10 (fun h => Tropic.Op.inv q13 q40) fun h => q41) (Tropic.fork q13 12 (fun h => q42) (Tropic.fork q13 13
                                           (fun h => q43) fun h => q10))) (Tropic.fork q13 17 (Tropic.fork q13 15 (fun h => q44) (Tropic.fork q13 16 (fun h => q45) fun h => q46)) (Tropic.fork q13 18 (fun h => q47) (Tropic.fork q13 19
                                           (fun h => q48) fun h => q40 ^ 2))))) (Tropic.fork q13 31 (Tropic.fork q13 25 (Tropic.fork q13 22 (Tropic.fork q13 21 (fun h => q49) fun h => q50) (Tropic.fork q13 23 (fun h => q21)
     (Tropic.fork q13 24 (fun h => q51) fun h => q53))) (Tropic.fork q13 28 (Tropic.fork q13 26 (fun h => Tropic.Op.pow q13 q53 2) (Tropic.fork q13 27 (fun h => q54) fun h => q55)) (Tropic.fork q13 29 (fun h => Tropic.Op.inv q13 q55)
     (Tropic.fork q13 30 (fun h => q56) fun h => q58)))) (Tropic.fork q13 36 (Tropic.fork q13 33 (Tropic.fork q13 32 (fun h => q59) fun h => q60) (Tropic.fork q13 34 (fun h => Tropic.Op.pow q13 q60 2) (Tropic.fork q13 35 (fun h => q61)
     fun h => q62))) (Tropic.fork q13 39 (Tropic.fork q13 37 (fun h => Tropic.Op.inv q13 q62) (Tropic.fork q13 38 (fun h => q63) fun h => q19)) (Tropic.fork q13 40 (fun h => q52) (Tropic.fork q13 41 (fun h => q66) fun h =>
     q16))))) } : (Tropic.Basis q13)) :) 0 q27 133 rfl rfl
   have q80 := Tropic.spot_intro q13 (({ base := 133, env := Tropic.fork q13 20 (Tropic.fork q13 9 (Tropic.fork q13 4 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q27) fun h => q15) (Tropic.fork q13 2 (fun h => Tropic.Step.cost q13 q15)
                                           (Tropic.fork q13 3 (fun h => q36) fun h => q11 ^ 3))) (Tropic.fork q13 6 (Tropic.fork q13 5 (fun h => q9) fun h => q11) (Tropic.fork q13 7 (fun h => Tropic.Op.pow q13 q11 2) (Tropic.fork q13 8
                                           (fun h => q39) fun h => q40)))) (Tropic.fork q13 14 (Tropic.fork q13 11 (Tropic.fork q13 10 (fun h => Tropic.Op.inv q13 q40) fun h => q41) (Tropic.fork q13 12 (fun h => q42) (Tropic.fork q13 13
                                           (fun h => q43) fun h => q10))) (Tropic.fork q13 17 (Tropic.fork q13 15 (fun h => q44) (Tropic.fork q13 16 (fun h => q45) fun h => q46)) (Tropic.fork q13 18 (fun h => q47) (Tropic.fork q13 19
                                           (fun h => q48) fun h => q40 ^ 2))))) (Tropic.fork q13 31 (Tropic.fork q13 25 (Tropic.fork q13 22 (Tropic.fork q13 21 (fun h => q49) fun h => q50) (Tropic.fork q13 23 (fun h => q21)
     (Tropic.fork q13 24 (fun h => q51) fun h => q53))) (Tropic.fork q13 28 (Tropic.fork q13 26 (fun h => Tropic.Op.pow q13 q53 2) (Tropic.fork q13 27 (fun h => q54) fun h => q55)) (Tropic.fork q13 29 (fun h => Tropic.Op.inv q13 q55)
     (Tropic.fork q13 30 (fun h => q56) fun h => q58)))) (Tropic.fork q13 36 (Tropic.fork q13 33 (Tropic.fork q13 32 (fun h => q59) fun h => q60) (Tropic.fork q13 34 (fun h => Tropic.Op.pow q13 q60 2) (Tropic.fork q13 35 (fun h => q61)
     fun h => q62))) (Tropic.fork q13 39 (Tropic.fork q13 37 (fun h => Tropic.Op.inv q13 q62) (Tropic.fork q13 38 (fun h => q63) fun h => q19)) (Tropic.fork q13 40 (fun h => q52) (Tropic.fork q13 41 (fun h => q66) fun h =>
     q16))))) } : (Tropic.Basis q13)) :) 1 q15 133 rfl rfl
   have q81 := @Iff.mp _ (¬Tropic.Cmp q13 q68 q15 q27) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q82 := Tropic.checked q13 (({ base := 133, env := Tropic.fork q13 20 (Tropic.fork q13 9 (Tropic.fork q13 4 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q27) fun h => q15) (Tropic.fork q13 2 (fun h => Tropic.Step.cost q13 q15)
                                        (Tropic.fork q13 3 (fun h => q36) fun h => q11 ^ 3))) (Tropic.fork q13 6 (Tropic.fork q13 5 (fun h => q9) fun h => q11) (Tropic.fork q13 7 (fun h => Tropic.Op.pow q13 q11 2) (Tropic.fork q13 8
                                        (fun h => q39) fun h => q40)))) (Tropic.fork q13 14 (Tropic.fork q13 11 (Tropic.fork q13 10 (fun h => Tropic.Op.inv q13 q40) fun h => q41) (Tropic.fork q13 12 (fun h => q42) (Tropic.fork q13 13
                                        (fun h => q43) fun h => q10))) (Tropic.fork q13 17 (Tropic.fork q13 15 (fun h => q44) (Tropic.fork q13 16 (fun h => q45) fun h => q46)) (Tropic.fork q13 18 (fun h => q47) (Tropic.fork q13 19 (fun h =>
                                        q48) fun h => q40 ^ 2))))) (Tropic.fork q13 31 (Tropic.fork q13 25 (Tropic.fork q13 22 (Tropic.fork q13 21 (fun h => q49) fun h => q50) (Tropic.fork q13 23 (fun h => q21) (Tropic.fork q13 24 (fun h =>
     q51) fun h => q53))) (Tropic.fork q13 28 (Tropic.fork q13 26 (fun h => Tropic.Op.pow q13 q53 2) (Tropic.fork q13 27 (fun h => q54) fun h => q55)) (Tropic.fork q13 29 (fun h => Tropic.Op.inv q13 q55) (Tropic.fork q13 30 (fun h => q56)
     fun h => q58)))) (Tropic.fork q13 36 (Tropic.fork q13 33 (Tropic.fork q13 32 (fun h => q59) fun h => q60) (Tropic.fork q13 34 (fun h => Tropic.Op.pow q13 q60 2) (Tropic.fork q13 35 (fun h => q61) fun h => q62))) (Tropic.fork q13 39
     (Tropic.fork q13 37 (fun h => Tropic.Op.inv q13 q62) (Tropic.fork q13 38 (fun h => q63) fun h => q19)) (Tropic.fork q13 40 (fun h => q52) (Tropic.fork q13 41 (fun h => q66) fun h => q16))))) } : (Tropic.Basis q13)) :) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 2)))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 1))))))) 133 rfl rfl
   have q83 := Tropic.Mag.forceOut _ _ _ _ _ _ q79 _ _ q80 q81 q38 _ q78 q82
   have q84 := Tropic.Mag.forceOut _ _ _ _ _ _ q79 _ _ (@Tropic.spot_intro q13 _ 3 q36 133 rfl rfl) q37 q38 _ (@Tropic.Mag.weak q13 _ q69 q2 q36 _ (@Tropic.spot_intro q13 _ 3 q36 133 rfl rfl) q27 _ q79 (@And.right _ _ (@QS_cmp _))
     (Tropic.Step.cmp_z _ _ _ _ q37) (@Tropic.Mag.rightMark q13 q69 _ q2 (Tropic.Mag.rootMark q13 q69))) (@Tropic.checked q13 _ _ 133 rfl rfl)
   have q87 := Tropic.Op.aliasEq q13 (hnatCast 1) q27 Cash.NSARules.nat_one
   have q88 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))
   have q89 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q88 rfl
   let q90 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))
   have q91 := Tropic.X.NF.scale q13 q27 (hnatCast 1) q90 q90 0 1 0 0 rfl q87 (Tropic.X.NF.one q13) q89
   have q92 := Tropic.X.D.good q13 true q27 false (hnatCast 1) q90 q91 (trop_hnatCast 1)
   have q93 := Tropic.X.D.donePos _ _ _ _ q92 (Tropic.X.NF.one q13)
   let q94 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))
   let q95 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q94
   have q96 := Tropic.X.D.good q13 true q27 false q10 q95 (Tropic.X.NF.atom q13 q10) (Cash.NSARules.nat_nonneg k)
   have q97 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q98 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q94 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q99 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13))
   have q100 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q97 q98 q99
   let q101 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q90 q95
   have q102 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) q95 q90
   have q103 := Tropic.X.NF.add _ q10 q27 q11 _ _ _ rfl (Tropic.X.NF.atom q13 q10) (Tropic.X.NF.one q13) q102
   have q105 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)))
   have q106 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q98 q105
   have q107 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q110 := fun (q86 : ¬Tropic.Promo q13 true q27 q11) => have q104 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q13 q27 true q11 q101 q103 q86) q100 :); have q108 := (Tropic.X.D.doneNeg _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q96 q104 q106) (Tropic.X.NF.one q13) q107 :); (Tropic.Step.cmp_link q13 q2 q36 q27 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q37) (Tropic.Step.sign_zero _ _ q93 q108) :)
   have q111 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q110)
   have q112 := Tropic.Op.aliasEq _ _ _ (Tropic.Op.powOne q13 q11)
   have q113 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q94
   have q114 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q113 rfl
   have q115 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q90 q95
   have q116 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q89 q114 q115
   have q117 := Tropic.X.NF.scale q13 q11 q39 q101 q101 0 1 0 0 rfl q112 q103 q116
   have q119 := fun (q85 : ¬Tropic.Cmp q13 q68 q11 q39) => have q118 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q117 q85) q103 :); (Tropic.Step.cmp_link _ q68 _ _ q111 q38 q118 :)
   have q120 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q119) (Tropic.Step.cmp_link _ q68 _ _ q111 q38)
   have q121 := Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.powSplit q13 q11 1 2) q120 (@Tropic.Step.prod_nz q13 q11 q11 _ (@Tropic.Op.powTwo q13 q11) (Tropic.Step.cmp_link _ q68 _ _ q111 q38) (Tropic.Step.cmp_link _ q68 _ _ q111 q38))
   have q122 := Tropic.spot_intro q13 (({ base := 133, env := Tropic.fork q13 20 (Tropic.fork q13 9 (Tropic.fork q13 4 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q27) fun h => q15) (Tropic.fork q13 2 (fun h => Tropic.Step.cost q13 q15)
                                            (Tropic.fork q13 3 (fun h => q36) fun h => q11 ^ 3))) (Tropic.fork q13 6 (Tropic.fork q13 5 (fun h => q9) fun h => q11) (Tropic.fork q13 7 (fun h => Tropic.Op.pow q13 q11 2) (Tropic.fork q13 8
                                            (fun h => q39) fun h => q40)))) (Tropic.fork q13 14 (Tropic.fork q13 11 (Tropic.fork q13 10 (fun h => Tropic.Op.inv q13 q40) fun h => q41) (Tropic.fork q13 12 (fun h => q42) (Tropic.fork q13 13
                                            (fun h => q43) fun h => q10))) (Tropic.fork q13 17 (Tropic.fork q13 15 (fun h => q44) (Tropic.fork q13 16 (fun h => q45) fun h => q46)) (Tropic.fork q13 18 (fun h => q47) (Tropic.fork q13 19
                                            (fun h => q48) fun h => q40 ^ 2))))) (Tropic.fork q13 31 (Tropic.fork q13 25 (Tropic.fork q13 22 (Tropic.fork q13 21 (fun h => q49) fun h => q50) (Tropic.fork q13 23 (fun h => q21)
     (Tropic.fork q13 24 (fun h => q51) fun h => q53))) (Tropic.fork q13 28 (Tropic.fork q13 26 (fun h => Tropic.Op.pow q13 q53 2) (Tropic.fork q13 27 (fun h => q54) fun h => q55)) (Tropic.fork q13 29 (fun h => Tropic.Op.inv q13 q55)
     (Tropic.fork q13 30 (fun h => q56) fun h => q58)))) (Tropic.fork q13 36 (Tropic.fork q13 33 (Tropic.fork q13 32 (fun h => q59) fun h => q60) (Tropic.fork q13 34 (fun h => Tropic.Op.pow q13 q60 2) (Tropic.fork q13 35 (fun h => q61)
     fun h => q62))) (Tropic.fork q13 39 (Tropic.fork q13 37 (fun h => Tropic.Op.inv q13 q62) (Tropic.fork q13 38 (fun h => q63) fun h => q19)) (Tropic.fork q13 40 (fun h => q52) (Tropic.fork q13 41 (fun h => q66) fun h =>
     q16))))) } : (Tropic.Basis q13)) :) 6 q11 133 rfl rfl
   have q123 := Tropic.spot_intro q13 (({ base := 133, env := Tropic.fork q13 20 (Tropic.fork q13 9 (Tropic.fork q13 4 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q27) fun h => q15) (Tropic.fork q13 2 (fun h => Tropic.Step.cost q13 q15)
                                            (Tropic.fork q13 3 (fun h => q36) fun h => q11 ^ 3))) (Tropic.fork q13 6 (Tropic.fork q13 5 (fun h => q9) fun h => q11) (Tropic.fork q13 7 (fun h => Tropic.Op.pow q13 q11 2) (Tropic.fork q13 8
                                            (fun h => q39) fun h => q40)))) (Tropic.fork q13 14 (Tropic.fork q13 11 (Tropic.fork q13 10 (fun h => Tropic.Op.inv q13 q40) fun h => q41) (Tropic.fork q13 12 (fun h => q42) (Tropic.fork q13 13
                                            (fun h => q43) fun h => q10))) (Tropic.fork q13 17 (Tropic.fork q13 15 (fun h => q44) (Tropic.fork q13 16 (fun h => q45) fun h => q46)) (Tropic.fork q13 18 (fun h => q47) (Tropic.fork q13 19
                                            (fun h => q48) fun h => q40 ^ 2))))) (Tropic.fork q13 31 (Tropic.fork q13 25 (Tropic.fork q13 22 (Tropic.fork q13 21 (fun h => q49) fun h => q50) (Tropic.fork q13 23 (fun h => q21)
     (Tropic.fork q13 24 (fun h => q51) fun h => q53))) (Tropic.fork q13 28 (Tropic.fork q13 26 (fun h => Tropic.Op.pow q13 q53 2) (Tropic.fork q13 27 (fun h => q54) fun h => q55)) (Tropic.fork q13 29 (fun h => Tropic.Op.inv q13 q55)
     (Tropic.fork q13 30 (fun h => q56) fun h => q58)))) (Tropic.fork q13 36 (Tropic.fork q13 33 (Tropic.fork q13 32 (fun h => q59) fun h => q60) (Tropic.fork q13 34 (fun h => Tropic.Op.pow q13 q60 2) (Tropic.fork q13 35 (fun h => q61)
     fun h => q62))) (Tropic.fork q13 39 (Tropic.fork q13 37 (fun h => Tropic.Op.inv q13 q62) (Tropic.fork q13 38 (fun h => q63) fun h => q19)) (Tropic.fork q13 40 (fun h => q52) (Tropic.fork q13 41 (fun h => q66) fun h =>
     q16))))) } : (Tropic.Basis q13)) :) 7 (Tropic.Op.pow q13 q11 2) 133 rfl rfl
   have q124 := Tropic.Step.prod_nz q13 q11 q11 (Tropic.Op.pow q13 q11 2) (Tropic.Op.powTwo q13 q11) (Tropic.Step.cmp_link _ q68 _ _ q111 q38) (Tropic.Step.cmp_link _ q68 _ _ q111 q38)
   have q125 := Tropic.Mag.ofMul _ _ _ _ q122 _ _ q122 _ _ q123 (Tropic.Op.powTwo q13 q11) q124
   have q126 := Tropic.Mag.ofUnit _ _ q69 _ (Tropic.Mag.negUnit _ _ _ q125)
   have q127 := Tropic.Mag.ofUnit _ _ q69 _ (@Tropic.Mag.negUnit q13 _ _ (@Tropic.Mag.ofMul q13 _ q39 _ (@Tropic.spot_intro q13 _ 8 q39 133 rfl rfl) _ _ q123 _ _ (@Tropic.spot_intro q13 _ 4 _ 133 rfl rfl)
     (Tropic.Op.powSplit q13 q11 1 2) q121))
   let q130 := radius w.r q18
   let q132 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q12 }
   let q133 := Tropic.Step.one q132
   have q135 := fun (q131 : Tropic.Good q132 false false q133) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q131)
   have q137 := Tropic.spot_intro q132 ({ base := 7, env := Tropic.fork q132 0 (fun h => q133) (Tropic.fork q132 1 (fun h => q130) fun h => Tropic.Op.sub q132 q130 q133) }) 2 (Tropic.Op.sub q132 q130 q133) 7 rfl rfl
   have q138 := @Iff.mp (q130 ≤ 1) (Tropic.Good q132 true true (Tropic.Op.sub q132 q130 q133)) (Tropic.Op.leSub q132 q130 q133) (@And.right _ _ (@radius_range G _ q18))
   have q139 := Tropic.spot_intro q132 ({ base := 7, env := Tropic.fork q132 0 (fun h => q133) (Tropic.fork q132 1 (fun h => q130) fun h => Tropic.Op.sub q132 q130 q133) }) 0 q133 7 rfl rfl
   have q149 := Tropic.spot_intro q132 ({ base := 7, env := Tropic.fork q132 0 (fun h => q133) (Tropic.fork q132 1 (fun h => q130) fun h => Tropic.Op.sub q132 q130 q133) }) 1 q130 7 rfl rfl
   have q151 := Tropic.checked q132 ({ base := 7, env := Tropic.fork q132 0 (fun h => q133) (Tropic.fork q132 1 (fun h => q130) fun h => Tropic.Op.sub q132 q130 q133) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
   have q153 := fun (q129 : ¬Scale.Mod G q130) => have q145 := (fun (q142 : Tropic.Good q132 true true q130) => have q143 := (Tropic.Step.sign_zero q132 q130 (@And.left _ _ (@radius_range G _ q18)) q142 :); (Tropic.Step.cmp_z q132
     (Scale.v G) q130 q133 q129 q143 :) :); have q147 := (fun (q136 : ¬Tropic.Cmp q132 (Tropic.Step.two q132) q130 q133) => have q140 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
     (Tropic.Lin.ofSmall _ _ true _ true _ _ q139 q136) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofGood _ _ _ q130 _ _ _ q137 q138) :); have q141 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q132 _ _ q130 _
     (@Tropic.Lin.radd q132 _ _ _ (@Tropic.spot_intro q132 _ 2 _ 7 rfl rfl) q133 _ (@Tropic.spot_intro q132 _ 0 q133 7 rfl rfl) q130 _ (@Tropic.spot_intro q132 _ 1 q130 7 rfl rfl) (@Tropic.Op.subRow q132 q130 q133))) _ q140 :);
     (Tropic.Lin.finish q132 ({ base := 7, env := Tropic.fork q132 0 (fun h => q133) (Tropic.fork q132 1 (fun h => q130) fun h => Tropic.Op.sub q132 q130 q133) }) true q130 true (Tropic.Pack.spot (Nat.pow 7 1))
     (@Tropic.spot_intro q132 _ 1 q130 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q141 0 (@Tropic.checked q132 _ _ 7 rfl rfl) q145 :) :); have q148 := (Tropic.Step.cmp_z q132
     (Scale.v G) q130 q133 q129 :); have q150 := (Tropic.Mag.weak _ _ _ _ _ _ q149 _ _ q139 (Classical.byContradiction q147) q148 (Tropic.Mag.twoMark q132 (Scale.v G)) :);
     have q152 := (Tropic.Mag.forceOut _ _ _ _ _ _ q139 _ _ q149 q129 q135 _ q150 q151 :); (Tropic.Mag.finish _ _ q152 :)
   have q154 := Scale.res_mul (@mg G κ C V f w) (Classical.byContradiction q153)
   have q155 := @congrArg _ Prop _ _ (fun _a => _a ≤ q8) (Eq.symm q154)
   let q157 := gain w * q130
   let q158 := Scale.res G q157
   let q159 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (@Scale.R.val G 1000000)
   let q160 := Scale.R.val q158
   let q161 := Tropic.Op.sub q13 q160 q159
   let q162 := q157 - q160
   let q163 : (Tropic.Basis q13) := { base := 13, env := Tropic.fork q13 4 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q161) fun h => q159) (Tropic.fork q13 2 (fun h => q160) (Tropic.fork q13 3 (fun h => Tropic.Op.sub q13 q157 q159)
                                        fun h => q157))) (Tropic.fork q13 6 (Tropic.fork q13 5 (fun h => q162) fun h => q27) (Tropic.fork q13 7 (fun h => Tropic.Op.sub q13 q130 q27) (Tropic.fork q13 8 (fun h => q130) fun h => gain w))) }
   have q164 := Tropic.spot_intro q13 q163 3 (Tropic.Op.sub q13 q157 q159) 13 rfl rfl
   have q165 := Tropic.Lin.radd _ _ _ _ q164 _ _ (Tropic.spot_intro q13 q163 1 q159 13 rfl rfl) _ _ (Tropic.spot_intro q13 q163 4 q157 13 rfl rfl) (Tropic.Op.subRow q13 q157 q159)
   have q166 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q13 q163 5 q162 13 rfl rfl) _ _ (Tropic.spot_intro q13 q163 2 q160 13 rfl rfl) _ _ (Tropic.spot_intro q13 q163 4 q157 13 rfl rfl) (Tropic.Op.subRow q13 q157 q160)
   have q167 := Tropic.Lin.rzPlus _ _ _ q165 _ (Tropic.Lin.rzNeg _ _ _ q166)
   have q168 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q13 _ _ (@Tropic.Lin.radd q13 _ _ _ (@Tropic.spot_intro q13 _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q13 _ 1 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q13 _ 2 _ 13 rfl rfl)
     (@Tropic.Op.subRow q13 _ _))) _ q167
   let q169 : (NSA.Obj.El (fixed ℝ)) := 1000000
   have q170 := @congrArg _ Prop _ _ (fun _a => _a * q130 ≤ 1 / q169) (@gain.eq_1 G κ C V f w)
   have q171 := @div_eq_inv_mul (NSA.Obj.El (fixed ℝ)) CommGroupWithZero.toDivisionCommMonoid q130 (amp w)
   have q172 := @congrArg _ Prop _ _ (fun _a => _a ≤ 1 / q169) (Eq.symm q171)
   have q173 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   have q174 := @IsStrictOrderedRing.toMulPosStrictMono _ _ _ q173
   have q175 := @MulPosReflectLE.toMulPosReflectLT _ _ _ (@MulPosStrictMono.toMulPosReflectLE _ _ _ _ q174)
   have q176 := @div_le_iff₀ _ _ _ q175 (1 / q169) q130 _ (@And.left _ _ (@And.right _ _ (@tuning G κ C V f w)))
   have q177 := @congrArg _ Prop _ _ (fun _a => _a) (propext q176)
   have q178 := @div_eq_inv_mul (NSA.Obj.El (fixed ℝ)) CommGroupWithZero.toDivisionCommMonoid 1 q169
   have q179 := @mul_one (NSA.Obj.El (fixed ℝ)) instMulZeroOneClassOfSemiring.toMulOneClass (q169⁻¹)
   have q180 := @congrArg _ (NSA.Obj.El (fixed ℝ) → NSA.Obj.El (fixed ℝ)) _ _ HMul.hMul (Eq.trans q178 q179)
   have q181 := @congrArg _ Prop _ _ (LE.le q130) (congrFun' q180 (amp w))
   have q182 := @congrArg _ Prop _ _ (fun _a => min 1 (max 0 (toe w.r * flex q18)) ≤ _a / q169) (@And.left _ _ (@tuning G κ C V f w))
   have q183 := @mul_div_assoc (NSA.Obj.El (fixed ℝ)) instDivInvMonoidHy (toe w.r) (flex w.n) q169
   have q184 := @congrArg _ Prop _ _ (fun _a => min 1 (max 0 (toe w.r * flex q18)) ≤ _a) q183
   let q186 := flex w.n / q169
   let q187 := toe w.r * q186
   have q188 := Tropic.Op.flipMul q132 (flex w.n) (Tropic.Op.inv q132 q169) q186 (Tropic.Op.divRow q132 (flex w.n) q169)
   have q189 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q132 1000000)
   have q190 := Tropic.spot_intro q132 ({ base := 2000007, env := Tropic.fork q132 1 (Tropic.fork q132 0 (fun h => q186) fun h => flex w.n) (Tropic.fork q132 2 (fun h => Tropic.Op.sub q132 q57 (flex w.n)) fun h =>
     q57) }) 0 q186 2000007 rfl rfl
   have q191 := Tropic.spot_intro q132 ({ base := 2000007, env := Tropic.fork q132 1 (Tropic.fork q132 0 (fun h => q186) fun h => flex w.n) (Tropic.fork q132 2 (fun h => Tropic.Op.sub q132 q57 (flex w.n)) fun h => q57) }) 1
     (flex w.n) 2000007 rfl rfl
   have q192 := Tropic.Lin.rscale _ _ _ _ q190 _ _ q191 _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q188 q189)
   have q193 := Tropic.Lin.rzPlus _ _ _ q192 _ (@Tropic.Lin.radd q132 _ _ _ (@Tropic.spot_intro q132 _ 2 _ 2000007 rfl rfl) _ _ q191 q57 _ (@Tropic.spot_intro q132 _ 3 q57 2000007 rfl rfl) (@Tropic.Op.subRow q132 q57 _))
   have q194 := Tropic.spot_intro q132 ({ base := 2000007, env := Tropic.fork q132 1 (Tropic.fork q132 0 (fun h => q186) fun h => flex w.n) (Tropic.fork q132 2 (fun h => Tropic.Op.sub q132 q57 (flex w.n)) fun h =>
     q57) }) 3 q57 2000007 rfl rfl
   have q195 := Tropic.Lin.ofGood _ _ true q186 false _ _ q194 (trop_hnatCast w.n)
   have q196 := Tropic.spot_intro q132 ({ base := 2000007, env := Tropic.fork q132 1 (Tropic.fork q132 0 (fun h => q186) fun h => flex w.n) (Tropic.fork q132 2 (fun h => Tropic.Op.sub q132 q57 (flex w.n)) fun h => q57) }) 2
     (Tropic.Op.sub q132 q57 (flex w.n)) 2000007 rfl rfl
   have q197 := @Iff.mp _ (Tropic.Good q132 true true (Tropic.Op.sub q132 q57 (flex w.n))) (Tropic.Op.leSub q132 q57 (flex w.n)) (flex_ge w.n)
   have q198 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 2000007 3)) q195 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2000007 2))) (Tropic.Lin.ofGood _ _ _ q186 _ _ _ q196 q197)
   have q199 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q186 _ q193) _ q198
   let q202 := Scale.R.val w.r
   let q203 := min 1 q202
   let q204 := q203 / q15
   have q208 := fun (q206 : ¬Tropic.Good q13 true false q16) => @Iff.mp (0 < q15) (¬Tropic.Good q13 true true q15) (Tropic.Op.ltNot q13 q14 q15) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _ (Tropic.Step.inv_good q13 q15 q16 rfl true true)
     (@Tropic.Step.sign_cover q13 q16 q206))
   let q211 : (Tropic.Basis q13) := { base := 7, env := Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => Tropic.Op.sub q13 q202 q203) fun h => q203) (Tropic.fork q13 2 (fun h => q202) (Tropic.fork q13 3 (fun h => Tropic.Op.sub q13 q27 q203)
     fun h => q27)) }
   have q216 := fun (q214 : ¬Tropic.Good q13 true false q27) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q214)
   have q217 := Tropic.Lin.ofGood _ _ _ q203 _ _ _ (Tropic.spot_intro q13 q211 4 q27 7 rfl rfl) (Classical.byContradiction q216)
   have q231 := Iff.mp (@RTrop.lt G 0 w.r) (Raw.pos (@raw G κ C V f w))
   have q232 := @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q202) (¬Tropic.Good q13 true true q202) (Tropic.Op.ltNot q13 q14 q202) q231
   have q234 := fun (q201 : ¬0 ≤ q204) => have q210 := (fun (q205 : Tropic.Good q13 true false q203) => have q209 := (Tropic.Step.prod_sign q13 q203 q16 q204 (Tropic.Op.divRow q13 q203 q15) false false q205
     (Classical.byContradiction q208) :); (q201 q209 :) :); have q212 := (Tropic.Lin.ofGood _ _ true q202 true _ _ (Tropic.spot_intro q13 q211 1 q203 7 rfl rfl) (Tropic.Step.sign_cover _ _ q210) :); have q222 := (fun
     (q213 : ¬Tropic.Cmp q13 q68 q203 (Tropic.Op.sub q13 q27 q203)) => have q218 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q13 q211 3 _ 7 rfl rfl) q213 :); have q219 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 7 4)) q217 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q218 :); have q220 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q13 q211 _ q203 _ (@Tropic.Lin.radd q13 q211 _ _
     (@Tropic.spot_intro q13 q211 3 _ 7 rfl rfl) q203 _ (Tropic.spot_intro q13 q211 1 q203 7 rfl rfl) q27 _ (@Tropic.spot_intro q13 q211 4 q27 7 rfl rfl) (@Tropic.Op.subRow q13 q27 q203))) _ q219 :);
     (Tropic.Lin.finish q13 q211 true q203 false (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.spot_intro q13 q211 1 q203 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot
     (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q220 0 (@Tropic.checked q13 q211 _ 7 rfl rfl) q210 :) :);
     have q225 := (fun (q223 : Tropic.Good q13 false false q203) => have q224 := (Tropic.Step.prod_sign q13 q203 q16 q204 (Tropic.Op.divRow q13 q203 q15) false false (Tropic.Step.of_zero q13 q203 false q223)
     (Classical.byContradiction q208) :); (q201 q224 :) :); have q226 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q222) q225 :); have q227 := (Tropic.Step.of_zero _ (Tropic.Op.sub q13 q202 q203) true
     (Tropic.Op.minComp _ _ _ q226) :); have q228 := (Tropic.Lin.ofGood _ _ _ q202 _ _ _ (@Tropic.spot_intro q13 q211 0 _ 7 rfl rfl) q227 :); have q229 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q212
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q228 :); have q230 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q13 _ _ q202 _ (@Tropic.Lin.radd q13 _ _ _ (@Tropic.spot_intro q13 _ 0 _ 7 rfl rfl) q203 _
     (@Tropic.spot_intro q13 _ 1 q203 7 rfl rfl) q202 _ (@Tropic.spot_intro q13 _ 2 q202 7 rfl rfl) (@Tropic.Op.subRow q13 q202 q203))) _ q229 :);
     (Tropic.Lin.finish q13 q211 true q202 true (Tropic.Pack.spot (Nat.pow 7 2)) (@Tropic.spot_intro q13 _ 2 q202 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot
        (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) q230 0
        (@Tropic.checked q13 q211 _ 7 rfl rfl) q232 :)
   have q235 := @id (0 ≤ toe w.r) (Classical.byContradiction q234)
   have q239 := fun (q185 : ¬0 ≤ q187) => have q237 := (fun (q200 : Tropic.Good q132 true false q186) => have q236 := (Tropic.Step.prod_sign q132 (toe w.r) q186 q187 rfl false false q235 q200 :); (q185 q236 :) :);
     (Tropic.Lin.finish q132 ({ base := 2000007, env := Tropic.fork q132 1 (Tropic.fork q132 0 (fun h => q186) fun h => flex w.n) (Tropic.fork q132 2 (fun h => Tropic.Op.sub q132 q57 (flex w.n)) fun h => q57) }) true q186 false
        (Tropic.Pack.spot (Nat.pow 2000007 0)) (@Tropic.spot_intro q132 _ 0 q186 2000007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2000007 0)) 1000000) (Tropic.Pack.swap
        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2000007 1)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2000007 2)) (Tropic.Pack.spot (Nat.pow 2000007 1))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 2000007 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2000007 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2000007 2))))) q199 999999 (@Tropic.checked q132 _ _ 2000007 rfl rfl) q237 :)
   have q240 := @IsOrderedRing.toPosMulMono _ _ _ (@IsStrictOrderedRing.toIsOrderedRing _ _ _ q173)
   have q241 := @le_div_iff₀ _ _ _ q175 (flex q18) (flex w.n) _ (by positivity : (0 < q169))
   have q242 := @mul_le_mul_of_nonneg_left _ _ _ _ _ _ _ q240 (Iff.mpr q241 (flex_div w.n)) q235
   have q243 := @min_le_of_right_le _ _ _ 1 _ (max_le (Classical.byContradiction q239) q242)
   have q244 := @id (q130 ≤ amp w / q169) (Eq.mpr (id q182) (Eq.mpr (id q184) q243))
   have q245 := Eq.mp (@congrArg _ Prop _ _ _ (@div_eq_inv_mul _ _ _ q169)) q244
   have q246 := Eq.mpr (id q172) (Eq.mpr (id q177) (Eq.mpr (id q181) q245))
   have q247 := @Iff.mp (q157 ≤ 1 / q169) (Tropic.Good q13 true true (Tropic.Op.sub q13 q157 q159)) (Tropic.Op.leSub q13 q157 q159) (Eq.mpr (id q170) q246)
   have q253 := Tropic.Op.scaleMul _ _ _ q159 _ _ (Tropic.Op.divRow q13 q27 q169) (Tropic.Op.oneRow q13)
   have q254 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q13 1000000)
   have q256 := fun (q252 : Tropic.Good q13 false false q159) => Tropic.Op.scalePos q13 q159 999999 0 (Tropic.Op.chain _ q159 _ 1 1 _ _ q253 q254) (Tropic.Step.of_zero q13 q159 true q252)
   have q257 := Tropic.Step.cmp_link q13 (Scale.v G) q159 q27 (@Scale.R.mod G q8) q256
   have q258 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q13 q163 6 q27 13 rfl rfl)
   have q259 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q258)
   have q267 := Tropic.spot_intro q13 q163 7 (Tropic.Op.sub q13 q130 q27) 13 rfl rfl
   have q268 := @Iff.mp (q130 ≤ 1) (Tropic.Good q13 true true (Tropic.Op.sub q13 q130 q27)) (Tropic.Op.leSub q13 q130 q27) (@And.right _ _ (@radius_range G _ q18))
   let q294 := Scale.R.val q8
   have q314 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q13 q163 _ (@Tropic.Lin.radd q13 q163 q161 _ (Tropic.spot_intro q13 q163 0 q161 13 rfl rfl) q159 _ (Tropic.spot_intro q13 q163 1 q159 13 rfl rfl) q160 _
     (Tropic.spot_intro q13 q163 2 q160 13 rfl rfl) (@Tropic.Op.subRow q13 q160 q159))) _ (Tropic.Lin.rzNeg _ _ _ q166)
   have q326 := Tropic.Op.scalePos q13 q159 999999 0 (Tropic.Op.chain _ q159 _ 1 1 _ _ q253 q254)
   have q336 := fun (q156 : ¬q158 ≤ q8) => have q289 := (fun (q287 : Tropic.Good q13 true true q161) => q156 (@Iff.mpr _ _ (@RTrop.le G q158 q8) (@Iff.mpr _ _ (@Tropic.Op.leSub q13 q160 q159) q287)) :); have q291 := (fun
     (q286 : ¬Tropic.Promo q13 false q161 q162) => Tropic.Lin.finish q13 q163 true q161 true (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.spot_intro q13 q163 0 q161 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 2)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.spot (Nat.pow 13 5)))) (@Tropic.Lin.plus q13 q163 _ q161 _
     (Tropic.Lin.ofZero _ _ true q161 _ q168) _ (@Tropic.Lin.plus q13 q163 _ q161 _ (Tropic.Lin.ofGood _ _ _ q161 _ _ _ q164 q247) _ (@Tropic.Lin.ofNotPromo q13 q163 q161 _ q162 _ (Tropic.spot_intro q13 q163 5 q162 13 rfl rfl) q286))) 0
     (@Tropic.checked q13 q163 _ 13 rfl rfl) q289 :); have q292 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q291) :); have q296 := (fun (q293 : Tropic.Good q13 false false q161) => have q295 := (@Iff.mpr (q160 ≤ q294)
     (Tropic.Good q13 true true q161) (Tropic.Op.leSub q13 q160 q159) (Tropic.Step.of_zero _ _ true q293) :); (q156 (Iff.mpr (@RTrop.le G q158 q8) q295) :) :); have q301 := (fun (q298 : q160 = q294) =>
     have q299 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q13 q160 q159) q298) :); have q300 := (@Iff.mpr (q160 ≤ q294) (Tropic.Good q13 true true q161) (Tropic.Op.leSub q13 q160 q159) q299 :); (q156 (Iff.mpr
     (@RTrop.le G q158 q8) q300) :) :); have q302 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q158 q8) (Iff.mpr (@Iff.refl _) q301) :); have q304 := (fun (q297 : ¬Tropic.Cmp q13 (Scale.v G) q27 q161) => @Iff.mp _ (¬¬Grow (Scale.v G) 1
     (q160 - q294)) (@Iff.refl _) q302 (@Iff.mpr _ _ (@Iff.refl _) q297) :); have q305 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q163 6 q27 13 rfl rfl) _ _ (Tropic.spot_intro q13 q163 0 q161 13 rfl rfl)
     (Classical.byContradiction q304) q257 (Tropic.Mag.rootMark q13 (Scale.v G)) :); have q306 := (Tropic.Mag.weak _ _ _ q68 _ _ (Tropic.spot_intro q13 q163 0 q161 13 rfl rfl) _ _ (Tropic.spot_intro q13 q163 5 q162 13 rfl rfl) q292 q296
     (Tropic.Mag.twoMark q13 (Scale.v G)) :); have q308 := (fun (q250 : ¬Tropic.Good q13 false false q157) => have q260 := (Tropic.Mag.plus _ _ _ _ q259 _ (@Tropic.Mag.ofUnit q13 q163 _ _ (@Tropic.Mag.ofMul q13 q163 _ _
     (@Tropic.spot_intro q13 q163 9 _ 13 rfl rfl) q130 _ (@Tropic.spot_intro q13 q163 8 q130 13 rfl rfl) q157 _ (Tropic.spot_intro q13 q163 4 q157 13 rfl rfl) rfl q250)) :); have q263 := (fun (q261 : Tropic.Good q13 false false (gain w)) =>
     have q262 := (Tropic.Step.prod_left q13 (gain w) q130 q157 rfl q261 :); (q250 q262 :) :); have q264 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q163 9 (gain w) 13 rfl rfl) _ _ (Tropic.spot_intro q13 q163 6 q27 13 rfl rfl)
     (@mg G κ C V f w) q263 (Tropic.Mag.rootMark q13 (Scale.v G)) :); have q274 := (fun (q271 : Tropic.Good q13 true true q130) => have q272 := (Tropic.Step.sign_zero q13 q130 (@And.left _ _ (@radius_range G _ q18)) q271 :);
     have q273 := (Tropic.Step.prod_right q13 (gain w) q130 q157 rfl q272 :); (q250 q273 :) :); have q276 := (fun (q265 : ¬Tropic.Cmp q13 q68 q130 q27) => have q266 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q13 q163 6 q27 13 rfl rfl) q265 :); have q269 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) q266 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7)))
     (Tropic.Lin.ofGood _ _ _ q130 _ _ _ q267 q268) :); have q270 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q13 q163 _ q130 _ (@Tropic.Lin.radd q13 q163 _ _ (@Tropic.spot_intro q13 q163 7 _ 13 rfl rfl) q27 _
     (Tropic.spot_intro q13 q163 6 q27 13 rfl rfl) q130 _ (Tropic.spot_intro q13 q163 8 q130 13 rfl rfl) (@Tropic.Op.subRow q13 q130 q27))) _ q269 :); (Tropic.Lin.finish q13 q163 true q130 true (Tropic.Pack.spot (Nat.pow 13 8))
     (Tropic.spot_intro q13 q163 8 q130 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))) q270 0 (@Tropic.checked q13 q163 _ 13 rfl rfl) q274 :) :); have q279 := (fun
     (q277 : Tropic.Good q13 false false q130) => have q278 := (Tropic.Step.prod_right q13 (gain w) q130 q157 rfl q277 :); (q250 q278 :) :); have q280 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q163 8 q130 13 rfl rfl) _ _
     (Tropic.spot_intro q13 q163 6 q27 13 rfl rfl) (Classical.byContradiction q276) q279 (Tropic.Mag.twoMark q13 (Scale.v G)) :); have q281 := (Tropic.Mag.plus _ _ _ _ q260 _ (Tropic.Mag.plus _ _ _ _ q264 _ q280) :); have q283 := (fun
     (q251 : ¬Tropic.Cmp q13 (Scale.v G) q157 q27) => have q282 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q163 6 q27 13 rfl rfl) _ _ (Tropic.spot_intro q13 q163 4 q157 13 rfl rfl) q251 q257 _ q281
     (@Tropic.checked q13 q163 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q282 :) :); have q284 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q157) (Classical.byContradiction q283) :); have q285 := (@Iff.mp _ (¬Tropic.Cmp q13
     (Scale.v G) q27 q162) (@Iff.refl _) q284 :); have q307 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q163 5 q162 13 rfl rfl) _ _ (Tropic.spot_intro q13 q163 6 q27 13 rfl rfl) q285
     (Tropic.Step.cmp_link _ q68 _ _ q292 q296) _ (Tropic.Mag.plus _ _ _ _ q305 _ q306) (@Tropic.checked q13 q163 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q307 :) :); have q310 := (fun (q249 : ¬Tropic.Cmp q13 (Scale.v G) q157 q27) =>
     Tropic.Step.cmp_z _ _ _ _ q249 (Classical.byContradiction q308) :); have q311 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q157) (Classical.byContradiction q310) :); have q312 := (@Iff.mp _ (¬Tropic.Cmp q13 (Scale.v G) q27 q162)
     (@Iff.refl _) q311 :); have q317 := (fun (q315 : ¬Tropic.Good q13 true false q161) => q156 (@Iff.mpr _ _ (@RTrop.le G q158 q8) (@Iff.mpr _ _ (Tropic.Op.leSub q13 q160 q159) (@Tropic.Step.sign_cover q13 q161 q315))) :);
     have q318 := (Tropic.Lin.ofGood _ _ _ q159 _ _ _ (Tropic.spot_intro q13 q163 0 q161 13 rfl rfl) (Classical.byContradiction q317) :); have q319 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q159 _ q314) (Tropic.Pack.spot
     (Nat.pow 13 0)) q318 :); have q321 := (Tropic.Step.of_zero q13 q157 true (Classical.byContradiction q308) :); have q322 := (fun (q320 : Tropic.Promo q13 true q159 q157) => Tropic.Step.promo_sign _ _ _ _ q320 q321 :);
     have q323 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q13 q163 4 q157 13 rfl rfl) q322 :); have q328 := (fun (q313 : ¬Tropic.Promo q13 false q159 q162) => have q324 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q13 q163 5 q162 13 rfl rfl) q313 :); have q325 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) q323 (Tropic.Pack.spot (Nat.pow 13 5)) q324 :);
     (Tropic.Lin.finish q13 q163 true q159 true (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q13 q163 1 q159 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot
     (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.spot (Nat.pow 13 5))))
     (Tropic.Lin.plus _ _ _ _ _ q319 _ q325) 0 (@Tropic.checked q13 q163 _ 13 rfl rfl) q326 :) :); have q329 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q328) :); have q331 := (fun
     (q248 : Tropic.Promo q13 false q161 q162) => have q330 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q163 5 q162 13 rfl rfl) _ _ (Tropic.spot_intro q13 q163 6 q27 13 rfl rfl) q312
     (Tropic.Step.cmp_link _ q68 _ _ q329 q256) _ (@Tropic.Mag.plus q13 q163 _ _ q305 _ (@Tropic.Mag.weak q13 q163 _ q68 q161 _ (Tropic.spot_intro q13 q163 0 q161 13 rfl rfl) q162 _ (Tropic.spot_intro q13 q163 5 q162 13 rfl rfl)
     (@Tropic.Step.promo_cmp q13 q161 q162 _ q248) q296 (Tropic.Mag.twoMark q13 (Scale.v G)))) (@Tropic.checked q13 q163 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q330 :) :); have q332 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q13 q163 5 q162 13 rfl rfl) q331 :); have q333 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Lin.ofGood _ _ _ q161 _ _ _ q164 q247) (Tropic.Pack.spot
     (Nat.pow 13 5)) q332 :); have q334 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q161 _ q168) _ q333 :);
     (Tropic.Lin.finish q13 q163 true q161 true (Tropic.Pack.spot (Nat.pow 13 0)) (@Tropic.spot_intro q13 _ 0 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 1)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 13 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.spot (Nat.pow 13 5)))) q334 0 (@Tropic.checked q13 q163 _ 13 rfl rfl) q289 :)
   have q337 := Eq.mpr (id q155) (Classical.byContradiction q336)
   have q338 := zoom_fee _ S _ _ (@id (ampR w * Scale.res G q130 ≤ q8) q337)
   have q344 := Tropic.spot_intro q13 (({ base := 133, env := Tropic.fork q13 20 (Tropic.fork q13 9 (Tropic.fork q13 4 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q27) fun h => q15) (Tropic.fork q13 2 (fun h => Tropic.Step.cost q13 q15)
                                            (Tropic.fork q13 3 (fun h => q36) fun h => q11 ^ 3))) (Tropic.fork q13 6 (Tropic.fork q13 5 (fun h => q9) fun h => q11) (Tropic.fork q13 7 (fun h => Tropic.Op.pow q13 q11 2) (Tropic.fork q13 8
                                            (fun h => q39) fun h => q40)))) (Tropic.fork q13 14 (Tropic.fork q13 11 (Tropic.fork q13 10 (fun h => Tropic.Op.inv q13 q40) fun h => q41) (Tropic.fork q13 12 (fun h => q42) (Tropic.fork q13 13
                                            (fun h => q43) fun h => q10))) (Tropic.fork q13 17 (Tropic.fork q13 15 (fun h => q44) (Tropic.fork q13 16 (fun h => q45) fun h => q46)) (Tropic.fork q13 18 (fun h => q47) (Tropic.fork q13 19
                                            (fun h => q48) fun h => q40 ^ 2))))) (Tropic.fork q13 31 (Tropic.fork q13 25 (Tropic.fork q13 22 (Tropic.fork q13 21 (fun h => q49) fun h => q50) (Tropic.fork q13 23 (fun h => q21)
     (Tropic.fork q13 24 (fun h => q51) fun h => q53))) (Tropic.fork q13 28 (Tropic.fork q13 26 (fun h => Tropic.Op.pow q13 q53 2) (Tropic.fork q13 27 (fun h => q54) fun h => q55)) (Tropic.fork q13 29 (fun h => Tropic.Op.inv q13 q55)
     (Tropic.fork q13 30 (fun h => q56) fun h => q58)))) (Tropic.fork q13 36 (Tropic.fork q13 33 (Tropic.fork q13 32 (fun h => q59) fun h => q60) (Tropic.fork q13 34 (fun h => Tropic.Op.pow q13 q60 2) (Tropic.fork q13 35 (fun h => q61)
     fun h => q62))) (Tropic.fork q13 39 (Tropic.fork q13 37 (fun h => Tropic.Op.inv q13 q62) (Tropic.fork q13 38 (fun h => q63) fun h => q19)) (Tropic.fork q13 40 (fun h => q52) (Tropic.fork q13 41 (fun h => q66) fun h =>
     q16))))) } : (Tropic.Basis q13)) :) 9 q40 133 rfl rfl
   have q345 := Tropic.spot_intro q13 (({ base := 133, env := Tropic.fork q13 20 (Tropic.fork q13 9 (Tropic.fork q13 4 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q27) fun h => q15) (Tropic.fork q13 2 (fun h => Tropic.Step.cost q13 q15)
                                            (Tropic.fork q13 3 (fun h => q36) fun h => q11 ^ 3))) (Tropic.fork q13 6 (Tropic.fork q13 5 (fun h => q9) fun h => q11) (Tropic.fork q13 7 (fun h => Tropic.Op.pow q13 q11 2) (Tropic.fork q13 8
                                            (fun h => q39) fun h => q40)))) (Tropic.fork q13 14 (Tropic.fork q13 11 (Tropic.fork q13 10 (fun h => Tropic.Op.inv q13 q40) fun h => q41) (Tropic.fork q13 12 (fun h => q42) (Tropic.fork q13 13
                                            (fun h => q43) fun h => q10))) (Tropic.fork q13 17 (Tropic.fork q13 15 (fun h => q44) (Tropic.fork q13 16 (fun h => q45) fun h => q46)) (Tropic.fork q13 18 (fun h => q47) (Tropic.fork q13 19
                                            (fun h => q48) fun h => q40 ^ 2))))) (Tropic.fork q13 31 (Tropic.fork q13 25 (Tropic.fork q13 22 (Tropic.fork q13 21 (fun h => q49) fun h => q50) (Tropic.fork q13 23 (fun h => q21)
     (Tropic.fork q13 24 (fun h => q51) fun h => q53))) (Tropic.fork q13 28 (Tropic.fork q13 26 (fun h => Tropic.Op.pow q13 q53 2) (Tropic.fork q13 27 (fun h => q54) fun h => q55)) (Tropic.fork q13 29 (fun h => Tropic.Op.inv q13 q55)
     (Tropic.fork q13 30 (fun h => q56) fun h => q58)))) (Tropic.fork q13 36 (Tropic.fork q13 33 (Tropic.fork q13 32 (fun h => q59) fun h => q60) (Tropic.fork q13 34 (fun h => Tropic.Op.pow q13 q60 2) (Tropic.fork q13 35 (fun h => q61)
     fun h => q62))) (Tropic.fork q13 39 (Tropic.fork q13 37 (fun h => Tropic.Op.inv q13 q62) (Tropic.fork q13 38 (fun h => q63) fun h => q19)) (Tropic.fork q13 40 (fun h => q52) (Tropic.fork q13 41 (fun h => q66) fun h =>
     q16))))) } : (Tropic.Basis q13)) :) 10 (Tropic.Op.inv q13 q40) 133 rfl rfl
   have q357 := Tropic.spot_intro q13 (({ base := 133, env := Tropic.fork q13 20 (Tropic.fork q13 9 (Tropic.fork q13 4 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q27) fun h => q15) (Tropic.fork q13 2 (fun h => Tropic.Step.cost q13 q15)
                                            (Tropic.fork q13 3 (fun h => q36) fun h => q11 ^ 3))) (Tropic.fork q13 6 (Tropic.fork q13 5 (fun h => q9) fun h => q11) (Tropic.fork q13 7 (fun h => Tropic.Op.pow q13 q11 2) (Tropic.fork q13 8
                                            (fun h => q39) fun h => q40)))) (Tropic.fork q13 14 (Tropic.fork q13 11 (Tropic.fork q13 10 (fun h => Tropic.Op.inv q13 q40) fun h => q41) (Tropic.fork q13 12 (fun h => q42) (Tropic.fork q13 13
                                            (fun h => q43) fun h => q10))) (Tropic.fork q13 17 (Tropic.fork q13 15 (fun h => q44) (Tropic.fork q13 16 (fun h => q45) fun h => q46)) (Tropic.fork q13 18 (fun h => q47) (Tropic.fork q13 19
                                            (fun h => q48) fun h => q40 ^ 2))))) (Tropic.fork q13 31 (Tropic.fork q13 25 (Tropic.fork q13 22 (Tropic.fork q13 21 (fun h => q49) fun h => q50) (Tropic.fork q13 23 (fun h => q21)
     (Tropic.fork q13 24 (fun h => q51) fun h => q53))) (Tropic.fork q13 28 (Tropic.fork q13 26 (fun h => Tropic.Op.pow q13 q53 2) (Tropic.fork q13 27 (fun h => q54) fun h => q55)) (Tropic.fork q13 29 (fun h => Tropic.Op.inv q13 q55)
     (Tropic.fork q13 30 (fun h => q56) fun h => q58)))) (Tropic.fork q13 36 (Tropic.fork q13 33 (Tropic.fork q13 32 (fun h => q59) fun h => q60) (Tropic.fork q13 34 (fun h => Tropic.Op.pow q13 q60 2) (Tropic.fork q13 35 (fun h => q61)
     fun h => q62))) (Tropic.fork q13 39 (Tropic.fork q13 37 (fun h => Tropic.Op.inv q13 q62) (Tropic.fork q13 38 (fun h => q63) fun h => q19)) (Tropic.fork q13 40 (fun h => q52) (Tropic.fork q13 41 (fun h => q66) fun h =>
     q16))))) } : (Tropic.Basis q13)) :) 12 q42 133 rfl rfl
   have q358 := Tropic.spot_intro q13 (({ base := 133, env := Tropic.fork q13 20 (Tropic.fork q13 9 (Tropic.fork q13 4 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q27) fun h => q15) (Tropic.fork q13 2 (fun h => Tropic.Step.cost q13 q15)
                                            (Tropic.fork q13 3 (fun h => q36) fun h => q11 ^ 3))) (Tropic.fork q13 6 (Tropic.fork q13 5 (fun h => q9) fun h => q11) (Tropic.fork q13 7 (fun h => Tropic.Op.pow q13 q11 2) (Tropic.fork q13 8
                                            (fun h => q39) fun h => q40)))) (Tropic.fork q13 14 (Tropic.fork q13 11 (Tropic.fork q13 10 (fun h => Tropic.Op.inv q13 q40) fun h => q41) (Tropic.fork q13 12 (fun h => q42) (Tropic.fork q13 13
                                            (fun h => q43) fun h => q10))) (Tropic.fork q13 17 (Tropic.fork q13 15 (fun h => q44) (Tropic.fork q13 16 (fun h => q45) fun h => q46)) (Tropic.fork q13 18 (fun h => q47) (Tropic.fork q13 19
                                            (fun h => q48) fun h => q40 ^ 2))))) (Tropic.fork q13 31 (Tropic.fork q13 25 (Tropic.fork q13 22 (Tropic.fork q13 21 (fun h => q49) fun h => q50) (Tropic.fork q13 23 (fun h => q21)
     (Tropic.fork q13 24 (fun h => q51) fun h => q53))) (Tropic.fork q13 28 (Tropic.fork q13 26 (fun h => Tropic.Op.pow q13 q53 2) (Tropic.fork q13 27 (fun h => q54) fun h => q55)) (Tropic.fork q13 29 (fun h => Tropic.Op.inv q13 q55)
     (Tropic.fork q13 30 (fun h => q56) fun h => q58)))) (Tropic.fork q13 36 (Tropic.fork q13 33 (Tropic.fork q13 32 (fun h => q59) fun h => q60) (Tropic.fork q13 34 (fun h => Tropic.Op.pow q13 q60 2) (Tropic.fork q13 35 (fun h => q61)
     fun h => q62))) (Tropic.fork q13 39 (Tropic.fork q13 37 (fun h => Tropic.Op.inv q13 q62) (Tropic.fork q13 38 (fun h => q63) fun h => q19)) (Tropic.fork q13 40 (fun h => q52) (Tropic.fork q13 41 (fun h => q66) fun h =>
     q16))))) } : (Tropic.Basis q13)) :) 13 q43 133 rfl rfl
   let q364 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q52 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))
   let q365 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q364
   let q366 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q90 q365
   have q367 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) q365 q90
   have q368 := Tropic.X.NF.add _ q52 q27 q53 _ _ _ rfl (Tropic.X.NF.atom q13 q52) (Tropic.X.NF.one q13) q367
   have q369 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q364 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q370 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q97 q369 q99
   have q372 := Tropic.X.D.good q13 true q27 false q52 q365 (Tropic.X.NF.atom q13 q52) (Cash.NSARules.nat_nonneg (HFinset.card S))
   have q373 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q369 q105
   have q376 := fun (q363 : ¬Tropic.Promo q13 true q27 q53) => have q371 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q13 q27 true q53 q366 q368 q363) q370 :); have q374 := (Tropic.X.D.doneNeg _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q372 q371 q373) (Tropic.X.NF.one q13) q107 :); (Tropic.Step.cmp_link q13 q2 q36 q27 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q37) (Tropic.Step.sign_zero _ _ q93 q374) :)
   have q378 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q13 _ q69 _ (@Tropic.Mag.ofUnit q13 _ q69 _ (@Tropic.Mag.ofOne q13 _ _ q79)) 3) _ q126
   have q385 := Tropic.spot_intro q13 (({ base := 133, env := Tropic.fork q13 20 (Tropic.fork q13 9 (Tropic.fork q13 4 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q27) fun h => q15) (Tropic.fork q13 2 (fun h => Tropic.Step.cost q13 q15)
                                            (Tropic.fork q13 3 (fun h => q36) fun h => q11 ^ 3))) (Tropic.fork q13 6 (Tropic.fork q13 5 (fun h => q9) fun h => q11) (Tropic.fork q13 7 (fun h => Tropic.Op.pow q13 q11 2) (Tropic.fork q13 8
                                            (fun h => q39) fun h => q40)))) (Tropic.fork q13 14 (Tropic.fork q13 11 (Tropic.fork q13 10 (fun h => Tropic.Op.inv q13 q40) fun h => q41) (Tropic.fork q13 12 (fun h => q42) (Tropic.fork q13 13
                                            (fun h => q43) fun h => q10))) (Tropic.fork q13 17 (Tropic.fork q13 15 (fun h => q44) (Tropic.fork q13 16 (fun h => q45) fun h => q46)) (Tropic.fork q13 18 (fun h => q47) (Tropic.fork q13 19
                                            (fun h => q48) fun h => q40 ^ 2))))) (Tropic.fork q13 31 (Tropic.fork q13 25 (Tropic.fork q13 22 (Tropic.fork q13 21 (fun h => q49) fun h => q50) (Tropic.fork q13 23 (fun h => q21)
     (Tropic.fork q13 24 (fun h => q51) fun h => q53))) (Tropic.fork q13 28 (Tropic.fork q13 26 (fun h => Tropic.Op.pow q13 q53 2) (Tropic.fork q13 27 (fun h => q54) fun h => q55)) (Tropic.fork q13 29 (fun h => Tropic.Op.inv q13 q55)
     (Tropic.fork q13 30 (fun h => q56) fun h => q58)))) (Tropic.fork q13 36 (Tropic.fork q13 33 (Tropic.fork q13 32 (fun h => q59) fun h => q60) (Tropic.fork q13 34 (fun h => Tropic.Op.pow q13 q60 2) (Tropic.fork q13 35 (fun h => q61)
     fun h => q62))) (Tropic.fork q13 39 (Tropic.fork q13 37 (fun h => Tropic.Op.inv q13 q62) (Tropic.fork q13 38 (fun h => q63) fun h => q19)) (Tropic.fork q13 40 (fun h => q52) (Tropic.fork q13 41 (fun h => q66) fun h =>
     q16))))) } : (Tropic.Basis q13)) :) 11 q41 133 rfl rfl
   have q386 := Tropic.spot_intro q13 (({ base := 133, env := Tropic.fork q13 20 (Tropic.fork q13 9 (Tropic.fork q13 4 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q27) fun h => q15) (Tropic.fork q13 2 (fun h => Tropic.Step.cost q13 q15)
                                            (Tropic.fork q13 3 (fun h => q36) fun h => q11 ^ 3))) (Tropic.fork q13 6 (Tropic.fork q13 5 (fun h => q9) fun h => q11) (Tropic.fork q13 7 (fun h => Tropic.Op.pow q13 q11 2) (Tropic.fork q13 8
                                            (fun h => q39) fun h => q40)))) (Tropic.fork q13 14 (Tropic.fork q13 11 (Tropic.fork q13 10 (fun h => Tropic.Op.inv q13 q40) fun h => q41) (Tropic.fork q13 12 (fun h => q42) (Tropic.fork q13 13
                                            (fun h => q43) fun h => q10))) (Tropic.fork q13 17 (Tropic.fork q13 15 (fun h => q44) (Tropic.fork q13 16 (fun h => q45) fun h => q46)) (Tropic.fork q13 18 (fun h => q47) (Tropic.fork q13 19
                                            (fun h => q48) fun h => q40 ^ 2))))) (Tropic.fork q13 31 (Tropic.fork q13 25 (Tropic.fork q13 22 (Tropic.fork q13 21 (fun h => q49) fun h => q50) (Tropic.fork q13 23 (fun h => q21)
     (Tropic.fork q13 24 (fun h => q51) fun h => q53))) (Tropic.fork q13 28 (Tropic.fork q13 26 (fun h => Tropic.Op.pow q13 q53 2) (Tropic.fork q13 27 (fun h => q54) fun h => q55)) (Tropic.fork q13 29 (fun h => Tropic.Op.inv q13 q55)
     (Tropic.fork q13 30 (fun h => q56) fun h => q58)))) (Tropic.fork q13 36 (Tropic.fork q13 33 (Tropic.fork q13 32 (fun h => q59) fun h => q60) (Tropic.fork q13 34 (fun h => Tropic.Op.pow q13 q60 2) (Tropic.fork q13 35 (fun h => q61)
     fun h => q62))) (Tropic.fork q13 39 (Tropic.fork q13 37 (fun h => Tropic.Op.inv q13 q62) (Tropic.fork q13 38 (fun h => q63) fun h => q19)) (Tropic.fork q13 40 (fun h => q52) (Tropic.fork q13 41 (fun h => q66) fun h =>
     q16))))) } : (Tropic.Basis q13)) :) 17 q46 133 rfl rfl
   have q394 := fun (q392 : Tropic.Good q13 false false q16) => @Iff.mp (0 < q15) (¬Tropic.Good q13 true true q15) (Tropic.Op.ltNot q13 q14 q15) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _ (Tropic.Step.inv_good q13 q15 q16 rfl true true)
     (@Tropic.Step.of_zero q13 q16 _ q392))
   have q399 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q376)
   have q400 := Tropic.Op.aliasEq _ _ _ (Tropic.Op.powOne q13 q53)
   have q401 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q364
   have q402 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q401 rfl
   have q403 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q90 q365
   have q404 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q89 q402 q403
   have q405 := Tropic.X.NF.scale q13 q53 q54 q366 q366 0 1 0 0 rfl q400 q368 q404
   have q407 := fun (q398 : ¬Tropic.Cmp q13 q68 q53 q54) => have q406 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q405 q398) q368 :); (Tropic.Step.cmp_link _ q68 _ _ q399 q38 q406 :)
   have q408 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q407) (Tropic.Step.cmp_link _ q68 _ _ q399 q38)
   have q410 := fun (q397 : Tropic.Good q13 false false (Tropic.Op.inv q13 q55)) => Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.powSplit q13 q53 1 2) q408 (@Tropic.Step.prod_nz q13 q53 q53 _ (@Tropic.Op.powTwo q13 q53)
     (Tropic.Step.cmp_link _ q68 _ _ q399 q38) (Tropic.Step.cmp_link _ q68 _ _ q399 q38)) (@Iff.mp _ _ (@Tropic.Step.inv_good q13 q55 _ rfl _ _) q397)
   have q411 := Tropic.Step.square q13 q21 q51 (Tropic.Op.powTwo q13 q21)
   have q414 := fun (q412 : ¬Tropic.Good q13 true false q53) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q376) (Tropic.Step.sign_cover _ _ q412)
   have q415 := Tropic.X.D.good _ _ q54 _ _ q366 q368 (Classical.byContradiction q414)
   have q416 := Tropic.Step.prod_sign _ _ _ _ (Tropic.Op.powSplit q13 q53 1 2) _ false (Tropic.X.D.donePos _ _ _ _ q415 q405) (@Tropic.Step.square q13 q53 _ (@Tropic.Op.powTwo q13 q53))
   have q417 := Tropic.Step.inv_good q13 q55 (Tropic.Op.inv q13 q55) rfl true false
   have q418 := Tropic.Step.prod_sign q13 q51 (Tropic.Op.inv q13 q55) q56 (Tropic.Op.divRow q13 q51 q55) false false q411 (Iff.mpr q417 q416)
   have q419 := @Cash.Proof.preB _ (Tropic.X.NF.setup q13) q16 _ _ _ 1 1 q88
   have q420 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q419 rfl
   have q421 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q13) q24
   have q422 := @Cash.Proof.preR _ (Tropic.X.NF.setup q13) q19 _ _ _ 1 q421
   have q423 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q422 rfl
   let q424 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q16 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)))
   have q425 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) q424 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q19 (nat_lit 1) q24))
   have q426 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q420 q423 q425
   have q427 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) q19 _ _ _ 1 q29
   have q428 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q427 rfl
   have q429 := @Cash.Proof.preB _ (Tropic.X.NF.setup q13) q19 _ _ _ 1 1 q88
   have q430 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q429 rfl
   have q431 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q19 (nat_lit 1) q24)) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q19 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))
   have q432 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q428 q430 q431
   have q433 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q19 (nat_lit 1) q24) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q434 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q424 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q19 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q13))))
   have q435 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q19 (nat_lit 1) q24)) (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q13) q424 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q19 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)))))
   have q436 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q433 q434 q435
   have q437 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q426 q432 q436
   have q438 := Tropic.X.NF.mul _ q21 q21 q51 _ _ _ (Tropic.Op.powTwo q13 q21) q33 q33 q437
   have q439 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) (Tropic.Op.inv q13 q55) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)))
   have q440 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) q16 _ _ _ 1 q439
   have q441 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) q19 _ _ _ 1 q440
   have q442 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q441 (@Eq.refl Bool true)
   have q443 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) q16 _ _ _ 2 q439
   have q444 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q443 (@Eq.refl Bool true)
   have q445 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) q19 _ _ _ 2 q439
   have q446 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q445 (@Eq.refl Bool true)
   have q447 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q16 (nat_lit 2) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13)
     (Tropic.Op.inv q13 q55) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q19 (nat_lit 2) (@Cash.Proof.pre
     (Hy ℝ) (Tropic.X.NF.setup q13) (Tropic.Op.inv q13 q55) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)))))
   have q448 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q444 q446 q447
   have q449 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q19 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q16
     (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) (Tropic.Op.inv q13 q55) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)))))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q16 (nat_lit 2) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) (Tropic.Op.inv q13 q55) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q19 (nat_lit 2) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) (Tropic.Op.inv q13 q55) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q13))))))
   have q450 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q442 q448 q449
   have q451 := Tropic.X.NF.mul _ q51 _ q56 _ _ _ (Tropic.Op.divRow q13 q51 q55) q438 (@Tropic.X.NF.atom q13 _) q450
   have q452 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q19 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q16 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13)
     (Tropic.Op.inv q13 q55) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q453 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q16 (nat_lit 2) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) (Tropic.Op.inv q13 q55) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q13)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q454 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q19 (nat_lit 2) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) (Tropic.Op.inv q13 q55) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q13)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q455 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q453 q454 q99
   have q456 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q452 q455 q99
   have q457 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q47 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))
   have q458 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q456 q457
   have q459 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 q47 q56) (Tropic.X.NF.atom q13 q47) q451 q458
   have q460 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q13 q47 q56) (@share_value S q18))
   have q462 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q47 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q463 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q47 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q464 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 2, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q19 (nat_lit 1)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q16 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) (Tropic.Op.inv q13 q55) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)))))) (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q16 (nat_lit 2) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) (Tropic.Op.inv q13 q55) (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q19 (nat_lit 2) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13)
     (Tropic.Op.inv q13 q55) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)))))))
   have q465 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q463 q464
   have q477 := Tropic.spot_intro q13 (({ base := 133, env := Tropic.fork q13 20 (Tropic.fork q13 9 (Tropic.fork q13 4 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q27) fun h => q15) (Tropic.fork q13 2 (fun h => Tropic.Step.cost q13 q15)
                                            (Tropic.fork q13 3 (fun h => q36) fun h => q11 ^ 3))) (Tropic.fork q13 6 (Tropic.fork q13 5 (fun h => q9) fun h => q11) (Tropic.fork q13 7 (fun h => Tropic.Op.pow q13 q11 2) (Tropic.fork q13 8
                                            (fun h => q39) fun h => q40)))) (Tropic.fork q13 14 (Tropic.fork q13 11 (Tropic.fork q13 10 (fun h => Tropic.Op.inv q13 q40) fun h => q41) (Tropic.fork q13 12 (fun h => q42) (Tropic.fork q13 13
                                            (fun h => q43) fun h => q10))) (Tropic.fork q13 17 (Tropic.fork q13 15 (fun h => q44) (Tropic.fork q13 16 (fun h => q45) fun h => q46)) (Tropic.fork q13 18 (fun h => q47) (Tropic.fork q13 19
                                            (fun h => q48) fun h => q40 ^ 2))))) (Tropic.fork q13 31 (Tropic.fork q13 25 (Tropic.fork q13 22 (Tropic.fork q13 21 (fun h => q49) fun h => q50) (Tropic.fork q13 23 (fun h => q21)
     (Tropic.fork q13 24 (fun h => q51) fun h => q53))) (Tropic.fork q13 28 (Tropic.fork q13 26 (fun h => Tropic.Op.pow q13 q53 2) (Tropic.fork q13 27 (fun h => q54) fun h => q55)) (Tropic.fork q13 29 (fun h => Tropic.Op.inv q13 q55)
     (Tropic.fork q13 30 (fun h => q56) fun h => q58)))) (Tropic.fork q13 36 (Tropic.fork q13 33 (Tropic.fork q13 32 (fun h => q59) fun h => q60) (Tropic.fork q13 34 (fun h => Tropic.Op.pow q13 q60 2) (Tropic.fork q13 35 (fun h => q61)
     fun h => q62))) (Tropic.fork q13 39 (Tropic.fork q13 37 (fun h => Tropic.Op.inv q13 q62) (Tropic.fork q13 38 (fun h => q63) fun h => q19)) (Tropic.fork q13 40 (fun h => q52) (Tropic.fork q13 41 (fun h => q66) fun h =>
     q16))))) } : (Tropic.Basis q13)) :) 21 q49 133 rfl rfl
   have q478 := Tropic.spot_intro q13 (({ base := 133, env := Tropic.fork q13 20 (Tropic.fork q13 9 (Tropic.fork q13 4 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q27) fun h => q15) (Tropic.fork q13 2 (fun h => Tropic.Step.cost q13 q15)
                                            (Tropic.fork q13 3 (fun h => q36) fun h => q11 ^ 3))) (Tropic.fork q13 6 (Tropic.fork q13 5 (fun h => q9) fun h => q11) (Tropic.fork q13 7 (fun h => Tropic.Op.pow q13 q11 2) (Tropic.fork q13 8
                                            (fun h => q39) fun h => q40)))) (Tropic.fork q13 14 (Tropic.fork q13 11 (Tropic.fork q13 10 (fun h => Tropic.Op.inv q13 q40) fun h => q41) (Tropic.fork q13 12 (fun h => q42) (Tropic.fork q13 13
                                            (fun h => q43) fun h => q10))) (Tropic.fork q13 17 (Tropic.fork q13 15 (fun h => q44) (Tropic.fork q13 16 (fun h => q45) fun h => q46)) (Tropic.fork q13 18 (fun h => q47) (Tropic.fork q13 19
                                            (fun h => q48) fun h => q40 ^ 2))))) (Tropic.fork q13 31 (Tropic.fork q13 25 (Tropic.fork q13 22 (Tropic.fork q13 21 (fun h => q49) fun h => q50) (Tropic.fork q13 23 (fun h => q21)
     (Tropic.fork q13 24 (fun h => q51) fun h => q53))) (Tropic.fork q13 28 (Tropic.fork q13 26 (fun h => Tropic.Op.pow q13 q53 2) (Tropic.fork q13 27 (fun h => q54) fun h => q55)) (Tropic.fork q13 29 (fun h => Tropic.Op.inv q13 q55)
     (Tropic.fork q13 30 (fun h => q56) fun h => q58)))) (Tropic.fork q13 36 (Tropic.fork q13 33 (Tropic.fork q13 32 (fun h => q59) fun h => q60) (Tropic.fork q13 34 (fun h => Tropic.Op.pow q13 q60 2) (Tropic.fork q13 35 (fun h => q61)
     fun h => q62))) (Tropic.fork q13 39 (Tropic.fork q13 37 (fun h => Tropic.Op.inv q13 q62) (Tropic.fork q13 38 (fun h => q63) fun h => q19)) (Tropic.fork q13 40 (fun h => q52) (Tropic.fork q13 41 (fun h => q66) fun h =>
     q16))))) } : (Tropic.Basis q13)) :) 20 (q40 ^ 2 :) 133 rfl rfl
   have q479 := Tropic.spot_intro q13 (({ base := 133, env := Tropic.fork q13 20 (Tropic.fork q13 9 (Tropic.fork q13 4 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q27) fun h => q15) (Tropic.fork q13 2 (fun h => Tropic.Step.cost q13 q15)
                                            (Tropic.fork q13 3 (fun h => q36) fun h => q11 ^ 3))) (Tropic.fork q13 6 (Tropic.fork q13 5 (fun h => q9) fun h => q11) (Tropic.fork q13 7 (fun h => Tropic.Op.pow q13 q11 2) (Tropic.fork q13 8
                                            (fun h => q39) fun h => q40)))) (Tropic.fork q13 14 (Tropic.fork q13 11 (Tropic.fork q13 10 (fun h => Tropic.Op.inv q13 q40) fun h => q41) (Tropic.fork q13 12 (fun h => q42) (Tropic.fork q13 13
                                            (fun h => q43) fun h => q10))) (Tropic.fork q13 17 (Tropic.fork q13 15 (fun h => q44) (Tropic.fork q13 16 (fun h => q45) fun h => q46)) (Tropic.fork q13 18 (fun h => q47) (Tropic.fork q13 19
                                            (fun h => q48) fun h => q40 ^ 2))))) (Tropic.fork q13 31 (Tropic.fork q13 25 (Tropic.fork q13 22 (Tropic.fork q13 21 (fun h => q49) fun h => q50) (Tropic.fork q13 23 (fun h => q21)
     (Tropic.fork q13 24 (fun h => q51) fun h => q53))) (Tropic.fork q13 28 (Tropic.fork q13 26 (fun h => Tropic.Op.pow q13 q53 2) (Tropic.fork q13 27 (fun h => q54) fun h => q55)) (Tropic.fork q13 29 (fun h => Tropic.Op.inv q13 q55)
     (Tropic.fork q13 30 (fun h => q56) fun h => q58)))) (Tropic.fork q13 36 (Tropic.fork q13 33 (Tropic.fork q13 32 (fun h => q59) fun h => q60) (Tropic.fork q13 34 (fun h => Tropic.Op.pow q13 q60 2) (Tropic.fork q13 35 (fun h => q61)
     fun h => q62))) (Tropic.fork q13 39 (Tropic.fork q13 37 (fun h => Tropic.Op.inv q13 q62) (Tropic.fork q13 38 (fun h => q63) fun h => q19)) (Tropic.fork q13 40 (fun h => q52) (Tropic.fork q13 41 (fun h => q66) fun h =>
     q16))))) } : (Tropic.Basis q13)) :) 22 q50 133 rfl rfl
   have q483 := Tropic.spot_intro q13 (({ base := 133, env := Tropic.fork q13 20 (Tropic.fork q13 9 (Tropic.fork q13 4 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q27) fun h => q15) (Tropic.fork q13 2 (fun h => Tropic.Step.cost q13 q15)
                                            (Tropic.fork q13 3 (fun h => q36) fun h => q11 ^ 3))) (Tropic.fork q13 6 (Tropic.fork q13 5 (fun h => q9) fun h => q11) (Tropic.fork q13 7 (fun h => Tropic.Op.pow q13 q11 2) (Tropic.fork q13 8
                                            (fun h => q39) fun h => q40)))) (Tropic.fork q13 14 (Tropic.fork q13 11 (Tropic.fork q13 10 (fun h => Tropic.Op.inv q13 q40) fun h => q41) (Tropic.fork q13 12 (fun h => q42) (Tropic.fork q13 13
                                            (fun h => q43) fun h => q10))) (Tropic.fork q13 17 (Tropic.fork q13 15 (fun h => q44) (Tropic.fork q13 16 (fun h => q45) fun h => q46)) (Tropic.fork q13 18 (fun h => q47) (Tropic.fork q13 19
                                            (fun h => q48) fun h => q40 ^ 2))))) (Tropic.fork q13 31 (Tropic.fork q13 25 (Tropic.fork q13 22 (Tropic.fork q13 21 (fun h => q49) fun h => q50) (Tropic.fork q13 23 (fun h => q21)
     (Tropic.fork q13 24 (fun h => q51) fun h => q53))) (Tropic.fork q13 28 (Tropic.fork q13 26 (fun h => Tropic.Op.pow q13 q53 2) (Tropic.fork q13 27 (fun h => q54) fun h => q55)) (Tropic.fork q13 29 (fun h => Tropic.Op.inv q13 q55)
     (Tropic.fork q13 30 (fun h => q56) fun h => q58)))) (Tropic.fork q13 36 (Tropic.fork q13 33 (Tropic.fork q13 32 (fun h => q59) fun h => q60) (Tropic.fork q13 34 (fun h => Tropic.Op.pow q13 q60 2) (Tropic.fork q13 35 (fun h => q61)
     fun h => q62))) (Tropic.fork q13 39 (Tropic.fork q13 37 (fun h => Tropic.Op.inv q13 q62) (Tropic.fork q13 38 (fun h => q63) fun h => q19)) (Tropic.fork q13 40 (fun h => q52) (Tropic.fork q13 41 (fun h => q66) fun h =>
     q16))))) } : (Tropic.Basis q13)) :) 23 q21 133 rfl rfl
   have q484 := Tropic.spot_intro q13 (({ base := 133, env := Tropic.fork q13 20 (Tropic.fork q13 9 (Tropic.fork q13 4 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q27) fun h => q15) (Tropic.fork q13 2 (fun h => Tropic.Step.cost q13 q15)
                                            (Tropic.fork q13 3 (fun h => q36) fun h => q11 ^ 3))) (Tropic.fork q13 6 (Tropic.fork q13 5 (fun h => q9) fun h => q11) (Tropic.fork q13 7 (fun h => Tropic.Op.pow q13 q11 2) (Tropic.fork q13 8
                                            (fun h => q39) fun h => q40)))) (Tropic.fork q13 14 (Tropic.fork q13 11 (Tropic.fork q13 10 (fun h => Tropic.Op.inv q13 q40) fun h => q41) (Tropic.fork q13 12 (fun h => q42) (Tropic.fork q13 13
                                            (fun h => q43) fun h => q10))) (Tropic.fork q13 17 (Tropic.fork q13 15 (fun h => q44) (Tropic.fork q13 16 (fun h => q45) fun h => q46)) (Tropic.fork q13 18 (fun h => q47) (Tropic.fork q13 19
                                            (fun h => q48) fun h => q40 ^ 2))))) (Tropic.fork q13 31 (Tropic.fork q13 25 (Tropic.fork q13 22 (Tropic.fork q13 21 (fun h => q49) fun h => q50) (Tropic.fork q13 23 (fun h => q21)
     (Tropic.fork q13 24 (fun h => q51) fun h => q53))) (Tropic.fork q13 28 (Tropic.fork q13 26 (fun h => Tropic.Op.pow q13 q53 2) (Tropic.fork q13 27 (fun h => q54) fun h => q55)) (Tropic.fork q13 29 (fun h => Tropic.Op.inv q13 q55)
     (Tropic.fork q13 30 (fun h => q56) fun h => q58)))) (Tropic.fork q13 36 (Tropic.fork q13 33 (Tropic.fork q13 32 (fun h => q59) fun h => q60) (Tropic.fork q13 34 (fun h => Tropic.Op.pow q13 q60 2) (Tropic.fork q13 35 (fun h => q61)
     fun h => q62))) (Tropic.fork q13 39 (Tropic.fork q13 37 (fun h => Tropic.Op.inv q13 q62) (Tropic.fork q13 38 (fun h => q63) fun h => q19)) (Tropic.fork q13 40 (fun h => q52) (Tropic.fork q13 41 (fun h => q66) fun h =>
     q16))))) } : (Tropic.Basis q13)) :) 24 q51 133 rfl rfl
   have q487 := Tropic.spot_intro q13 (({ base := 133, env := Tropic.fork q13 20 (Tropic.fork q13 9 (Tropic.fork q13 4 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q27) fun h => q15) (Tropic.fork q13 2 (fun h => Tropic.Step.cost q13 q15)
                                            (Tropic.fork q13 3 (fun h => q36) fun h => q11 ^ 3))) (Tropic.fork q13 6 (Tropic.fork q13 5 (fun h => q9) fun h => q11) (Tropic.fork q13 7 (fun h => Tropic.Op.pow q13 q11 2) (Tropic.fork q13 8
                                            (fun h => q39) fun h => q40)))) (Tropic.fork q13 14 (Tropic.fork q13 11 (Tropic.fork q13 10 (fun h => Tropic.Op.inv q13 q40) fun h => q41) (Tropic.fork q13 12 (fun h => q42) (Tropic.fork q13 13
                                            (fun h => q43) fun h => q10))) (Tropic.fork q13 17 (Tropic.fork q13 15 (fun h => q44) (Tropic.fork q13 16 (fun h => q45) fun h => q46)) (Tropic.fork q13 18 (fun h => q47) (Tropic.fork q13 19
                                            (fun h => q48) fun h => q40 ^ 2))))) (Tropic.fork q13 31 (Tropic.fork q13 25 (Tropic.fork q13 22 (Tropic.fork q13 21 (fun h => q49) fun h => q50) (Tropic.fork q13 23 (fun h => q21)
     (Tropic.fork q13 24 (fun h => q51) fun h => q53))) (Tropic.fork q13 28 (Tropic.fork q13 26 (fun h => Tropic.Op.pow q13 q53 2) (Tropic.fork q13 27 (fun h => q54) fun h => q55)) (Tropic.fork q13 29 (fun h => Tropic.Op.inv q13 q55)
     (Tropic.fork q13 30 (fun h => q56) fun h => q58)))) (Tropic.fork q13 36 (Tropic.fork q13 33 (Tropic.fork q13 32 (fun h => q59) fun h => q60) (Tropic.fork q13 34 (fun h => Tropic.Op.pow q13 q60 2) (Tropic.fork q13 35 (fun h => q61)
     fun h => q62))) (Tropic.fork q13 39 (Tropic.fork q13 37 (fun h => Tropic.Op.inv q13 q62) (Tropic.fork q13 38 (fun h => q63) fun h => q19)) (Tropic.fork q13 40 (fun h => q52) (Tropic.fork q13 41 (fun h => q66) fun h =>
     q16))))) } : (Tropic.Basis q13)) :) 25 q53 133 rfl rfl
   have q488 := Tropic.spot_intro q13 (({ base := 133, env := Tropic.fork q13 20 (Tropic.fork q13 9 (Tropic.fork q13 4 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q27) fun h => q15) (Tropic.fork q13 2 (fun h => Tropic.Step.cost q13 q15)
                                            (Tropic.fork q13 3 (fun h => q36) fun h => q11 ^ 3))) (Tropic.fork q13 6 (Tropic.fork q13 5 (fun h => q9) fun h => q11) (Tropic.fork q13 7 (fun h => Tropic.Op.pow q13 q11 2) (Tropic.fork q13 8
                                            (fun h => q39) fun h => q40)))) (Tropic.fork q13 14 (Tropic.fork q13 11 (Tropic.fork q13 10 (fun h => Tropic.Op.inv q13 q40) fun h => q41) (Tropic.fork q13 12 (fun h => q42) (Tropic.fork q13 13
                                            (fun h => q43) fun h => q10))) (Tropic.fork q13 17 (Tropic.fork q13 15 (fun h => q44) (Tropic.fork q13 16 (fun h => q45) fun h => q46)) (Tropic.fork q13 18 (fun h => q47) (Tropic.fork q13 19
                                            (fun h => q48) fun h => q40 ^ 2))))) (Tropic.fork q13 31 (Tropic.fork q13 25 (Tropic.fork q13 22 (Tropic.fork q13 21 (fun h => q49) fun h => q50) (Tropic.fork q13 23 (fun h => q21)
     (Tropic.fork q13 24 (fun h => q51) fun h => q53))) (Tropic.fork q13 28 (Tropic.fork q13 26 (fun h => Tropic.Op.pow q13 q53 2) (Tropic.fork q13 27 (fun h => q54) fun h => q55)) (Tropic.fork q13 29 (fun h => Tropic.Op.inv q13 q55)
     (Tropic.fork q13 30 (fun h => q56) fun h => q58)))) (Tropic.fork q13 36 (Tropic.fork q13 33 (Tropic.fork q13 32 (fun h => q59) fun h => q60) (Tropic.fork q13 34 (fun h => Tropic.Op.pow q13 q60 2) (Tropic.fork q13 35 (fun h => q61)
     fun h => q62))) (Tropic.fork q13 39 (Tropic.fork q13 37 (fun h => Tropic.Op.inv q13 q62) (Tropic.fork q13 38 (fun h => q63) fun h => q19)) (Tropic.fork q13 40 (fun h => q52) (Tropic.fork q13 41 (fun h => q66) fun h =>
     q16))))) } : (Tropic.Basis q13)) :) 26 (Tropic.Op.pow q13 q53 2) 133 rfl rfl
   have q489 := Tropic.Step.prod_nz q13 q53 q53 (Tropic.Op.pow q13 q53 2) (Tropic.Op.powTwo q13 q53) (Tropic.Step.cmp_link _ q68 _ _ q399 q38) (Tropic.Step.cmp_link _ q68 _ _ q399 q38)
   have q490 := Tropic.Mag.ofMul _ _ _ _ q487 _ _ q487 _ _ q488 (Tropic.Op.powTwo q13 q53) q489
   have q492 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 _ q69 _ (@Tropic.Mag.ofMul q13 _ q54 _ (@Tropic.spot_intro q13 _ 27 q54 133 rfl rfl) _ _ q488 q55 _ (@Tropic.spot_intro q13 _ 28 q55 133 rfl rfl)
     (Tropic.Op.powSplit q13 q53 1 2) (@Tropic.Step.prod_nz q13 q54 _ q55 (Tropic.Op.powSplit q13 q53 1 2) q408 q489))) _ (@Tropic.Mag.ofUnit q13 _ q69 _ (@Tropic.Mag.ofInv q13 _ q55 _ (@Tropic.spot_intro q13 _ 28 q55 133 rfl rfl) _ _
     (@Tropic.spot_intro q13 _ 29 _ 133 rfl rfl) rfl (@Tropic.Step.prod_nz q13 q54 _ q55 (Tropic.Op.powSplit q13 q53 1 2) q408 q489)))
   let q497 : (Hy ℝ) := hnatCast 4
   have q498 := Tropic.Op.aliasEq q13 q497 4 (@Cash.NSARules.nat_num _ q17)
   have q499 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q88 rfl
   let q500 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨4, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))
   have q501 := Tropic.X.NF.scale q13 q27 4 q90 q500 0 4 3 0 rfl (Tropic.Op.castRow q13 4) (Tropic.X.NF.one q13) q499
   have q502 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) q88 rfl
   have q503 := Tropic.X.NF.scale q13 4 q497 q500 q500 0 1 0 0 rfl q498 q501 q502
   have q504 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q13) q22
   have q505 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) q504 rfl
   let q506 := q19 * q497
   let q507 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨4, 0, 0⟩) q22
   have q508 := Tropic.X.NF.mul q13 q19 q497 q506 q23 q500 q507 rfl (Tropic.X.NF.atom q13 q19) q503 q505
   have q509 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q22
   have q510 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) q509 rfl
   have q511 := Tropic.X.NF.scale q13 q506 q65 q507 q507 0 1 0 0 rfl (@Tropic.Op.aliasEq q13 q65 _ (@Cash.NSARules.nat_mul q18 _)) q508 q510
   have q512 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q57 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q513 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) q507
   have q514 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q512 q513
   have q515 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 q65 q57) q511 (Tropic.X.NF.atom q13 q57) q514
   have q516 := Tropic.X.Map.weak q13 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal q64 w.n
   have q517 := @Iff.mp _ (Tropic.Good q13 true true q66) q516 (@And.left _ _ (@And.right _ _ (@Cash.NSARules.nat_div _ _)))
   have q518 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q22 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q519 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q518 q512 q99
   have q520 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q16 _ _ _ q515 q517) q519
   let q521 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q57 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)))
   let q522 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q25 q521
   have q523 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) q521 q25
   have q524 := Tropic.X.NF.add q13 q57 q20 q58 q521 q25 q522 rfl (Tropic.X.NF.atom q13 q57) q31 q523
   have q525 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q526 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q57 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q527 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q525 q526 q99
   have q529 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 4, 0⟩) q22) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q24)
   have q530 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q24) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13)
     (⟨0, 4, 0⟩) q22))
   have q531 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q529 q526 q530
   have q532 := Tropic.X.D.good q13 true q16 false q19 q23 (Tropic.X.NF.atom q13 q19) (Cash.NSARules.nat_nonneg q18)
   have q533 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q509 rfl
   have q534 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q24)
   have q535 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q518 q534
   have q537 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q541 := fun (q496 : ¬Tropic.Promo q13 true q16 q58) => have q528 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q13 q16 true q58 q522 q524 q496) q527 :); have q536 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.scale _ _ _ _ _ _ _ _ q532 q533) (Tropic.X.D.plus _ _ _ _ _ _ q520 q528 q531) q535 :); have q538 := (Tropic.X.D.doneNeg _ _ _ _ _ q536 (Tropic.X.NF.atom q13 q16) q537 :); have q539 := (Iff.mp
     (Tropic.Step.inv_good q13 q15 q16 rfl true true) q538 :); (@Iff.mp (0 < q15) (¬Tropic.Good q13 true true q15) (Tropic.Op.ltNot q13 q14 q15) (@And.left _ _ (@Q_large _)) q539 :)
   have q542 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q541)
   have q543 := Tropic.Step.prod_nz q13 q58 q58 q59 (Tropic.Op.powTwo q13 q58) (Tropic.Step.cmp_link _ q68 _ _ q542 q394) (Tropic.Step.cmp_link _ q68 _ _ q542 q394)
   have q544 := Tropic.spot_intro q13 (({ base := 133, env := Tropic.fork q13 20 (Tropic.fork q13 9 (Tropic.fork q13 4 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q27) fun h => q15) (Tropic.fork q13 2 (fun h => Tropic.Step.cost q13 q15)
                                            (Tropic.fork q13 3 (fun h => q36) fun h => q11 ^ 3))) (Tropic.fork q13 6 (Tropic.fork q13 5 (fun h => q9) fun h => q11) (Tropic.fork q13 7 (fun h => Tropic.Op.pow q13 q11 2) (Tropic.fork q13 8
                                            (fun h => q39) fun h => q40)))) (Tropic.fork q13 14 (Tropic.fork q13 11 (Tropic.fork q13 10 (fun h => Tropic.Op.inv q13 q40) fun h => q41) (Tropic.fork q13 12 (fun h => q42) (Tropic.fork q13 13
                                            (fun h => q43) fun h => q10))) (Tropic.fork q13 17 (Tropic.fork q13 15 (fun h => q44) (Tropic.fork q13 16 (fun h => q45) fun h => q46)) (Tropic.fork q13 18 (fun h => q47) (Tropic.fork q13 19
                                            (fun h => q48) fun h => q40 ^ 2))))) (Tropic.fork q13 31 (Tropic.fork q13 25 (Tropic.fork q13 22 (Tropic.fork q13 21 (fun h => q49) fun h => q50) (Tropic.fork q13 23 (fun h => q21)
     (Tropic.fork q13 24 (fun h => q51) fun h => q53))) (Tropic.fork q13 28 (Tropic.fork q13 26 (fun h => Tropic.Op.pow q13 q53 2) (Tropic.fork q13 27 (fun h => q54) fun h => q55)) (Tropic.fork q13 29 (fun h => Tropic.Op.inv q13 q55)
     (Tropic.fork q13 30 (fun h => q56) fun h => q58)))) (Tropic.fork q13 36 (Tropic.fork q13 33 (Tropic.fork q13 32 (fun h => q59) fun h => q60) (Tropic.fork q13 34 (fun h => Tropic.Op.pow q13 q60 2) (Tropic.fork q13 35 (fun h => q61)
     fun h => q62))) (Tropic.fork q13 39 (Tropic.fork q13 37 (fun h => Tropic.Op.inv q13 q62) (Tropic.fork q13 38 (fun h => q63) fun h => q19)) (Tropic.fork q13 40 (fun h => q52) (Tropic.fork q13 41 (fun h => q66) fun h =>
     q16))))) } : (Tropic.Basis q13)) :) 31 q58 133 rfl rfl
   have q545 := Tropic.spot_intro q13 (({ base := 133, env := Tropic.fork q13 20 (Tropic.fork q13 9 (Tropic.fork q13 4 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q27) fun h => q15) (Tropic.fork q13 2 (fun h => Tropic.Step.cost q13 q15)
                                            (Tropic.fork q13 3 (fun h => q36) fun h => q11 ^ 3))) (Tropic.fork q13 6 (Tropic.fork q13 5 (fun h => q9) fun h => q11) (Tropic.fork q13 7 (fun h => Tropic.Op.pow q13 q11 2) (Tropic.fork q13 8
                                            (fun h => q39) fun h => q40)))) (Tropic.fork q13 14 (Tropic.fork q13 11 (Tropic.fork q13 10 (fun h => Tropic.Op.inv q13 q40) fun h => q41) (Tropic.fork q13 12 (fun h => q42) (Tropic.fork q13 13
                                            (fun h => q43) fun h => q10))) (Tropic.fork q13 17 (Tropic.fork q13 15 (fun h => q44) (Tropic.fork q13 16 (fun h => q45) fun h => q46)) (Tropic.fork q13 18 (fun h => q47) (Tropic.fork q13 19
                                            (fun h => q48) fun h => q40 ^ 2))))) (Tropic.fork q13 31 (Tropic.fork q13 25 (Tropic.fork q13 22 (Tropic.fork q13 21 (fun h => q49) fun h => q50) (Tropic.fork q13 23 (fun h => q21)
     (Tropic.fork q13 24 (fun h => q51) fun h => q53))) (Tropic.fork q13 28 (Tropic.fork q13 26 (fun h => Tropic.Op.pow q13 q53 2) (Tropic.fork q13 27 (fun h => q54) fun h => q55)) (Tropic.fork q13 29 (fun h => Tropic.Op.inv q13 q55)
     (Tropic.fork q13 30 (fun h => q56) fun h => q58)))) (Tropic.fork q13 36 (Tropic.fork q13 33 (Tropic.fork q13 32 (fun h => q59) fun h => q60) (Tropic.fork q13 34 (fun h => Tropic.Op.pow q13 q60 2) (Tropic.fork q13 35 (fun h => q61)
     fun h => q62))) (Tropic.fork q13 39 (Tropic.fork q13 37 (fun h => Tropic.Op.inv q13 q62) (Tropic.fork q13 38 (fun h => q63) fun h => q19)) (Tropic.fork q13 40 (fun h => q52) (Tropic.fork q13 41 (fun h => q66) fun h =>
     q16))))) } : (Tropic.Basis q13)) :) 32 q59 133 rfl rfl
   have q546 := Tropic.Mag.ofMul _ _ _ _ q544 _ _ q544 _ _ q545 (Tropic.Op.powTwo q13 q58) q543
   let q549 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q44 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))
   let q550 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q549
   let q551 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q90 q550
   have q552 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) q550 q90
   have q553 := Tropic.X.NF.add _ q44 q27 q60 _ _ _ rfl (Tropic.X.NF.atom q13 q44) (Tropic.X.NF.one q13) q552
   have q554 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q549 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q555 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q97 q554 q99
   have q557 := Tropic.X.D.good q13 true q27 false q44 q550 (Tropic.X.NF.atom q13 q44) (Cash.NSARules.nat_nonneg (HFinset.card w.S))
   have q558 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q554 q105
   have q561 := fun (q548 : ¬Tropic.Promo q13 true q27 q60) => have q556 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q13 q27 true q60 q551 q553 q548) q555 :); have q559 := (Tropic.X.D.doneNeg _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q557 q556 q558) (Tropic.X.NF.one q13) q107 :); (Tropic.Step.cmp_link q13 q2 q36 q27 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q37) (Tropic.Step.sign_zero _ _ q93 q559) :)
   have q562 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q561)
   have q563 := Tropic.Step.prod_nz q13 q60 q60 (Tropic.Op.pow q13 q60 2) (Tropic.Op.powTwo q13 q60) (Tropic.Step.cmp_link _ q68 _ _ q562 q38) (Tropic.Step.cmp_link _ q68 _ _ q562 q38)
   have q564 := Tropic.spot_intro q13 (({ base := 133, env := Tropic.fork q13 20 (Tropic.fork q13 9 (Tropic.fork q13 4 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q27) fun h => q15) (Tropic.fork q13 2 (fun h => Tropic.Step.cost q13 q15)
                                            (Tropic.fork q13 3 (fun h => q36) fun h => q11 ^ 3))) (Tropic.fork q13 6 (Tropic.fork q13 5 (fun h => q9) fun h => q11) (Tropic.fork q13 7 (fun h => Tropic.Op.pow q13 q11 2) (Tropic.fork q13 8
                                            (fun h => q39) fun h => q40)))) (Tropic.fork q13 14 (Tropic.fork q13 11 (Tropic.fork q13 10 (fun h => Tropic.Op.inv q13 q40) fun h => q41) (Tropic.fork q13 12 (fun h => q42) (Tropic.fork q13 13
                                            (fun h => q43) fun h => q10))) (Tropic.fork q13 17 (Tropic.fork q13 15 (fun h => q44) (Tropic.fork q13 16 (fun h => q45) fun h => q46)) (Tropic.fork q13 18 (fun h => q47) (Tropic.fork q13 19
                                            (fun h => q48) fun h => q40 ^ 2))))) (Tropic.fork q13 31 (Tropic.fork q13 25 (Tropic.fork q13 22 (Tropic.fork q13 21 (fun h => q49) fun h => q50) (Tropic.fork q13 23 (fun h => q21)
     (Tropic.fork q13 24 (fun h => q51) fun h => q53))) (Tropic.fork q13 28 (Tropic.fork q13 26 (fun h => Tropic.Op.pow q13 q53 2) (Tropic.fork q13 27 (fun h => q54) fun h => q55)) (Tropic.fork q13 29 (fun h => Tropic.Op.inv q13 q55)
     (Tropic.fork q13 30 (fun h => q56) fun h => q58)))) (Tropic.fork q13 36 (Tropic.fork q13 33 (Tropic.fork q13 32 (fun h => q59) fun h => q60) (Tropic.fork q13 34 (fun h => Tropic.Op.pow q13 q60 2) (Tropic.fork q13 35 (fun h => q61)
     fun h => q62))) (Tropic.fork q13 39 (Tropic.fork q13 37 (fun h => Tropic.Op.inv q13 q62) (Tropic.fork q13 38 (fun h => q63) fun h => q19)) (Tropic.fork q13 40 (fun h => q52) (Tropic.fork q13 41 (fun h => q66) fun h =>
     q16))))) } : (Tropic.Basis q13)) :) 33 q60 133 rfl rfl
   have q565 := Tropic.spot_intro q13 (({ base := 133, env := Tropic.fork q13 20 (Tropic.fork q13 9 (Tropic.fork q13 4 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q27) fun h => q15) (Tropic.fork q13 2 (fun h => Tropic.Step.cost q13 q15)
                                            (Tropic.fork q13 3 (fun h => q36) fun h => q11 ^ 3))) (Tropic.fork q13 6 (Tropic.fork q13 5 (fun h => q9) fun h => q11) (Tropic.fork q13 7 (fun h => Tropic.Op.pow q13 q11 2) (Tropic.fork q13 8
                                            (fun h => q39) fun h => q40)))) (Tropic.fork q13 14 (Tropic.fork q13 11 (Tropic.fork q13 10 (fun h => Tropic.Op.inv q13 q40) fun h => q41) (Tropic.fork q13 12 (fun h => q42) (Tropic.fork q13 13
                                            (fun h => q43) fun h => q10))) (Tropic.fork q13 17 (Tropic.fork q13 15 (fun h => q44) (Tropic.fork q13 16 (fun h => q45) fun h => q46)) (Tropic.fork q13 18 (fun h => q47) (Tropic.fork q13 19
                                            (fun h => q48) fun h => q40 ^ 2))))) (Tropic.fork q13 31 (Tropic.fork q13 25 (Tropic.fork q13 22 (Tropic.fork q13 21 (fun h => q49) fun h => q50) (Tropic.fork q13 23 (fun h => q21)
     (Tropic.fork q13 24 (fun h => q51) fun h => q53))) (Tropic.fork q13 28 (Tropic.fork q13 26 (fun h => Tropic.Op.pow q13 q53 2) (Tropic.fork q13 27 (fun h => q54) fun h => q55)) (Tropic.fork q13 29 (fun h => Tropic.Op.inv q13 q55)
     (Tropic.fork q13 30 (fun h => q56) fun h => q58)))) (Tropic.fork q13 36 (Tropic.fork q13 33 (Tropic.fork q13 32 (fun h => q59) fun h => q60) (Tropic.fork q13 34 (fun h => Tropic.Op.pow q13 q60 2) (Tropic.fork q13 35 (fun h => q61)
     fun h => q62))) (Tropic.fork q13 39 (Tropic.fork q13 37 (fun h => Tropic.Op.inv q13 q62) (Tropic.fork q13 38 (fun h => q63) fun h => q19)) (Tropic.fork q13 40 (fun h => q52) (Tropic.fork q13 41 (fun h => q66) fun h =>
     q16))))) } : (Tropic.Basis q13)) :) 34 (Tropic.Op.pow q13 q60 2) 133 rfl rfl
   have q566 := Tropic.Mag.ofMul _ _ _ _ q564 _ _ q564 _ _ q565 (Tropic.Op.powTwo q13 q60) q563
   have q567 := Tropic.Mag.ofUnit _ _ q69 _ (Tropic.Mag.negUnit _ _ _ q566)
   have q569 := Tropic.Op.aliasEq _ _ _ (Tropic.Op.powOne q13 q60)
   have q570 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q549
   have q571 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q570 rfl
   have q572 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q90 q550
   have q573 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q89 q571 q572
   have q574 := Tropic.X.NF.scale q13 q60 q61 q551 q551 0 1 0 0 rfl q569 q553 q573
   have q576 := fun (q568 : ¬Tropic.Cmp q13 q68 q60 q61) => have q575 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q574 q568) q553 :); (Tropic.Step.cmp_link _ q68 _ _ q562 q38 q575 :)
   have q577 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q576) (Tropic.Step.cmp_link _ q68 _ _ q562 q38)
   have q578 := Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.powSplit q13 q60 1 2) q577 q563
   have q579 := Tropic.Mag.ofMul _ _ _ _ (@Tropic.spot_intro q13 _ 35 q61 133 rfl rfl) _ _ q565 _ _ (@Tropic.spot_intro q13 _ 36 q62 133 rfl rfl) (Tropic.Op.powSplit q13 q60 1 2) q578
   have q580 := Tropic.Mag.ofUnit _ _ q69 _ (Tropic.Mag.negUnit _ _ _ q579)
   have q582 := Tropic.spot_intro q13 (({ base := 133, env := Tropic.fork q13 20 (Tropic.fork q13 9 (Tropic.fork q13 4 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q27) fun h => q15) (Tropic.fork q13 2 (fun h => Tropic.Step.cost q13 q15)
                                            (Tropic.fork q13 3 (fun h => q36) fun h => q11 ^ 3))) (Tropic.fork q13 6 (Tropic.fork q13 5 (fun h => q9) fun h => q11) (Tropic.fork q13 7 (fun h => Tropic.Op.pow q13 q11 2) (Tropic.fork q13 8
                                            (fun h => q39) fun h => q40)))) (Tropic.fork q13 14 (Tropic.fork q13 11 (Tropic.fork q13 10 (fun h => Tropic.Op.inv q13 q40) fun h => q41) (Tropic.fork q13 12 (fun h => q42) (Tropic.fork q13 13
                                            (fun h => q43) fun h => q10))) (Tropic.fork q13 17 (Tropic.fork q13 15 (fun h => q44) (Tropic.fork q13 16 (fun h => q45) fun h => q46)) (Tropic.fork q13 18 (fun h => q47) (Tropic.fork q13 19
                                            (fun h => q48) fun h => q40 ^ 2))))) (Tropic.fork q13 31 (Tropic.fork q13 25 (Tropic.fork q13 22 (Tropic.fork q13 21 (fun h => q49) fun h => q50) (Tropic.fork q13 23 (fun h => q21)
     (Tropic.fork q13 24 (fun h => q51) fun h => q53))) (Tropic.fork q13 28 (Tropic.fork q13 26 (fun h => Tropic.Op.pow q13 q53 2) (Tropic.fork q13 27 (fun h => q54) fun h => q55)) (Tropic.fork q13 29 (fun h => Tropic.Op.inv q13 q55)
     (Tropic.fork q13 30 (fun h => q56) fun h => q58)))) (Tropic.fork q13 36 (Tropic.fork q13 33 (Tropic.fork q13 32 (fun h => q59) fun h => q60) (Tropic.fork q13 34 (fun h => Tropic.Op.pow q13 q60 2) (Tropic.fork q13 35 (fun h => q61)
     fun h => q62))) (Tropic.fork q13 39 (Tropic.fork q13 37 (fun h => Tropic.Op.inv q13 q62) (Tropic.fork q13 38 (fun h => q63) fun h => q19)) (Tropic.fork q13 40 (fun h => q52) (Tropic.fork q13 41 (fun h => q66) fun h =>
     q16))))) } : (Tropic.Basis q13)) :) 36 q62 133 rfl rfl
   have q583 := Tropic.spot_intro q13 (({ base := 133, env := Tropic.fork q13 20 (Tropic.fork q13 9 (Tropic.fork q13 4 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q27) fun h => q15) (Tropic.fork q13 2 (fun h => Tropic.Step.cost q13 q15)
                                            (Tropic.fork q13 3 (fun h => q36) fun h => q11 ^ 3))) (Tropic.fork q13 6 (Tropic.fork q13 5 (fun h => q9) fun h => q11) (Tropic.fork q13 7 (fun h => Tropic.Op.pow q13 q11 2) (Tropic.fork q13 8
                                            (fun h => q39) fun h => q40)))) (Tropic.fork q13 14 (Tropic.fork q13 11 (Tropic.fork q13 10 (fun h => Tropic.Op.inv q13 q40) fun h => q41) (Tropic.fork q13 12 (fun h => q42) (Tropic.fork q13 13
                                            (fun h => q43) fun h => q10))) (Tropic.fork q13 17 (Tropic.fork q13 15 (fun h => q44) (Tropic.fork q13 16 (fun h => q45) fun h => q46)) (Tropic.fork q13 18 (fun h => q47) (Tropic.fork q13 19
                                            (fun h => q48) fun h => q40 ^ 2))))) (Tropic.fork q13 31 (Tropic.fork q13 25 (Tropic.fork q13 22 (Tropic.fork q13 21 (fun h => q49) fun h => q50) (Tropic.fork q13 23 (fun h => q21)
     (Tropic.fork q13 24 (fun h => q51) fun h => q53))) (Tropic.fork q13 28 (Tropic.fork q13 26 (fun h => Tropic.Op.pow q13 q53 2) (Tropic.fork q13 27 (fun h => q54) fun h => q55)) (Tropic.fork q13 29 (fun h => Tropic.Op.inv q13 q55)
     (Tropic.fork q13 30 (fun h => q56) fun h => q58)))) (Tropic.fork q13 36 (Tropic.fork q13 33 (Tropic.fork q13 32 (fun h => q59) fun h => q60) (Tropic.fork q13 34 (fun h => Tropic.Op.pow q13 q60 2) (Tropic.fork q13 35 (fun h => q61)
     fun h => q62))) (Tropic.fork q13 39 (Tropic.fork q13 37 (fun h => Tropic.Op.inv q13 q62) (Tropic.fork q13 38 (fun h => q63) fun h => q19)) (Tropic.fork q13 40 (fun h => q52) (Tropic.fork q13 41 (fun h => q66) fun h =>
     q16))))) } : (Tropic.Basis q13)) :) 37 (Tropic.Op.inv q13 q62) 133 rfl rfl
   have q584 := Tropic.Mag.ofInv _ _ _ _ q582 _ _ q583 (@Eq.refl (Hy ℝ) (Tropic.Op.inv q13 q62)) q578
   have q585 := Tropic.Mag.ofUnit _ _ q69 _ (Tropic.Mag.negUnit _ _ _ q584)
   have q588 := fun (q586 : Tropic.Good q13 false false (Tropic.Op.inv q13 q62)) => Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.powSplit q13 q60 1 2) q577 q563 (@Iff.mp _ _ (@Tropic.Step.inv_good q13 q62 _ (@Eq.refl (Hy ℝ)
     (Tropic.Op.inv q13 q62)) _ _) q586)
   have q589 := Tropic.Step.prod_nz _ q59 _ q63 (Tropic.Op.divRow q13 q59 q62) q543 q588
   have q590 := Tropic.Mag.ofMul _ _ _ _ q545 _ _ q583 _ _ (@Tropic.spot_intro q13 _ 38 q63 133 rfl rfl) (Tropic.Op.divRow q13 q59 q62) q589
   have q591 := Tropic.Mag.plus _ _ _ _ q585 _ (Tropic.Mag.ofUnit _ _ q69 _ q590)
   have q592 := Tropic.X.G.add _ _ _ q27 _ (XRTrop.hnat k) (Tropic.X.G.one q13 XRTrop.discrete) (@Eq.refl (Hy ℝ) q11)
   have q593 := Tropic.X.G.gap _ _ _ (Tropic.X.G.multiple _ _ _ _ _ q592 q112) rfl
   have q594 := Tropic.Mag.weak _ _ _ q68 _ _ q79 _ _ (@Tropic.spot_intro q13 _ 8 q39 133 rfl rfl) (Tropic.X.Gap.lower _ _ q593 q120) q38 (Tropic.Mag.leftMark _ _ _ _ q70)
   have q595 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q13 _ q69 _ (@Tropic.Mag.weak q13 _ q69 q68 q27 _ q79 q11 _ q122 q111 q38 (Tropic.Mag.leftMark _ _ _ _ q70)) 2) _ q594
   have q600 := fun (q597 : ¬Tropic.Cmp q13 q68 q54 q53) => have q598 := (Tropic.X.D.small q13 false q54 false q53 q366 q368 q597 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q407) (Tropic.Step.cmp_link _ q68 _ _ q399 q38) (Tropic.X.D.donePos _ _ _ _ q598 q405) :)
   have q601 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q13 _ 27 q54 133 rfl rfl) _ _ q487 (Classical.byContradiction q600) q408 (Tropic.Mag.leftMark _ _ _ _ q70)
   have q602 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q13 _ q69 _ (@Tropic.Mag.weak q13 _ q69 q68 q27 _ q79 q60 _ q564 q562 q38 (Tropic.Mag.leftMark _ _ _ _ q70)) 3) _ q601
   have q606 := Tropic.Step.square q13 q58 q59 (Tropic.Op.powTwo q13 q58)
   have q609 := fun (q607 : ¬Tropic.Good q13 true false q60) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q561) (Tropic.Step.sign_cover _ _ q607)
   have q610 := Tropic.X.D.good _ _ q61 _ _ q551 q553 (Classical.byContradiction q609)
   have q611 := Tropic.Step.prod_sign _ _ _ _ (Tropic.Op.powSplit q13 q60 1 2) _ false (Tropic.X.D.donePos _ _ _ _ q610 q574) (@Tropic.Step.square q13 q60 _ (Tropic.Op.powTwo q13 q60))
   have q612 := Tropic.Step.inv_good q13 q62 (Tropic.Op.inv q13 q62) rfl true false
   have q613 := Tropic.Step.prod_sign q13 q59 (Tropic.Op.inv q13 q62) q63 (Tropic.Op.divRow q13 q59 q62) false false q606 (Iff.mpr q612 q611)
   have q614 := @Cash.Proof.preR _ (Tropic.X.NF.setup q13) q57 _ _ _ 1 q421
   have q615 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q614 rfl
   have q616 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q424 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q57 (nat_lit 1) q24))
   have q617 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q420 q615 q616
   have q618 := @Cash.Proof.preB _ (Tropic.X.NF.setup q13) q57 _ _ _ 1 1 q88
   have q619 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q618 rfl
   have q620 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) q57 _ _ _ 1 q29
   have q621 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q620 rfl
   have q622 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q57 (nat_lit 1) q24)) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q57 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))
   have q623 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q621 q619 q622
   have q624 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q424 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q57 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q13))))
   have q625 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q57 (nat_lit 1) q24) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q626 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q424 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q57 (nat_lit 2)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q57 (nat_lit 1) q24))
   have q627 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q624 q625 q626
   have q628 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q617 q623 q627
   have q629 := Tropic.X.NF.mul _ q58 q58 q59 _ _ _ (Tropic.Op.powTwo q13 q58) q524 q524 q628
   have q630 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) (Tropic.Op.inv q13 q62) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)))
   have q631 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) q16 _ _ _ 2 q630
   have q632 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q631 (@Eq.refl Bool true)
   have q633 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) q57 _ _ _ 2 q630
   have q634 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q633 (@Eq.refl Bool true)
   have q635 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q16 (nat_lit 2) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13)
     (Tropic.Op.inv q13 q62) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q57 (nat_lit 2) (@Cash.Proof.pre
     (Hy ℝ) (Tropic.X.NF.setup q13) (Tropic.Op.inv q13 q62) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)))))
   have q636 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q632 q634 q635
   have q637 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) q16 _ _ _ 1 q630
   have q638 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) q57 _ _ _ 1 q637
   have q639 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q638 (@Eq.refl Bool true)
   have q640 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q16 (nat_lit 2)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) (Tropic.Op.inv q13 q62) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q13) q57 (nat_lit 2) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) (Tropic.Op.inv q13 q62) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13)
     (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q57 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q16 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) (Tropic.Op.inv q13 q62) (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))))
   have q641 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q636 q639 q640
   have q642 := Tropic.X.NF.mul _ q59 _ q63 _ _ _ (Tropic.Op.divRow q13 q59 q62) q629 (@Tropic.X.NF.atom q13 _) q641
   have q643 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q57 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q16 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13)
     (Tropic.Op.inv q13 q62) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q644 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q49 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))
   have q645 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q643 q644
   have q646 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q16 (nat_lit 2) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) (Tropic.Op.inv q13 q62) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q13)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q647 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q57 (nat_lit 2) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) (Tropic.Op.inv q13 q62) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q13)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q648 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q646 q647 q99
   have q649 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q645 q648 q644
   have q650 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 q49 q63) (Tropic.X.NF.atom q13 q49) q642 q649
   have q651 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q13 q49 q63) (@share_value _ _))
   have q652 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q49 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q654 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q49 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q655 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 2, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q57 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q16
     (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) (Tropic.Op.inv q13 q62) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))))
   have q656 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q654 q655
   have q657 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 2, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q57 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q16
     (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) (Tropic.Op.inv q13 q62) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)))))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q16 (nat_lit 2) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) (Tropic.Op.inv q13 q62) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q57 (nat_lit 2) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) (Tropic.Op.inv q13 q62) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q13))))))
   have q658 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q656 q657
   have q660 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q643 q648 q99
   have q663 := fun (q605 : ¬Tropic.Promo q13 true q63 q49) => have q653 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q13 q63 _ q49 _ (Tropic.X.NF.atom q13 q49) q605) q652 :); have q659 := (Tropic.X.D.plus _ _ _ _ _ _ q653
     (Tropic.X.D.good _ _ q63 _ _ _ q650 q651) q658 :); have q661 := (Tropic.Step.sign_zero _ _ q613 (Tropic.X.D.doneNeg _ _ _ _ _ q659 q642 q660) :); (Tropic.Step.prod_nz _ q59 _ _ (Tropic.Op.divRow q13 q59 q62) q543 q588 q661 :)
   have q665 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q57 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q16 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13)
     (Tropic.Op.inv q13 q62) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q666 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q16 (nat_lit 2) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) (Tropic.Op.inv q13 q62) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q13)))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q667 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q57 (nat_lit 2) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) (Tropic.Op.inv q13 q62) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q13)))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q668 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q666 q667 q99
   have q669 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q665 q668 q99
   have q670 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q13 q49 q63) (@share_value _ _))
   have q671 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q652 q643 q99
   have q672 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q671 q648 q99
   have q673 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q49 _ _ _ q650 q670) q672
   have q674 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q49 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))
   have q675 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q643 q674
   have q676 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q675 q648 q674
   have q680 := fun (q604 : ¬Tropic.Cmp q13 q68 q49 q63) => have q664 := (Tropic.X.D.small q13 true q49 true q63 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨2, 0, 0⟩) (@Cash.Proof.pre
     (Hy ℝ) (Tropic.X.NF.setup q13) q57 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q16 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) (Tropic.Op.inv q13 q62) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q13)))))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q16 (nat_lit 2) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q13) (Tropic.Op.inv q13 q62) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q57
     (nat_lit 2) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) (Tropic.Op.inv q13 q62) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))))) q642 q604 :); have q677 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q664 q669) q673 q676 :); have q678 := (Tropic.X.D.doneNeg _ _ _ _ _ q677 (Tropic.X.NF.atom q13 q49) q654 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q663) q678 :)
   have q693 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) q88 rfl
   have q696 := fun (q691 : Tropic.Good q13 false false q497) => have q692 := (Tropic.X.D.good _ _ q27 _ _ q500 q503 (Tropic.Step.of_zero q13 q497 true q691) :); have q694 := (Tropic.X.D.doneNeg _ _ _ _ _
     (Tropic.X.D.scale _ _ _ _ _ _ _ _ q692 q693) (Tropic.X.NF.one q13) q107 :); (Tropic.Step.cmp_link q13 q2 q36 q27 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q37) (Tropic.Step.sign_zero _ _ q93 q694) :)
   have q697 := Tropic.X.D.good _ _ q497 _ q27 _ (Tropic.X.NF.one q13) q93
   have q698 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q697 q499) q503
   have q699 := Tropic.Step.prod_sign q13 q19 q497 q506 rfl false false (Cash.NSARules.nat_nonneg q18) q698
   have q700 := Tropic.X.D.good _ _ q19 _ _ _ (Tropic.X.NF.atom q13 q16) (Classical.byContradiction q208)
   have q701 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q702 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q525 q701 q99
   have q704 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q22)
   have q705 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q525 q704
   have q706 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q728 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) q509 rfl
   have q729 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q57 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)))
   have q730 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 3⟩) (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) q729 rfl
   have q731 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q22) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 3⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q57
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))
   have q732 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q728 q730 q731
   have q733 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q19 _ _ _ q515 q517) q732
   have q734 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) q29 rfl
   have q735 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 3⟩) (⟨1, 0, 0⟩) (⟨0, 1, 3⟩) q29 rfl
   have q736 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 3⟩) (⟨1, 0, 0⟩) (⟨0, 1, 3⟩) q729 rfl
   have q737 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 3⟩) q24) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 3⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q57
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))
   have q738 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q735 q736 q737
   have q740 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q24 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
   have q741 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 3⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q57 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))
   have q742 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q740 q741
   have q744 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q57 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
   have q745 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q22)
   have q746 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q744 q745
   have q775 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q13 _ q69 _ (@Tropic.Mag.ofUnit q13 _ q69 _ (@Tropic.Mag.ofOne q13 _ _ q79)) 4) _ q126
   let q778 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q10 (nat_lit 1) q549)
   have q779 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) q10 _ _ _ 1 q570
   have q780 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q779 rfl
   have q781 := Tropic.X.NF.mul q13 q10 q44 q45 q95 q550 q778 (@Eq.refl (Hy ℝ) q45) (Tropic.X.NF.atom q13 q10) (Tropic.X.NF.atom q13 q44) q780
   have q783 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q10 (nat_lit 1) q549) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q784 := Tropic.Op.subRow q13 q52 (hnatCast (k * HFinset.card w.S))
   have q785 := Tropic.Op.aliasEq q13 (hnatCast (k * HFinset.card w.S)) q45 (Cash.NSARules.nat_mul k (HFinset.card w.S))
   have q786 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q10 (nat_lit 1) q549)
   have q787 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q786 (@Eq.refl Bool true)
   have q788 := Tropic.X.NF.scale q13 q45 (hnatCast (k * HFinset.card w.S)) q778 q778 0 1 0 0 (@Eq.refl Bool true) q785 q781 q787
   have q789 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) q365
   have q790 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q10 (nat_lit 1) q549) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q791 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q790 q789
   have q792 := Tropic.X.NF.sub _ _ _ _ _ _ _ q784 (Tropic.X.NF.atom q13 q52) q788 q791
   have q793 := Tropic.X.Map.eq q13 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal (HFinset.card S) (k * HFinset.card w.S)
   have q794 := @Iff.mp _ (Tropic.Good q13 false false (Tropic.Op.sub q13 q52 (hnatCast (k * HFinset.card w.S)))) q793 h
   have q795 := Tropic.X.D.good _ _ q52 _ _ _ q792 (Tropic.Step.of_zero _ _ true q794)
   have q796 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q369 q790 q99
   have q797 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q364)
   have q798 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q790 q797
   have q800 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q364 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q807 := Tropic.spot_intro q13 (({ base := 133, env := Tropic.fork q13 20 (Tropic.fork q13 9 (Tropic.fork q13 4 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q27) fun h => q15) (Tropic.fork q13 2 (fun h => Tropic.Step.cost q13 q15)
                                            (Tropic.fork q13 3 (fun h => q36) fun h => q11 ^ 3))) (Tropic.fork q13 6 (Tropic.fork q13 5 (fun h => q9) fun h => q11) (Tropic.fork q13 7 (fun h => Tropic.Op.pow q13 q11 2) (Tropic.fork q13 8
                                            (fun h => q39) fun h => q40)))) (Tropic.fork q13 14 (Tropic.fork q13 11 (Tropic.fork q13 10 (fun h => Tropic.Op.inv q13 q40) fun h => q41) (Tropic.fork q13 12 (fun h => q42) (Tropic.fork q13 13
                                            (fun h => q43) fun h => q10))) (Tropic.fork q13 17 (Tropic.fork q13 15 (fun h => q44) (Tropic.fork q13 16 (fun h => q45) fun h => q46)) (Tropic.fork q13 18 (fun h => q47) (Tropic.fork q13 19
                                            (fun h => q48) fun h => q40 ^ 2))))) (Tropic.fork q13 31 (Tropic.fork q13 25 (Tropic.fork q13 22 (Tropic.fork q13 21 (fun h => q49) fun h => q50) (Tropic.fork q13 23 (fun h => q21)
     (Tropic.fork q13 24 (fun h => q51) fun h => q53))) (Tropic.fork q13 28 (Tropic.fork q13 26 (fun h => Tropic.Op.pow q13 q53 2) (Tropic.fork q13 27 (fun h => q54) fun h => q55)) (Tropic.fork q13 29 (fun h => Tropic.Op.inv q13 q55)
     (Tropic.fork q13 30 (fun h => q56) fun h => q58)))) (Tropic.fork q13 36 (Tropic.fork q13 33 (Tropic.fork q13 32 (fun h => q59) fun h => q60) (Tropic.fork q13 34 (fun h => Tropic.Op.pow q13 q60 2) (Tropic.fork q13 35 (fun h => q61)
     fun h => q62))) (Tropic.fork q13 39 (Tropic.fork q13 37 (fun h => Tropic.Op.inv q13 q62) (Tropic.fork q13 38 (fun h => q63) fun h => q19)) (Tropic.fork q13 40 (fun h => q52) (Tropic.fork q13 41 (fun h => q66) fun h =>
     q16))))) } : (Tropic.Basis q13)) :) 14 q10 133 rfl rfl
   have q808 := Tropic.spot_intro q13 (({ base := 133, env := Tropic.fork q13 20 (Tropic.fork q13 9 (Tropic.fork q13 4 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q27) fun h => q15) (Tropic.fork q13 2 (fun h => Tropic.Step.cost q13 q15)
                                            (Tropic.fork q13 3 (fun h => q36) fun h => q11 ^ 3))) (Tropic.fork q13 6 (Tropic.fork q13 5 (fun h => q9) fun h => q11) (Tropic.fork q13 7 (fun h => Tropic.Op.pow q13 q11 2) (Tropic.fork q13 8
                                            (fun h => q39) fun h => q40)))) (Tropic.fork q13 14 (Tropic.fork q13 11 (Tropic.fork q13 10 (fun h => Tropic.Op.inv q13 q40) fun h => q41) (Tropic.fork q13 12 (fun h => q42) (Tropic.fork q13 13
                                            (fun h => q43) fun h => q10))) (Tropic.fork q13 17 (Tropic.fork q13 15 (fun h => q44) (Tropic.fork q13 16 (fun h => q45) fun h => q46)) (Tropic.fork q13 18 (fun h => q47) (Tropic.fork q13 19
                                            (fun h => q48) fun h => q40 ^ 2))))) (Tropic.fork q13 31 (Tropic.fork q13 25 (Tropic.fork q13 22 (Tropic.fork q13 21 (fun h => q49) fun h => q50) (Tropic.fork q13 23 (fun h => q21)
     (Tropic.fork q13 24 (fun h => q51) fun h => q53))) (Tropic.fork q13 28 (Tropic.fork q13 26 (fun h => Tropic.Op.pow q13 q53 2) (Tropic.fork q13 27 (fun h => q54) fun h => q55)) (Tropic.fork q13 29 (fun h => Tropic.Op.inv q13 q55)
     (Tropic.fork q13 30 (fun h => q56) fun h => q58)))) (Tropic.fork q13 36 (Tropic.fork q13 33 (Tropic.fork q13 32 (fun h => q59) fun h => q60) (Tropic.fork q13 34 (fun h => Tropic.Op.pow q13 q60 2) (Tropic.fork q13 35 (fun h => q61)
     fun h => q62))) (Tropic.fork q13 39 (Tropic.fork q13 37 (fun h => Tropic.Op.inv q13 q62) (Tropic.fork q13 38 (fun h => q63) fun h => q19)) (Tropic.fork q13 40 (fun h => q52) (Tropic.fork q13 41 (fun h => q66) fun h =>
     q16))))) } : (Tropic.Basis q13)) :) 15 q44 133 rfl rfl
   have q809 := Tropic.spot_intro q13 (({ base := 133, env := Tropic.fork q13 20 (Tropic.fork q13 9 (Tropic.fork q13 4 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q27) fun h => q15) (Tropic.fork q13 2 (fun h => Tropic.Step.cost q13 q15)
                                            (Tropic.fork q13 3 (fun h => q36) fun h => q11 ^ 3))) (Tropic.fork q13 6 (Tropic.fork q13 5 (fun h => q9) fun h => q11) (Tropic.fork q13 7 (fun h => Tropic.Op.pow q13 q11 2) (Tropic.fork q13 8
                                            (fun h => q39) fun h => q40)))) (Tropic.fork q13 14 (Tropic.fork q13 11 (Tropic.fork q13 10 (fun h => Tropic.Op.inv q13 q40) fun h => q41) (Tropic.fork q13 12 (fun h => q42) (Tropic.fork q13 13
                                            (fun h => q43) fun h => q10))) (Tropic.fork q13 17 (Tropic.fork q13 15 (fun h => q44) (Tropic.fork q13 16 (fun h => q45) fun h => q46)) (Tropic.fork q13 18 (fun h => q47) (Tropic.fork q13 19
                                            (fun h => q48) fun h => q40 ^ 2))))) (Tropic.fork q13 31 (Tropic.fork q13 25 (Tropic.fork q13 22 (Tropic.fork q13 21 (fun h => q49) fun h => q50) (Tropic.fork q13 23 (fun h => q21)
     (Tropic.fork q13 24 (fun h => q51) fun h => q53))) (Tropic.fork q13 28 (Tropic.fork q13 26 (fun h => Tropic.Op.pow q13 q53 2) (Tropic.fork q13 27 (fun h => q54) fun h => q55)) (Tropic.fork q13 29 (fun h => Tropic.Op.inv q13 q55)
     (Tropic.fork q13 30 (fun h => q56) fun h => q58)))) (Tropic.fork q13 36 (Tropic.fork q13 33 (Tropic.fork q13 32 (fun h => q59) fun h => q60) (Tropic.fork q13 34 (fun h => Tropic.Op.pow q13 q60 2) (Tropic.fork q13 35 (fun h => q61)
     fun h => q62))) (Tropic.fork q13 39 (Tropic.fork q13 37 (fun h => Tropic.Op.inv q13 q62) (Tropic.fork q13 38 (fun h => q63) fun h => q19)) (Tropic.fork q13 40 (fun h => q52) (Tropic.fork q13 41 (fun h => q66) fun h =>
     q16))))) } : (Tropic.Basis q13)) :) 16 q45 133 rfl rfl
   have q814 := Tropic.Mag.ofUnit _ _ q69 _ (@Tropic.Mag.negUnit q13 _ _ (@Tropic.Mag.ofInv q13 _ q15 _ q80 q16 _ (@Tropic.spot_intro q13 _ 42 q16 133 rfl rfl) rfl q76))
   have q827 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q549 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q828 := Tropic.X.D.good _ _ q44 _ q27 _ (Tropic.X.NF.one q13) q93
   have q830 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q549)
   have q831 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q97 q830
   have q842 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q94 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q843 := Tropic.X.D.good _ _ q10 _ q27 _ (Tropic.X.NF.one q13) q93
   have q844 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q94)
   have q845 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q97 q844
   have q864 := Tropic.spot_intro q13 (({ base := 133, env := Tropic.fork q13 20 (Tropic.fork q13 9 (Tropic.fork q13 4 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q27) fun h => q15) (Tropic.fork q13 2 (fun h => Tropic.Step.cost q13 q15)
                                            (Tropic.fork q13 3 (fun h => q36) fun h => q11 ^ 3))) (Tropic.fork q13 6 (Tropic.fork q13 5 (fun h => q9) fun h => q11) (Tropic.fork q13 7 (fun h => Tropic.Op.pow q13 q11 2) (Tropic.fork q13 8
                                            (fun h => q39) fun h => q40)))) (Tropic.fork q13 14 (Tropic.fork q13 11 (Tropic.fork q13 10 (fun h => Tropic.Op.inv q13 q40) fun h => q41) (Tropic.fork q13 12 (fun h => q42) (Tropic.fork q13 13
                                            (fun h => q43) fun h => q10))) (Tropic.fork q13 17 (Tropic.fork q13 15 (fun h => q44) (Tropic.fork q13 16 (fun h => q45) fun h => q46)) (Tropic.fork q13 18 (fun h => q47) (Tropic.fork q13 19
                                            (fun h => q48) fun h => q40 ^ 2))))) (Tropic.fork q13 31 (Tropic.fork q13 25 (Tropic.fork q13 22 (Tropic.fork q13 21 (fun h => q49) fun h => q50) (Tropic.fork q13 23 (fun h => q21)
     (Tropic.fork q13 24 (fun h => q51) fun h => q53))) (Tropic.fork q13 28 (Tropic.fork q13 26 (fun h => Tropic.Op.pow q13 q53 2) (Tropic.fork q13 27 (fun h => q54) fun h => q55)) (Tropic.fork q13 29 (fun h => Tropic.Op.inv q13 q55)
     (Tropic.fork q13 30 (fun h => q56) fun h => q58)))) (Tropic.fork q13 36 (Tropic.fork q13 33 (Tropic.fork q13 32 (fun h => q59) fun h => q60) (Tropic.fork q13 34 (fun h => Tropic.Op.pow q13 q60 2) (Tropic.fork q13 35 (fun h => q61)
     fun h => q62))) (Tropic.fork q13 39 (Tropic.fork q13 37 (fun h => Tropic.Op.inv q13 q62) (Tropic.fork q13 38 (fun h => q63) fun h => q19)) (Tropic.fork q13 40 (fun h => q52) (Tropic.fork q13 41 (fun h => q66) fun h =>
     q16))))) } : (Tropic.Basis q13)) :) 4 (q11 ^ 3 :) 133 rfl rfl
   have q865 := Tropic.spot_intro q13 (({ base := 133, env := Tropic.fork q13 20 (Tropic.fork q13 9 (Tropic.fork q13 4 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q27) fun h => q15) (Tropic.fork q13 2 (fun h => Tropic.Step.cost q13 q15)
                                            (Tropic.fork q13 3 (fun h => q36) fun h => q11 ^ 3))) (Tropic.fork q13 6 (Tropic.fork q13 5 (fun h => q9) fun h => q11) (Tropic.fork q13 7 (fun h => Tropic.Op.pow q13 q11 2) (Tropic.fork q13 8
                                            (fun h => q39) fun h => q40)))) (Tropic.fork q13 14 (Tropic.fork q13 11 (Tropic.fork q13 10 (fun h => Tropic.Op.inv q13 q40) fun h => q41) (Tropic.fork q13 12 (fun h => q42) (Tropic.fork q13 13
                                            (fun h => q43) fun h => q10))) (Tropic.fork q13 17 (Tropic.fork q13 15 (fun h => q44) (Tropic.fork q13 16 (fun h => q45) fun h => q46)) (Tropic.fork q13 18 (fun h => q47) (Tropic.fork q13 19
                                            (fun h => q48) fun h => q40 ^ 2))))) (Tropic.fork q13 31 (Tropic.fork q13 25 (Tropic.fork q13 22 (Tropic.fork q13 21 (fun h => q49) fun h => q50) (Tropic.fork q13 23 (fun h => q21)
     (Tropic.fork q13 24 (fun h => q51) fun h => q53))) (Tropic.fork q13 28 (Tropic.fork q13 26 (fun h => Tropic.Op.pow q13 q53 2) (Tropic.fork q13 27 (fun h => q54) fun h => q55)) (Tropic.fork q13 29 (fun h => Tropic.Op.inv q13 q55)
     (Tropic.fork q13 30 (fun h => q56) fun h => q58)))) (Tropic.fork q13 36 (Tropic.fork q13 33 (Tropic.fork q13 32 (fun h => q59) fun h => q60) (Tropic.fork q13 34 (fun h => Tropic.Op.pow q13 q60 2) (Tropic.fork q13 35 (fun h => q61)
     fun h => q62))) (Tropic.fork q13 39 (Tropic.fork q13 37 (fun h => Tropic.Op.inv q13 q62) (Tropic.fork q13 38 (fun h => q63) fun h => q19)) (Tropic.fork q13 40 (fun h => q52) (Tropic.fork q13 41 (fun h => q66) fun h =>
     q16))))) } : (Tropic.Basis q13)) :) 5 q9 133 rfl rfl
   have q866 := Tropic.checked q13 (({ base := 133, env := Tropic.fork q13 20 (Tropic.fork q13 9 (Tropic.fork q13 4 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q27) fun h => q15) (Tropic.fork q13 2 (fun h => Tropic.Step.cost q13 q15)
                                         (Tropic.fork q13 3 (fun h => q36) fun h => q11 ^ 3))) (Tropic.fork q13 6 (Tropic.fork q13 5 (fun h => q9) fun h => q11) (Tropic.fork q13 7 (fun h => Tropic.Op.pow q13 q11 2) (Tropic.fork q13 8
                                         (fun h => q39) fun h => q40)))) (Tropic.fork q13 14 (Tropic.fork q13 11 (Tropic.fork q13 10 (fun h => Tropic.Op.inv q13 q40) fun h => q41) (Tropic.fork q13 12 (fun h => q42) (Tropic.fork q13 13
                                         (fun h => q43) fun h => q10))) (Tropic.fork q13 17 (Tropic.fork q13 15 (fun h => q44) (Tropic.fork q13 16 (fun h => q45) fun h => q46)) (Tropic.fork q13 18 (fun h => q47) (Tropic.fork q13 19
                                         (fun h => q48) fun h => q40 ^ 2))))) (Tropic.fork q13 31 (Tropic.fork q13 25 (Tropic.fork q13 22 (Tropic.fork q13 21 (fun h => q49) fun h => q50) (Tropic.fork q13 23 (fun h => q21)
     (Tropic.fork q13 24 (fun h => q51) fun h => q53))) (Tropic.fork q13 28 (Tropic.fork q13 26 (fun h => Tropic.Op.pow q13 q53 2) (Tropic.fork q13 27 (fun h => q54) fun h => q55)) (Tropic.fork q13 29 (fun h => Tropic.Op.inv q13 q55)
     (Tropic.fork q13 30 (fun h => q56) fun h => q58)))) (Tropic.fork q13 36 (Tropic.fork q13 33 (Tropic.fork q13 32 (fun h => q59) fun h => q60) (Tropic.fork q13 34 (fun h => Tropic.Op.pow q13 q60 2) (Tropic.fork q13 35 (fun h => q61)
     fun h => q62))) (Tropic.fork q13 39 (Tropic.fork q13 37 (fun h => Tropic.Op.inv q13 q62) (Tropic.fork q13 38 (fun h => q63) fun h => q19)) (Tropic.fork q13 40 (fun h => q52) (Tropic.fork q13 41 (fun h => q66) fun h =>
     q16))))) } : (Tropic.Basis q13)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 6)) (Tropic.Pack.spot (Nat.pow 133 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 7))))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 8)) (Tropic.Pack.spot (Nat.pow 133 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 4)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 133 9)) (Tropic.Pack.spot (Nat.pow 133 10)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 11)) (Tropic.Pack.spot (Nat.pow 133 10))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 133 12)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 12)) (Tropic.Pack.spot (Nat.pow 133 12))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 133 13)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 5))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 133 14)) (Tropic.Pack.spot (Nat.pow 133 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 16)))) 3) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 11)) (Tropic.Pack.spot
     (Nat.pow 133 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 17)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 18))
     (Tropic.Pack.spot (Nat.pow 133 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 9)) (Tropic.Pack.spot (Nat.pow 133 9))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 133 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 21)) (Tropic.Pack.spot (Nat.pow 133 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 22))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 22)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 19)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 133 23)) (Tropic.Pack.spot (Nat.pow 133 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 24))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 25)) (Tropic.Pack.spot (Nat.pow 133 25)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 26))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 27)) (Tropic.Pack.spot (Nat.pow 133 26))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 133 28)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 28)) (Tropic.Pack.spot (Nat.pow 133 29))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 24)) (Tropic.Pack.spot (Nat.pow 133 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 30))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 31))
     (Tropic.Pack.spot (Nat.pow 133 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 32))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 33)) (Tropic.Pack.spot
     (Nat.pow 133 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 34))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 35)) (Tropic.Pack.spot (Nat.pow 133 34))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 133 36))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 36)) (Tropic.Pack.spot (Nat.pow 133 37)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 133 32)) (Tropic.Pack.spot (Nat.pow 133 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 38))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 8)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 133 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 25)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 27))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 133 35)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 33)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 39)))) 2))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 30)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 16)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 133 40)))) 3))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 33)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 15)))) 3) (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 14)))) 3)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 38)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 133 21)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 40)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 25)))) 3) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 133 39)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 31)))) 2)))))))) 133 rfl rfl
   have q871 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) q509 rfl
   have q878 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q13 _ q69 q68 q11 _ q122 q39 _ (@Tropic.spot_intro q13 _ 8 q39 133 rfl rfl) (Classical.byContradiction q119) (Tropic.Step.cmp_link _ q68 _ _ q111 q38)
     (Tropic.Mag.leftMark _ _ _ _ q70)) _ (@Tropic.Mag.plus q13 _ q69 _ q601 _ (@Tropic.Mag.weak q13 _ q69 q68 q60 _ q564 q61 _ (@Tropic.spot_intro q13 _ 35 q61 133 rfl rfl) (Classical.byContradiction q576)
     (Tropic.Step.cmp_link _ q68 _ _ q562 q38) (Tropic.Mag.leftMark _ _ _ _ q70)))
   have q884 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 3, 0⟩) (⟨1, 0, 0⟩) (⟨0, 3, 0⟩) q88 rfl
   have q885 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   have q886 := Tropic.Op.aliasEq q13 (hnatCast 3) 3 (@Cash.NSARules.nat_num _ q885)
   have q887 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) q88 rfl
   let q888 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨3, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))
   have q889 := Tropic.X.NF.scale q13 q27 3 q90 q888 0 3 2 0 rfl (Tropic.Op.castRow q13 3) (Tropic.X.NF.one q13) q887
   have q890 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) q88 rfl
   have q891 := Tropic.X.NF.scale q13 3 (hnatCast 3) q888 q888 0 1 0 0 rfl q886 q889 q890
   have q892 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) q507 q888
   let q893 := q65 + hnatCast 3
   let q894 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q888 q507
   have q895 := Tropic.X.NF.add q13 q65 (hnatCast 3) q893 q507 q888 q894 rfl q511 q891 q892
   have q896 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q888 q507
   have q897 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q890 q510 q896
   let q898 : (Hy ℝ) := hnatCast (q64 + 3)
   have q899 := Tropic.X.NF.scale q13 q893 q898 q894 q894 0 1 0 0 rfl (@Tropic.Op.aliasEq q13 _ _ (@Cash.NSARules.nat_add q64 _)) q895 q897
   have q900 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) q521
   have q901 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)) (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
   have q902 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q22 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have q903 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q901 q902 q99
   have q904 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q903 q900
   have q905 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 q57 q898) (Tropic.X.NF.atom q13 q57) q899 q904
   let q906 : (Hy ℝ) := hnatCast (q18 + 1)
   let q907 := q906 * q497
   let q908 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q90 q23
   let q909 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q500 q507
   have q910 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q509 rfl
   have q911 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q90 q23
   have q912 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q89 q910 q911
   have q913 := Tropic.Op.aliasEq q13 q906 (q19 + hnatCast 1) (Cash.NSARules.nat_add q18 1)
   have q914 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) q23 q90
   have q915 := Tropic.X.NF.add q13 q19 (hnatCast 1) (q19 + hnatCast 1) q23 q90 q908 rfl (Tropic.X.NF.atom q13 q19) q91 q914
   have q916 := Tropic.X.NF.scale q13 (q19 + hnatCast 1) q906 q908 q908 0 1 0 0 (@Eq.refl Bool true) q913 q915 q912
   have q917 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q500 q507
   have q918 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q502 q505 q917
   have q919 := Tropic.X.NF.mul q13 q906 q497 q907 q908 q500 q909 (@Eq.refl (Hy ℝ) q907) q916 q503 q918
   have q920 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q502 q510 q917
   let q921 : (Hy ℝ) := hnatCast ((q18 + 1) * 4)
   have q922 := Tropic.X.NF.scale q13 q907 q921 q909 q909 0 1 0 0 rfl (@Tropic.Op.aliasEq q13 _ _ (@Cash.NSARules.nat_mul _ _)) q919 q920
   have q923 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) q909
   have q924 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q512 q923
   have q925 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 q921 q57) q922 (Tropic.X.NF.atom q13 q57) q924
   have q926 := Tropic.Op.subRow q13 (Tropic.Op.sub q13 q921 q57) q27
   have q927 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)) (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) rfl
   have q928 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q927 q917
   have q929 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q909 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q57 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q13))))
   have q930 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q928 q929
   have q931 := Tropic.X.NF.sub _ _ _ _ _ _ _ q926 q925 (Tropic.X.NF.one q13) q930
   have q932 := And.right (And.right (Cash.NSARules.nat_div w.n 4))
   have q934 := Tropic.Op.aliasEq q13 (hnatCast 0) q14 Cash.NSARules.nat_zero
   have q935 := @Cash.Proof.mzr (Hy ℝ) (Tropic.X.NF.setup q13) q90
   have q936 := Tropic.X.NF.scale q13 q14 (hnatCast 0) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) 0 1 0 0 rfl q934 rfl q935
   have q937 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) q500
   have q938 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 q497 (hnatCast 0)) q503 q936 q937
   have q939 := Tropic.X.Map.eq q13 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal 4 0
   have q944 := fun (q933 : @Eq (NSA.Obj.El (fixed ℕ)) 4 0) => have q940 := (@Iff.mp _ (Tropic.Good q13 false false (Tropic.Op.sub q13 q497 (hnatCast 0))) q939 q933 :); have q941 := (Tropic.X.D.good _ _ q27 _ _ _ q938
     (Tropic.Step.of_zero _ _ true q940) :); have q942 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q941 q693) (Tropic.X.NF.one q13) q107 :);
     (Tropic.Step.cmp_link q13 q2 q36 q27 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q37) (Tropic.Step.sign_zero _ _ q93 q942) :)
   have q945 := Tropic.X.Map.strict q13 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal ((q18 + 1) * 4) w.n
   have q946 := @Iff.mp _ (¬Tropic.Good q13 true true (Tropic.Op.sub q13 q921 q57)) q945 (Tropic.Op.orElim _ _ (And.left q932) q944)
   have q947 := Tropic.X.Map.gap q13 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal ((q18 + 1) * 4) w.n rfl
   have q948 := Tropic.X.D.good _ true (Tropic.Op.sub q13 q57 q898) false _ _ q931 (Tropic.X.Gap.pos _ _ q947 q946)
   have q949 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
   have q950 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q949 q518 q99
   have q951 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q950 q512 q99
   have q952 := Tropic.X.D.good _ _ q66 _ _ _ q905 (Tropic.X.D.doneNeg _ _ _ _ _ q948 q905 q951)
   have q953 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q903 q526 q99
   have q954 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) q507
   have q955 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q901 q954
   have q956 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q507 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q57 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q13))))
   have q957 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q955 q956
   have q973 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) q507 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q24)
   have q974 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q24) q507) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13)
     (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q57 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))
   have q975 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q973 q974
   have q977 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q902 q534
   have q978 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q24) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q57
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))
   have q979 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q977 q978
   have q981 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q537 q512 q99
   have q988 := Tropic.checked q13 (({ base := 133, env := Tropic.fork q13 20 (Tropic.fork q13 9 (Tropic.fork q13 4 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q27) fun h => q15) (Tropic.fork q13 2 (fun h => Tropic.Step.cost q13 q15)
                                         (Tropic.fork q13 3 (fun h => q36) fun h => q11 ^ 3))) (Tropic.fork q13 6 (Tropic.fork q13 5 (fun h => q9) fun h => q11) (Tropic.fork q13 7 (fun h => Tropic.Op.pow q13 q11 2) (Tropic.fork q13 8
                                         (fun h => q39) fun h => q40)))) (Tropic.fork q13 14 (Tropic.fork q13 11 (Tropic.fork q13 10 (fun h => Tropic.Op.inv q13 q40) fun h => q41) (Tropic.fork q13 12 (fun h => q42) (Tropic.fork q13 13
                                         (fun h => q43) fun h => q10))) (Tropic.fork q13 17 (Tropic.fork q13 15 (fun h => q44) (Tropic.fork q13 16 (fun h => q45) fun h => q46)) (Tropic.fork q13 18 (fun h => q47) (Tropic.fork q13 19
                                         (fun h => q48) fun h => q40 ^ 2))))) (Tropic.fork q13 31 (Tropic.fork q13 25 (Tropic.fork q13 22 (Tropic.fork q13 21 (fun h => q49) fun h => q50) (Tropic.fork q13 23 (fun h => q21)
     (Tropic.fork q13 24 (fun h => q51) fun h => q53))) (Tropic.fork q13 28 (Tropic.fork q13 26 (fun h => Tropic.Op.pow q13 q53 2) (Tropic.fork q13 27 (fun h => q54) fun h => q55)) (Tropic.fork q13 29 (fun h => Tropic.Op.inv q13 q55)
     (Tropic.fork q13 30 (fun h => q56) fun h => q58)))) (Tropic.fork q13 36 (Tropic.fork q13 33 (Tropic.fork q13 32 (fun h => q59) fun h => q60) (Tropic.fork q13 34 (fun h => Tropic.Op.pow q13 q60 2) (Tropic.fork q13 35 (fun h => q61)
     fun h => q62))) (Tropic.fork q13 39 (Tropic.fork q13 37 (fun h => Tropic.Op.inv q13 q62) (Tropic.fork q13 38 (fun h => q63) fun h => q19)) (Tropic.fork q13 40 (fun h => q52) (Tropic.fork q13 41 (fun h => q66) fun h =>
     q16))))) } : (Tropic.Basis q13)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 133 0)) 4) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 6)) (Tropic.Pack.spot (Nat.pow 133 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 133 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 8)) (Tropic.Pack.spot (Nat.pow 133 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 4)))))
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 9)) (Tropic.Pack.spot (Nat.pow 133 10)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 133 11)) (Tropic.Pack.spot (Nat.pow 133 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 12)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 12)) (Tropic.Pack.spot
     (Nat.pow 133 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 5)))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 14)) (Tropic.Pack.spot (Nat.pow 133 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 16)))) 3) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 11)) (Tropic.Pack.spot (Nat.pow 133 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 17))))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 18)) (Tropic.Pack.spot (Nat.pow 133 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 133 9)) (Tropic.Pack.spot (Nat.pow 133 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 21)) (Tropic.Pack.spot
     (Nat.pow 133 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 22)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 22)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 19)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 1)) (Tropic.Pack.spot (Nat.pow 133 42)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 23))
     (Tropic.Pack.spot (Nat.pow 133 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 24)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 25)) (Tropic.Pack.spot (Nat.pow 133 25)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 26)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 27)) (Tropic.Pack.spot (Nat.pow 133 26))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 133 28)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 28)) (Tropic.Pack.spot (Nat.pow 133 29)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 24)) (Tropic.Pack.spot (Nat.pow 133 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 30))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 31))
     (Tropic.Pack.spot (Nat.pow 133 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 32))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 33)) (Tropic.Pack.spot
     (Nat.pow 133 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 34))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 35)) (Tropic.Pack.spot (Nat.pow 133 34))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 133 36))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 36)) (Tropic.Pack.spot (Nat.pow 133 37)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 133 32)) (Tropic.Pack.spot (Nat.pow 133 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 38))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 0)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 39)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 0)))) 2) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 133 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 6)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 25)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 133 27)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 35)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 33))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 133 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 39)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 30)))) (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 40)))) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 33))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 15)))) 3) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 14)))) 3)) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 133 38)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 21)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 40)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 133 25)))) 3) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 42)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 31)))) 2)))))))) 133 rfl rfl
   have q993 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q364)
   have q995 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q107 q800 q99
   have q1020 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q13 _ q69 _ (@Tropic.Mag.ofUnit q13 _ q69 _ (@Tropic.Mag.ofOne q13 _ _ q79)) 7) _ q126
   have q1041 := Tropic.checked q13 (({ base := 133, env := Tropic.fork q13 20 (Tropic.fork q13 9 (Tropic.fork q13 4 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q27) fun h => q15) (Tropic.fork q13 2 (fun h => Tropic.Step.cost q13 q15)
                                          (Tropic.fork q13 3 (fun h => q36) fun h => q11 ^ 3))) (Tropic.fork q13 6 (Tropic.fork q13 5 (fun h => q9) fun h => q11) (Tropic.fork q13 7 (fun h => Tropic.Op.pow q13 q11 2) (Tropic.fork q13 8
                                          (fun h => q39) fun h => q40)))) (Tropic.fork q13 14 (Tropic.fork q13 11 (Tropic.fork q13 10 (fun h => Tropic.Op.inv q13 q40) fun h => q41) (Tropic.fork q13 12 (fun h => q42) (Tropic.fork q13 13
                                          (fun h => q43) fun h => q10))) (Tropic.fork q13 17 (Tropic.fork q13 15 (fun h => q44) (Tropic.fork q13 16 (fun h => q45) fun h => q46)) (Tropic.fork q13 18 (fun h => q47) (Tropic.fork q13 19
                                          (fun h => q48) fun h => q40 ^ 2))))) (Tropic.fork q13 31 (Tropic.fork q13 25 (Tropic.fork q13 22 (Tropic.fork q13 21 (fun h => q49) fun h => q50) (Tropic.fork q13 23 (fun h => q21)
     (Tropic.fork q13 24 (fun h => q51) fun h => q53))) (Tropic.fork q13 28 (Tropic.fork q13 26 (fun h => Tropic.Op.pow q13 q53 2) (Tropic.fork q13 27 (fun h => q54) fun h => q55)) (Tropic.fork q13 29 (fun h => Tropic.Op.inv q13 q55)
     (Tropic.fork q13 30 (fun h => q56) fun h => q58)))) (Tropic.fork q13 36 (Tropic.fork q13 33 (Tropic.fork q13 32 (fun h => q59) fun h => q60) (Tropic.fork q13 34 (fun h => Tropic.Op.pow q13 q60 2) (Tropic.fork q13 35 (fun h => q61)
     fun h => q62))) (Tropic.fork q13 39 (Tropic.fork q13 37 (fun h => Tropic.Op.inv q13 q62) (Tropic.fork q13 38 (fun h => q63) fun h => q19)) (Tropic.fork q13 40 (fun h => q52) (Tropic.fork q13 41 (fun h => q66) fun h =>
     q16))))) } : (Tropic.Basis q13)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 133 0)) 3) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 6)) (Tropic.Pack.spot (Nat.pow 133 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 133 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 8)) (Tropic.Pack.spot (Nat.pow 133 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 4)))))
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 9)) (Tropic.Pack.spot (Nat.pow 133 10)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 133 11)) (Tropic.Pack.spot (Nat.pow 133 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 12)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 12)) (Tropic.Pack.spot
     (Nat.pow 133 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 5)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 11)) (Tropic.Pack.spot (Nat.pow 133 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 17)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 18)) (Tropic.Pack.spot (Nat.pow 133 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 19))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 133 9)) (Tropic.Pack.spot (Nat.pow 133 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 21)) (Tropic.Pack.spot
     (Nat.pow 133 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 22)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 22)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 19)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 23)) (Tropic.Pack.spot (Nat.pow 133 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 24))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 133 25)) (Tropic.Pack.spot (Nat.pow 133 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 26))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 27))
     (Tropic.Pack.spot (Nat.pow 133 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 28)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 28)) (Tropic.Pack.spot (Nat.pow 133 29))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 24)) (Tropic.Pack.spot (Nat.pow 133 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 30)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 31)) (Tropic.Pack.spot (Nat.pow 133 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 32))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 33)) (Tropic.Pack.spot (Nat.pow 133 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 34))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 133 35)) (Tropic.Pack.spot (Nat.pow 133 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 36))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 36))
     (Tropic.Pack.spot (Nat.pow 133 37)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 32)) (Tropic.Pack.spot (Nat.pow 133 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 38))))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 0)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 8)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 133 0))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 33)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 0)))) 3) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 133 25)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 27))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 35)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 33))))
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 39)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 18))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 30)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 38)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 21))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 133 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 25)))) 3) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 39)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 133 31)))) 2))))))) 133 rfl rfl
   have q1049 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q13 _ q69 _ (@Tropic.Mag.negUnit q13 _ _ (@Tropic.Mag.ofOne q13 _ _ q79))) 2
   have q1056 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q13 _ q69 _ (@Tropic.Mag.ofInv q13 _ q15 _ q80 q16 _ (@Tropic.spot_intro q13 _ 42 q16 133 rfl rfl) rfl q76)) 2
   have q1063 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q13 _ q69 _ (@Tropic.Mag.plus q13 _ q69 _ (Tropic.Mag.ofUnit _ _ q69 _ q546) _ q567) _ (@Tropic.Mag.plus q13 _ q69 _ q580 _ q585)) _ (@Tropic.Mag.plus q13 _ q69 _
     (@Tropic.Mag.plus q13 _ q69 _ (Tropic.Mag.ofUnit _ _ q69 _ q590) _ (@Tropic.Mag.times q13 _ q69 _ q71 2)) _ (@Tropic.Mag.plus q13 _ q69 _ (@Tropic.Mag.times q13 _ q69 _ q77 2) _ q595))
   have q1094 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q13 _ q69 _ q77 2) _ (@Tropic.Mag.plus q13 _ q69 _ (@Tropic.Mag.weak q13 _ q69 q68 q11 _ q122 q39 _ (@Tropic.spot_intro q13 _ 8 q39 133 rfl rfl) (Classical.byContradiction q119)
     (Tropic.Step.cmp_link _ q68 _ _ q111 q38) (Tropic.Mag.leftMark _ _ _ _ q70)) _ q601)
   have q1095 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q13 _ q69 _ (Tropic.Mag.ofUnit _ _ q69 _ q590) _ (@Tropic.Mag.times q13 _ q69 _ q71 2)) _ q1094
   have q1096 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q13 _ q69 _ (@Tropic.Mag.plus q13 _ q69 _ (Tropic.Mag.ofUnit _ _ q69 _ q546) _ q567) _ (@Tropic.Mag.plus q13 _ q69 _ q580 _ q585)) _ q1095
   have q1132 := Tropic.checked q13 (({ base := 133, env := Tropic.fork q13 20 (Tropic.fork q13 9 (Tropic.fork q13 4 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q27) fun h => q15) (Tropic.fork q13 2 (fun h => Tropic.Step.cost q13 q15)
                                          (Tropic.fork q13 3 (fun h => q36) fun h => q11 ^ 3))) (Tropic.fork q13 6 (Tropic.fork q13 5 (fun h => q9) fun h => q11) (Tropic.fork q13 7 (fun h => Tropic.Op.pow q13 q11 2) (Tropic.fork q13 8
                                          (fun h => q39) fun h => q40)))) (Tropic.fork q13 14 (Tropic.fork q13 11 (Tropic.fork q13 10 (fun h => Tropic.Op.inv q13 q40) fun h => q41) (Tropic.fork q13 12 (fun h => q42) (Tropic.fork q13 13
                                          (fun h => q43) fun h => q10))) (Tropic.fork q13 17 (Tropic.fork q13 15 (fun h => q44) (Tropic.fork q13 16 (fun h => q45) fun h => q46)) (Tropic.fork q13 18 (fun h => q47) (Tropic.fork q13 19
                                          (fun h => q48) fun h => q40 ^ 2))))) (Tropic.fork q13 31 (Tropic.fork q13 25 (Tropic.fork q13 22 (Tropic.fork q13 21 (fun h => q49) fun h => q50) (Tropic.fork q13 23 (fun h => q21)
     (Tropic.fork q13 24 (fun h => q51) fun h => q53))) (Tropic.fork q13 28 (Tropic.fork q13 26 (fun h => Tropic.Op.pow q13 q53 2) (Tropic.fork q13 27 (fun h => q54) fun h => q55)) (Tropic.fork q13 29 (fun h => Tropic.Op.inv q13 q55)
     (Tropic.fork q13 30 (fun h => q56) fun h => q58)))) (Tropic.fork q13 36 (Tropic.fork q13 33 (Tropic.fork q13 32 (fun h => q59) fun h => q60) (Tropic.fork q13 34 (fun h => Tropic.Op.pow q13 q60 2) (Tropic.fork q13 35 (fun h => q61)
     fun h => q62))) (Tropic.fork q13 39 (Tropic.fork q13 37 (fun h => Tropic.Op.inv q13 q62) (Tropic.fork q13 38 (fun h => q63) fun h => q19)) (Tropic.fork q13 40 (fun h => q52) (Tropic.fork q13 41 (fun h => q66) fun h =>
     q16))))) } : (Tropic.Basis q13)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 133 0)) 3) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 6)) (Tropic.Pack.spot (Nat.pow 133 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 133 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 8)) (Tropic.Pack.spot (Nat.pow 133 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 4)))))
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 9)) (Tropic.Pack.spot (Nat.pow 133 10)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 133 11)) (Tropic.Pack.spot (Nat.pow 133 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 12)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 12)) (Tropic.Pack.spot
     (Nat.pow 133 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 5)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 11)) (Tropic.Pack.spot (Nat.pow 133 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 17)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 18)) (Tropic.Pack.spot (Nat.pow 133 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 19))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 133 9)) (Tropic.Pack.spot (Nat.pow 133 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 21)) (Tropic.Pack.spot
     (Nat.pow 133 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 22)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 22)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 19)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 23)) (Tropic.Pack.spot (Nat.pow 133 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 24))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 133 25)) (Tropic.Pack.spot (Nat.pow 133 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 26))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 27))
     (Tropic.Pack.spot (Nat.pow 133 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 28)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 28)) (Tropic.Pack.spot (Nat.pow 133 29))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 24)) (Tropic.Pack.spot (Nat.pow 133 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 30)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 31)) (Tropic.Pack.spot (Nat.pow 133 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 32))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 33)) (Tropic.Pack.spot (Nat.pow 133 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 34))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 133 35)) (Tropic.Pack.spot (Nat.pow 133 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 36))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 36))
     (Tropic.Pack.spot (Nat.pow 133 37)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 32)) (Tropic.Pack.spot (Nat.pow 133 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 38))))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 0)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 8)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 133 0))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 33)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 0)))) 3) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 133 25)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 27))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 35)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 33))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 30)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 38)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 133 21)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 25)))) 3)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 133 42)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 31)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 23)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 133 42)))) 2))))))) 133 rfl rfl
   have q1150 := Tropic.Mag.plus _ _ _ _ q591 _ (@Tropic.Mag.plus q13 _ q69 _ (@Tropic.Mag.weak q13 _ q69 q68 q11 _ q122 q39 _ (@Tropic.spot_intro q13 _ 8 q39 133 rfl rfl) (Classical.byContradiction q119)
     (Tropic.Step.cmp_link _ q68 _ _ q111 q38) (Tropic.Mag.leftMark _ _ _ _ q70)) _ q601)
   have q1175 := Tropic.checked q13 (({ base := 133, env := Tropic.fork q13 20 (Tropic.fork q13 9 (Tropic.fork q13 4 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q27) fun h => q15) (Tropic.fork q13 2 (fun h => Tropic.Step.cost q13 q15)
                                          (Tropic.fork q13 3 (fun h => q36) fun h => q11 ^ 3))) (Tropic.fork q13 6 (Tropic.fork q13 5 (fun h => q9) fun h => q11) (Tropic.fork q13 7 (fun h => Tropic.Op.pow q13 q11 2) (Tropic.fork q13 8
                                          (fun h => q39) fun h => q40)))) (Tropic.fork q13 14 (Tropic.fork q13 11 (Tropic.fork q13 10 (fun h => Tropic.Op.inv q13 q40) fun h => q41) (Tropic.fork q13 12 (fun h => q42) (Tropic.fork q13 13
                                          (fun h => q43) fun h => q10))) (Tropic.fork q13 17 (Tropic.fork q13 15 (fun h => q44) (Tropic.fork q13 16 (fun h => q45) fun h => q46)) (Tropic.fork q13 18 (fun h => q47) (Tropic.fork q13 19
                                          (fun h => q48) fun h => q40 ^ 2))))) (Tropic.fork q13 31 (Tropic.fork q13 25 (Tropic.fork q13 22 (Tropic.fork q13 21 (fun h => q49) fun h => q50) (Tropic.fork q13 23 (fun h => q21)
     (Tropic.fork q13 24 (fun h => q51) fun h => q53))) (Tropic.fork q13 28 (Tropic.fork q13 26 (fun h => Tropic.Op.pow q13 q53 2) (Tropic.fork q13 27 (fun h => q54) fun h => q55)) (Tropic.fork q13 29 (fun h => Tropic.Op.inv q13 q55)
     (Tropic.fork q13 30 (fun h => q56) fun h => q58)))) (Tropic.fork q13 36 (Tropic.fork q13 33 (Tropic.fork q13 32 (fun h => q59) fun h => q60) (Tropic.fork q13 34 (fun h => Tropic.Op.pow q13 q60 2) (Tropic.fork q13 35 (fun h => q61)
     fun h => q62))) (Tropic.fork q13 39 (Tropic.fork q13 37 (fun h => Tropic.Op.inv q13 q62) (Tropic.fork q13 38 (fun h => q63) fun h => q19)) (Tropic.fork q13 40 (fun h => q52) (Tropic.fork q13 41 (fun h => q66) fun h =>
     q16))))) } : (Tropic.Basis q13)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 6)) (Tropic.Pack.spot (Nat.pow 133 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 7))))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 8)) (Tropic.Pack.spot (Nat.pow 133 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 4)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 133 9)) (Tropic.Pack.spot (Nat.pow 133 10)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 11)) (Tropic.Pack.spot (Nat.pow 133 10))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 133 12)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 12)) (Tropic.Pack.spot (Nat.pow 133 12))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 133 13)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 5))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 133 14)) (Tropic.Pack.spot (Nat.pow 133 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 16)))) 3) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 11)) (Tropic.Pack.spot
     (Nat.pow 133 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 17)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 18))
     (Tropic.Pack.spot (Nat.pow 133 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 9)) (Tropic.Pack.spot (Nat.pow 133 9))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 133 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 21)) (Tropic.Pack.spot (Nat.pow 133 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 22))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 22)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 19)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 133 23)) (Tropic.Pack.spot (Nat.pow 133 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 24))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 25)) (Tropic.Pack.spot (Nat.pow 133 25)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 26))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 27)) (Tropic.Pack.spot (Nat.pow 133 26))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 133 28)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 28)) (Tropic.Pack.spot (Nat.pow 133 29))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 24)) (Tropic.Pack.spot (Nat.pow 133 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 30))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 31))
     (Tropic.Pack.spot (Nat.pow 133 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 32))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 33)) (Tropic.Pack.spot
     (Nat.pow 133 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 34))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 35)) (Tropic.Pack.spot (Nat.pow 133 34))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 133 36))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 36)) (Tropic.Pack.spot (Nat.pow 133 37)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 133 32)) (Tropic.Pack.spot (Nat.pow 133 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 38))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 8)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 133 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 25)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 27))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 133 35)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 33)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 30))))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 40)))) 3) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 33)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 133 15)))) 3))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 14)))) 3) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 133 38)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 21))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 40)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 133 25)))) 3) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 133 42)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 31)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 133 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 133 42)))) 2)))))))) 133 rfl rfl
   have q1180 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q701 q534
   have q1184 := fun (q1 : (¬Grow q2 q9 (q11 ^ 3) :)) => have q343 := (fun (q128 : Tropic.Good q13 false false q40) => have q339 := (Iff.mpr (@Tropic.Step.inv_good q13 q40 _ rfl _ _) q128 :); have q340 := (Tropic.Step.prod_right _ q41 _ q42
     (Tropic.Op.divRow q13 q41 q40) q339 :); have q341 := (Tropic.Step.prod_left q13 q42 q42 q43 (Tropic.Op.powTwo q13 q42) q340 :); (Tropic.Step.cmp_link q13 q68 q9 q43 q338 (@Tropic.Step.cmp_z q13 q2 q9 _ q1) q341 :) :);
     have q346 := (Tropic.Mag.ofInv _ _ _ _ q344 _ _ q345 (@Eq.refl (Hy ℝ) (Tropic.Op.inv q13 q40)) q343 :); have q347 := (Tropic.Mag.ofUnit _ _ q69 _ (Tropic.Mag.negUnit _ _ _ q346) :); have q351 := (fun
     (q348 : Tropic.Good q13 false false q42) => have q349 := (Tropic.Step.prod_left q13 q42 q42 q43 (Tropic.Op.powTwo q13 q42) q348 :); (Tropic.Step.cmp_link q13 q68 q9 q43 q338 (@Tropic.Step.cmp_z q13 q2 q9 _ q1) q349 :) :);
     have q352 := (Tropic.Mag.ofMul _ _ _ _ (@Tropic.spot_intro q13 _ 11 q41 133 rfl rfl) _ _ q345 _ _ (@Tropic.spot_intro q13 _ 12 q42 133 rfl rfl) (Tropic.Op.divRow q13 q41 q40) q351 :); have q353 := (Tropic.Mag.times _ _ _ _
     (Tropic.Mag.ofUnit _ _ q69 _ q352) 2 :); have q354 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q347 2) _ q353 :); have q355 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q126 _ q127) _ q354 :);
     have q356 := (Tropic.Step.cmp_link q13 q68 q9 q43 q338 (@Tropic.Step.cmp_z q13 q2 q9 _ q1) :); have q359 := (Tropic.Mag.ofMul _ _ _ _ q357 _ _ q357 _ _ q358 (Tropic.Op.powTwo q13 q42) q356 :); have q360 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.ofUnit _ _ q69 _ q359) _ (@Tropic.Mag.weak q13 _ q69 q68 q9 _ (@Tropic.spot_intro q13 _ 5 q9 133 rfl rfl) q43 _ q358 q338 (@Tropic.Step.cmp_z q13 q2 q9 _ q1) (Tropic.Mag.leftMark _ _ _ _ q70)) :);
     have q379 := (Tropic.Mag.plus _ _ _ _ q378 _ (@Tropic.Mag.plus q13 _ q69 _ q127 _ (Tropic.Mag.times _ _ _ _ q347 2)) :); have q383 := (fun (q380 : Tropic.Good q13 false false q41) => have q381 := (Tropic.Step.prod_left q13 q42 q42 q43
     (Tropic.Op.powTwo q13 q42) (@Tropic.Step.prod_left q13 q41 _ q42 (Tropic.Op.divRow q13 q41 q40) q380) :); (Tropic.Step.cmp_link q13 q68 q9 q43 q338 (@Tropic.Step.cmp_z q13 q2 q9 _ q1) q381 :) :);
     have q384 := (Tropic.Step.prod_nz q13 q41 q41 q46 (Tropic.Op.powTwo q13 q41) q383 q383 :); have q387 := (Tropic.Mag.ofMul _ _ _ _ q385 _ _ q385 _ _ q386 (Tropic.Op.powTwo q13 q41) q384 :); have q388 := (Tropic.Mag.ofUnit _ _ q69 _
     (Tropic.Mag.negUnit _ _ _ q387) :); have q389 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q13 _ q69 q68 q9 _ (@Tropic.spot_intro q13 _ 5 q9 133 rfl rfl) q43 _ q358 q338 (@Tropic.Step.cmp_z q13 q2 q9 _ q1)
     (Tropic.Mag.leftMark _ _ _ _ q70)) _ q388 :); have q390 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q13 _ q69 _ q353 _ (Tropic.Mag.ofUnit _ _ q69 _ q359)) _ q389 :); have q475 := (Tropic.Mag.ofUnit _ _ q69 _
     (@Tropic.Mag.ofMul q13 _ q40 _ q344 q40 _ q344 _ _ (@Tropic.spot_intro q13 _ 20 _ 133 rfl rfl) (@Tropic.Op.powTwo q13 q40) (@Tropic.Step.prod_nz q13 q40 q40 _ (@Tropic.Op.powTwo q13 q40) q343 q343)) :);
     have q776 := (Tropic.Mag.plus _ _ _ _ q775 _ (@Tropic.Mag.plus q13 _ q69 _ q127 _ (Tropic.Mag.times _ _ _ _ q347 2)) :); have q1021 := (Tropic.Mag.plus _ _ _ _ q1020 _ (@Tropic.Mag.plus q13 _ q69 _ q127 _
     (Tropic.Mag.times _ _ _ _ q347 2)) :); have q1044 := (fun (q688 : ¬Tropic.Good q13 false false q19) => have q710 := (fun (q690 : ¬Tropic.Promo q13 true q19 q21) => have q703 := (Tropic.X.D.negate _ _ _ _ _
     (Tropic.X.D.lack q13 q19 true q21 q26 q33 q690) q702 :); have q707 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q700 q703 q705) (Tropic.X.NF.atom q13 q19) q706 :);
     have q708 := (Tropic.Step.prod_sign q13 q19 q497 q506 rfl true false q707 q698 :); (Tropic.Step.prod_nz q13 q19 q497 q506 rfl q688 q696 (Tropic.Step.sign_zero _ _ q699 q708) :) :); have q711 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q710) :); have q712 := (Tropic.Step.prod_nz q13 q21 q21 q51 (Tropic.Op.powTwo q13 q21) (Tropic.Step.cmp_link _ q68 _ _ q711 q688) (Tropic.Step.cmp_link _ q68 _ _ q711 q688) :); have q715 := (fun
     (q689 : ¬Tropic.Promo q13 true q56 q47) => have q713 := (Tropic.X.D.doneNeg _ _ _ _ _ (@Tropic.X.D.plus q13 _ q56 _ _ _ (@Tropic.X.D.negate q13 _ q56 _ _ (@Tropic.X.D.lack q13 q56 _ q47 _ (Tropic.X.NF.atom q13 q47) q689) q462)
     (Tropic.X.D.good _ _ q56 _ _ _ q459 q460) q465) q451 q456 :); (Tropic.Step.prod_nz _ q51 _ _ (Tropic.Op.divRow q13 q51 q55) q712 q410 (Tropic.Step.sign_zero _ _ q418 q713) :) :); have q716 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q715) :); have q717 := (Tropic.Step.cmp_link _ q68 _ _ q716 (@Tropic.Step.prod_nz q13 q51 _ q56 (Tropic.Op.divRow q13 q51 q55) q712 q410) :);
     have q718 := (Tropic.Step.prod_nz q13 q47 q46 q48 rfl q717 q384 :); have q719 := (Tropic.Mag.ofMul _ _ _ _ (@Tropic.spot_intro q13 _ 18 q47 133 rfl rfl) _ _ q386 _ _ (@Tropic.spot_intro q13 _ 19 q48 133 rfl rfl) rfl q718 :);
     have q720 := (Tropic.Mag.ofUnit _ _ q69 _ (Tropic.Mag.negUnit _ _ _ q719) :); have q721 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 _ q69 _ (@Tropic.Mag.ofMul q13 _ q49 _ q477 _ _ q478 q50 _ q479 (@Eq.refl (Hy ℝ) q50)
     (@Tropic.Step.cmp_link q13 q68 q48 q50 (@best' G κ C V f w _ m q18) q718))) _ (@Tropic.Mag.weak q13 _ q69 q68 q48 _ (@Tropic.spot_intro q13 _ 19 q48 133 rfl rfl) q50 _ q479 (@best' G κ C V f w _ m q18) q718
     (Tropic.Mag.leftMark _ _ _ _ q70)) :); have q722 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q720 _ q475) _ q721 :); have q723 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 _ q69 _ (@Tropic.Mag.negUnit q13 _ _
     (@Tropic.Mag.ofMul q13 _ q21 _ q483 q21 _ q483 q51 _ q484 (Tropic.Op.powTwo q13 q21) q712))) _ (Tropic.Mag.ofUnit _ _ q69 _ q490) :); have q724 := (Tropic.Mag.plus _ _ _ _ q722 _ (Tropic.Mag.plus _ _ _ _ q723 _ q492) :);
     have q725 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q379 _ q390) _ q724 :); have q726 := (Tropic.Mag.ofUnit _ _ q69 _ (@Tropic.Mag.negUnit q13 _ _ (@Tropic.Mag.ofMul q13 _ q51 _ q484 _ _
     (@Tropic.spot_intro q13 _ 29 _ 133 rfl rfl) q56 _ (@Tropic.spot_intro q13 _ 30 q56 133 rfl rfl) (Tropic.Op.divRow q13 q51 q55) (@Tropic.Step.prod_nz q13 q51 _ q56 (Tropic.Op.divRow q13 q51 q55) q712 q410))) :); have q750 := (fun
     (q727 : ¬Tropic.Promo q13 true q19 q58) => have q739 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.lack q13 q19 true q58 q522 q524 q727) q738 :); have q743 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.scale _ _ _ _ _ _ _ _ q700 q734) q739 q742 :); have q747 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q733 q743 q746) (Tropic.X.NF.atom q13 q19) q706 :);
     have q748 := (Tropic.Step.prod_sign q13 q19 q497 q506 rfl true false q747 q698 :); (Tropic.Step.prod_nz q13 q19 q497 q506 rfl q688 q696 (Tropic.Step.sign_zero _ _ q699 q748) :) :); have q751 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q750) :); have q752 := (Tropic.Step.prod_nz q13 q58 q58 q59 (Tropic.Op.powTwo q13 q58) (Tropic.Step.cmp_link _ q68 _ _ q751 q688) (Tropic.Step.cmp_link _ q68 _ _ q751 q688) :);
     have q753 := (Tropic.Mag.ofMul _ _ _ _ q544 _ _ q544 _ _ q545 (Tropic.Op.powTwo q13 q58) q752 :); have q754 := (Tropic.Mag.plus _ _ _ _ q726 _ (Tropic.Mag.ofUnit _ _ q69 _ q753) :); have q755 := (Tropic.Mag.plus _ _ _ _ q754 _
     (Tropic.Mag.plus _ _ _ _ q567 _ q580) :); have q756 := (Tropic.Mag.plus _ _ _ _ q585 _ (@Tropic.Mag.ofUnit q13 _ q69 _ (@Tropic.Mag.ofMul q13 _ q59 _ q545 _ _ q583 q63 _ (@Tropic.spot_intro q13 _ 38 q63 133 rfl rfl)
     (Tropic.Op.divRow q13 q59 q62) (@Tropic.Step.prod_nz q13 q59 _ q63 (Tropic.Op.divRow q13 q59 q62) q752 q588))) :); have q757 := (Tropic.Mag.plus _ _ _ _ q755 _ (Tropic.Mag.plus _ _ _ _ q756 _ q595) :);
     have q758 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q13 _ q69 q68 q60 _ q564 q61 _ (@Tropic.spot_intro q13 _ 35 q61 133 rfl rfl) (Classical.byContradiction q576) (Tropic.Step.cmp_link _ q68 _ _ q562 q38)
     (Tropic.Mag.leftMark _ _ _ _ q70)) _ (@Tropic.Mag.times q13 _ q69 _ (@Tropic.Mag.weak q13 _ q69 q68 q19 _ (@Tropic.spot_intro q13 _ 39 q19 133 rfl rfl) q21 _ q483 q711 q688 (Tropic.Mag.leftMark _ _ _ _ q70)) 2) :); have q763 := (fun
     (q760 : ¬Tropic.Promo q13 true q63 q49) => have q761 := (Tropic.X.D.doneNeg _ _ _ _ _ (@Tropic.X.D.plus q13 _ q63 _ _ _ (@Tropic.X.D.negate q13 _ q63 _ _ (@Tropic.X.D.lack q13 q63 _ q49 _ (Tropic.X.NF.atom q13 q49) q760) q652)
     (Tropic.X.D.good _ _ q63 _ _ _ q650 q651) q658) q642 q660 :); (Tropic.Step.prod_nz _ q59 _ _ (Tropic.Op.divRow q13 q59 q62) q752 q588 (Tropic.Step.sign_zero _ _ q613 q761) :) :); have q766 := (fun
     (q759 : ¬Tropic.Cmp q13 q68 q49 q63) => have q764 := (Tropic.X.D.doneNeg _ _ _ _ _ (@Tropic.X.D.plus q13 _ q49 _ _ _ (@Tropic.X.D.negate q13 _ q49 _ _ (@Tropic.X.D.small q13 _ q49 _ q63 _ q642 q759) q669) q673 q676)
     (Tropic.X.NF.atom q13 q49) q654 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q763) q764 :) :); have q769 := (fun (q767 : Tropic.Good q13 false false q49) => Tropic.Step.cmp_link q13 q68 q48 q50
     (@best' G κ C V f w _ m q18) q718 (@Tropic.Step.prod_left q13 q49 _ q50 (@Eq.refl (Hy ℝ) q50) q767) :); have q770 := (Tropic.Mag.weak _ _ _ _ _ _ q477 _ _ (@Tropic.spot_intro q13 _ 38 q63 133 rfl rfl)
     (Classical.byContradiction q766) q769 (Tropic.Mag.leftMark _ _ _ _ q70) :); have q771 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q13 _ q69 q68 q56 _ (@Tropic.spot_intro q13 _ 30 q56 133 rfl rfl) q47 _
     (@Tropic.spot_intro q13 _ 18 q47 133 rfl rfl) q716 (@Tropic.Step.prod_nz q13 q51 _ q56 (Tropic.Op.divRow q13 q51 q55) q712 q410) (Tropic.Mag.leftMark _ _ _ _ q70)) _ q770 :); have q815 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.times _ _ _ _ q814 2) _ (@Tropic.Mag.ofUnit q13 _ q69 _ (@Tropic.Mag.negUnit q13 _ _ (@Tropic.Mag.ofMul q13 _ q21 _ q483 q21 _ q483 q51 _ q484 (Tropic.Op.powTwo q13 q21) q712))) :);
     have q816 := (Tropic.Mag.plus _ _ _ _ q815 _ (@Tropic.Mag.plus q13 _ q69 _ (Tropic.Mag.ofUnit _ _ q69 _ q490) _ q492) :); have q818 := (Tropic.X.Gap.lower _ _ (Tropic.X.G.gap _ _ _ (XRTrop.hnat q18) rfl) q688 :);
     have q819 := (Tropic.Mag.weak _ _ _ q68 _ _ q79 _ _ (@Tropic.spot_intro q13 _ 39 q19 133 rfl rfl) q818 q38 (Tropic.Mag.leftMark _ _ _ _ q70) :); have q820 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q819 2) _
     (@Tropic.Mag.weak q13 _ q69 q68 q11 _ q122 q39 _ (@Tropic.spot_intro q13 _ 8 q39 133 rfl rfl) (Classical.byContradiction q119) (Tropic.Step.cmp_link _ q68 _ _ q111 q38) (Tropic.Mag.leftMark _ _ _ _ q70)) :);
     have q821 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q13 _ q69 _ (@Tropic.Mag.strong q13 _ q69 q68 q27 _ q79 q15 _ q80 q81 q38) 2) _ q820 :); have q822 := (Tropic.Mag.plus _ _ _ _ q755 _ (Tropic.Mag.plus _ _ _ _ q756 _ q821) :);
     have q858 := (Tropic.Mag.plus _ _ _ _ q756 _ (@Tropic.Mag.plus q13 _ q69 _ (@Tropic.Mag.weak q13 _ q69 q68 q11 _ q122 q39 _ (@Tropic.spot_intro q13 _ 8 q39 133 rfl rfl) (Classical.byContradiction q119)
     (Tropic.Step.cmp_link _ q68 _ _ q111 q38) (Tropic.Mag.leftMark _ _ _ _ q70)) _ q601) :); have q873 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 _ q69 _ (@Tropic.Mag.ofInv q13 _ q55 _
     (@Tropic.spot_intro q13 _ 28 q55 133 rfl rfl) _ _ (@Tropic.spot_intro q13 _ 29 _ 133 rfl rfl) rfl (@Tropic.Step.prod_nz q13 q54 _ q55 (Tropic.Op.powSplit q13 q53 1 2) q408 q489))) _ q726 :); have q874 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q13 _ q69 _ (@Tropic.Mag.ofMul q13 _ q54 _ (@Tropic.spot_intro q13 _ 27 q54 133 rfl rfl) _ _ q488 q55 _ (@Tropic.spot_intro q13 _ 28 q55 133 rfl rfl) (Tropic.Op.powSplit q13 q53 1 2)
     (@Tropic.Step.prod_nz q13 q54 _ q55 (Tropic.Op.powSplit q13 q53 1 2) q408 q489))) _ q873 :); have q875 := (Tropic.Mag.plus _ _ _ _ q722 _ (Tropic.Mag.plus _ _ _ _ q723 _ q874) :); have q877 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q13 _ q69 _ (@Tropic.Mag.ofMul q13 _ q59 _ q545 _ _ q583 q63 _ (@Tropic.spot_intro q13 _ 38 q63 133 rfl rfl) (Tropic.Op.divRow q13 q59 q62) (@Tropic.Step.prod_nz q13 q59 _ q63
     (Tropic.Op.divRow q13 q59 q62) q752 q588))) _ (Tropic.Mag.times _ _ _ _ q819 2) :); have q879 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q13 _ q69 _ (@Tropic.Mag.plus q13 _ q69 _ (Tropic.Mag.ofUnit _ _ q69 _ q753) _ q567) _
     (@Tropic.Mag.plus q13 _ q69 _ q580 _ q585)) _ (Tropic.Mag.plus _ _ _ _ q877 _ q878) :); have q880 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q13 _ q69 _ (@Tropic.Mag.weak q13 _ q69 q68 q19 _
     (@Tropic.spot_intro q13 _ 39 q19 133 rfl rfl) q21 _ q483 q711 q688 (Tropic.Mag.leftMark _ _ _ _ q70)) 2) _ (@Tropic.Mag.weak q13 _ q69 q68 q56 _ (@Tropic.spot_intro q13 _ 30 q56 133 rfl rfl) q47 _
     (@Tropic.spot_intro q13 _ 18 q47 133 rfl rfl) q716 (@Tropic.Step.prod_nz q13 q51 _ q56 (Tropic.Op.divRow q13 q51 q55) q712 q410) (Tropic.Mag.leftMark _ _ _ _ q70)) :); have q991 := (fun (q774 : Tropic.Cmp q13 q68 q53 q52) =>
     have q804 := (fun (q777 : ¬Tropic.Cmp q13 q68 q52 q45) => have q782 := (Tropic.X.D.small q13 true q52 true q45 q778 q781 q777 :); have q799 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q782 q783)
     (Tropic.X.D.negate _ _ _ _ _ q795 q796) q798 :); have q801 := (Tropic.X.D.doneNeg _ _ _ _ _ q799 (Tropic.X.NF.atom q13 q52) q800 :); have q802 := (Tropic.Step.sign_zero q13 q52 (Cash.NSARules.nat_nonneg (HFinset.card S)) q801 :);
     (Tropic.Step.cmp_link _ _ _ _ q774 (Tropic.Step.cmp_link _ q68 _ _ q399 q38) q802 :) :); have q805 := (Tropic.Step.cmp_link _ _ _ _ q774 (Tropic.Step.cmp_link _ q68 _ _ q399 q38) :); have q806 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q804) q805 :); have q810 := (Tropic.Mag.ofMul _ _ _ _ q807 _ _ q808 _ _ q809 (@Eq.refl (Hy ℝ) q45) q806 :); have q811 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q69 _ q810) 3 :);
     have q812 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q13 _ q69 q68 q9 _ (@Tropic.spot_intro q13 _ 5 q9 133 rfl rfl) q43 _ q358 q338 (@Tropic.Step.cmp_z q13 q2 q9 _ q1) (Tropic.Mag.leftMark _ _ _ _ q70)) _
     (Tropic.Mag.plus _ _ _ _ q811 _ q388) :); have q813 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q13 _ q69 _ q353 _ (Tropic.Mag.ofUnit _ _ q69 _ q359)) _ q812 :); have q817 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q776 _ q813) _ (Tropic.Mag.plus _ _ _ _ q722 _ q816) :); have q823 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q13 _ q69 q68 q56 _ (@Tropic.spot_intro q13 _ 30 q56 133 rfl rfl) q47 _
     (@Tropic.spot_intro q13 _ 18 q47 133 rfl rfl) q716 (@Tropic.Step.prod_nz q13 q51 _ q56 (Tropic.Op.divRow q13 q51 q55) q712 q410) (Tropic.Mag.leftMark _ _ _ _ q70)) _ (@Tropic.Mag.times q13 _ q69 _ (@Tropic.Mag.weak q13 _ q69 q68 q52 _
     (@Tropic.spot_intro q13 _ 40 q52 133 rfl rfl) q45 _ q809 (Classical.byContradiction q804) q805 (Tropic.Mag.leftMark _ _ _ _ q70)) 3) :); have q824 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q13 _ q69 _
     (@Tropic.Mag.weak q13 _ q69 q68 q19 _ (@Tropic.spot_intro q13 _ 39 q19 133 rfl rfl) q21 _ q483 q711 q688 (Tropic.Mag.leftMark _ _ _ _ q70)) 2) _ q823 :); have q825 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q13 _ q69 _ q601 _
     (@Tropic.Mag.weak q13 _ q69 q68 q60 _ q564 q61 _ (@Tropic.spot_intro q13 _ 35 q61 133 rfl rfl) (Classical.byContradiction q576) (Tropic.Step.cmp_link _ q68 _ _ q562 q38) (Tropic.Mag.leftMark _ _ _ _ q70))) _ q824 :); have q836 := (fun
     (q826 : ¬Tropic.Cmp q13 q68 q44 q60) => have q829 := (Tropic.X.D.small q13 true q44 true q60 q551 q553 q826 :); have q832 := (Tropic.X.D.plus _ _ _ _ _ _ q828 (Tropic.X.D.negate _ _ _ _ _ q829 q555) q831 :);
     have q833 := (Tropic.X.D.doneNeg _ _ _ _ _ q832 (Tropic.X.NF.atom q13 q44) q827 :); have q834 := (Tropic.Step.sign_zero q13 q44 (Cash.NSARules.nat_nonneg (HFinset.card w.S)) q833 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q804) q805 (Tropic.Step.prod_right q13 q10 q44 q45 rfl q834) :) :); have q839 := (fun (q837 : Tropic.Good q13 false false q44) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q804) q805
     (Tropic.Step.prod_right q13 q10 q44 q45 rfl q837) :); have q840 := (Tropic.Mag.weak _ _ _ _ _ _ q808 _ _ q564 (Classical.byContradiction q836) q839 (Tropic.Mag.leftMark _ _ _ _ q70) :); have q850 := (fun
     (q841 : ¬Tropic.Cmp q13 q68 q10 q11) => have q846 := (Tropic.X.D.plus _ _ _ _ _ _ q843 (@Tropic.X.D.negate q13 _ q10 q101 _ (@Tropic.X.D.small q13 _ q10 _ q11 q101 q103 q841) q100) q845 :);
     have q847 := (Tropic.X.D.doneNeg _ _ _ _ _ q846 (Tropic.X.NF.atom q13 q10) q842 :); have q848 := (Tropic.Step.sign_zero q13 q10 (Cash.NSARules.nat_nonneg k) q847 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q804) q805
     (Tropic.Step.prod_left q13 q10 q44 q45 rfl q848) :) :); have q853 := (fun (q851 : Tropic.Good q13 false false q10) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q804) q805
     (Tropic.Step.prod_left q13 q10 q44 q45 rfl q851) :); have q854 := (Tropic.Mag.weak _ _ _ _ _ _ q807 _ _ q122 (Classical.byContradiction q850) q853 (Tropic.Mag.leftMark _ _ _ _ q70) :); have q855 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.times _ _ _ _ q840 3) _ (Tropic.Mag.times _ _ _ _ q854 3) :); have q869 := (fun (q857 : Tropic.Cmp q13 q68 q58 q19) => have q859 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q13 _ q69 _
     (@Tropic.Mag.weak q13 _ q69 q68 q53 _ q487 q52 _ (@Tropic.spot_intro q13 _ 40 q52 133 rfl rfl) q774 (Tropic.Step.cmp_link _ q68 _ _ q399 q38) (Tropic.Mag.leftMark _ _ _ _ q70)) 3) _ (@Tropic.Mag.times q13 _ q69 _
     (@Tropic.Mag.weak q13 _ q69 q68 q58 _ q544 q19 _ (@Tropic.spot_intro q13 _ 39 q19 133 rfl rfl) q857 (Tropic.Step.cmp_link _ q68 _ _ q751 q688) (Tropic.Mag.leftMark _ _ _ _ q70)) 2) :); have q860 := (Tropic.Mag.plus _ _ _ _ q855 _
     (Tropic.Mag.plus _ _ _ _ q770 _ q859) :); have q861 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q13 _ q69 _ q758 _ q823) _ q860 :); have q862 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q755 _ q858) _ q861 :);
     have q863 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q13 _ q69 _ (@Tropic.Mag.plus q13 _ q69 _ q355 _ (@Tropic.Mag.plus q13 _ q69 _ q360 _ (Tropic.Mag.plus _ _ _ _ q811 _ q388))) _ q724) _ q862 :);
     have q867 := (Tropic.Mag.forceOut _ _ _ _ _ _ q864 _ _ q865 q1 q121 _ q863 q866 :); have q868 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q83 q84) q867 :); (Tropic.Mag.finish _ _ q868 :) :);
     have q870 := (Tropic.X.D.small q13 true q58 true q19 q23 (Tropic.X.NF.atom q13 q19) q869 :); have q876 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q13 _ q69 _ q355 _ (@Tropic.Mag.plus q13 _ q69 _ q360 _
     (Tropic.Mag.plus _ _ _ _ q811 _ q388))) _ q875 :); have q881 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q13 _ q69 _ (@Tropic.Mag.weak q13 _ q69 q68 q52 _ (@Tropic.spot_intro q13 _ 40 q52 133 rfl rfl) q45 _ q809
     (Classical.byContradiction q804) q805 (Tropic.Mag.leftMark _ _ _ _ q70)) 3) _ (Tropic.Mag.times _ _ _ _ q840 3) :); have q971 := (fun (q872 : Tropic.Cmp q13 q68 q58 q66) => have q961 := (fun (q882 : ¬Tropic.Cmp q13 q68 q66 q27) =>
     have q883 := (Tropic.X.D.small _ true _ true q27 _ (Tropic.X.NF.one q13) q882 :); have q958 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q883 q884) (Tropic.X.D.negate _ _ _ _ _ q952 q953) q957 :);
     have q959 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q958 q515) q517 :); (Tropic.Step.cmp_link _ _ _ _ q872 (Tropic.Step.cmp_link _ q68 _ _ q751 q688) q959 :) :); have q962 := (Tropic.Step.cmp_link _ _ _ _ q872
     (Tropic.Step.cmp_link _ q68 _ _ q751 q688) :); have q963 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q13 _ 41 q66 133 rfl rfl) _ _ q79 (Classical.byContradiction q961) q962 (Tropic.Mag.leftMark _ _ _ _ q70) :);
     have q964 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q13 _ q69 _ (@Tropic.Mag.weak q13 _ q69 q68 q58 _ q544 q66 _ (@Tropic.spot_intro q13 _ 41 q66 133 rfl rfl) q872 (Tropic.Step.cmp_link _ q68 _ _ q751 q688)
     (Tropic.Mag.leftMark _ _ _ _ q70)) 2) _ (Tropic.Mag.times _ _ _ _ q963 2) :); have q965 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q13 _ q69 _ (@Tropic.Mag.weak q13 _ q69 q68 q53 _ q487 q52 _
     (@Tropic.spot_intro q13 _ 40 q52 133 rfl rfl) q774 (Tropic.Step.cmp_link _ q68 _ _ q399 q38) (Tropic.Mag.leftMark _ _ _ _ q70)) 3) _ q964 :); have q966 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q13 _ q69 _
     (Tropic.Mag.times _ _ _ _ q854 3) _ q770) _ q965 :); have q967 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q880 _ q881) _ q966 :); have q968 := (Tropic.Mag.plus _ _ _ _ q876 _ (Tropic.Mag.plus _ _ _ _ q879 _ q967) :);
     have q969 := (Tropic.Mag.forceOut _ _ _ _ _ _ q864 _ _ q865 q1 q121 _ q968 (@Tropic.checked q13 _ _ 133 rfl (@Eq.refl Bool true)) :); have q970 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q83 q84) q969 :);
     (Tropic.Mag.finish _ _ q970 :) :); have q983 := (fun (q856 : ¬Tropic.Cmp q13 q68 q58 q16) => have q972 := (Tropic.X.D.small _ true _ true _ _ (Tropic.X.NF.atom q13 q16) q856 :); have q976 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.small _ true _ false _ _ q515 q971) (Tropic.X.D.negate _ _ _ _ _ q972 q525) q975 :); have q980 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q870 q871) q976 q979 :); (Tropic.Step.promo_sign _ _ _ _
     (Classical.byContradiction q750) (Tropic.X.D.doneNeg _ _ _ _ _ q980 q524 q981) :) :); have q984 := (Tropic.Mag.weak _ _ _ _ _ _ q544 _ _ (@Tropic.spot_intro q13 _ 42 q16 133 rfl rfl) (Classical.byContradiction q983)
     (Tropic.Step.cmp_link _ q68 _ _ q751 q688) (Tropic.Mag.leftMark _ _ _ _ q70) :); have q985 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q13 _ q69 _ (@Tropic.Mag.weak q13 _ q69 q68 q53 _ q487 q52 _
     (@Tropic.spot_intro q13 _ 40 q52 133 rfl rfl) q774 (Tropic.Step.cmp_link _ q68 _ _ q399 q38) (Tropic.Mag.leftMark _ _ _ _ q70)) 3) _ (Tropic.Mag.times _ _ _ _ q984 2) :); have q986 := (Tropic.Mag.plus _ _ _ _ q855 _
     (Tropic.Mag.plus _ _ _ _ q770 _ q985) :); have q987 := (Tropic.Mag.plus _ _ _ _ q822 _ (Tropic.Mag.plus _ _ _ _ q825 _ q986) :); have q989 := (Tropic.Mag.forceOut _ _ _ _ _ _ q864 _ _ q865 q1 q121 _
     (Tropic.Mag.plus _ _ _ _ q817 _ q987) q988 :); have q990 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q83 q84) q989 :); (Tropic.Mag.finish _ _ q990 :) :); have q992 := (Tropic.X.D.small q13 true q53 true q52 q365
     (Tropic.X.NF.atom q13 q52) q991 :); have q997 := (fun (q772 : ¬Tropic.Cmp q13 q68 q53 q27) => have q773 := (Tropic.X.D.small _ true _ true q27 _ (Tropic.X.NF.one q13) q772 :); have q994 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q773 q97) (Tropic.X.D.negate _ _ _ _ _ q992 q369) q993 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q376) (Tropic.X.D.doneNeg _ _ _ _ _ q994 q368 q995) :) :);
     have q998 := (Tropic.Mag.weak _ _ _ _ _ _ q487 _ _ q79 (Classical.byContradiction q997) (Tropic.Step.cmp_link _ q68 _ _ q399 q38) (Tropic.Mag.leftMark _ _ _ _ q70) :); have q1001 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q13 _ q69 _ (@Tropic.Mag.ofMul q13 _ q59 _ q545 _ _ q583 q63 _ (@Tropic.spot_intro q13 _ 38 q63 133 rfl rfl) (Tropic.Op.divRow q13 q59 q62) (@Tropic.Step.prod_nz q13 q59 _ q63
     (Tropic.Op.divRow q13 q59 q62) q752 q588))) _ (@Tropic.Mag.times q13 _ q69 _ (@Tropic.Mag.weak q13 _ q69 q68 q27 _ q79 q11 _ q122 q111 q38 (Tropic.Mag.leftMark _ _ _ _ q70)) 2) :); have q1002 := (Tropic.Mag.plus _ _ _ _ q1001 _
     (@Tropic.Mag.plus q13 _ q69 _ q594 _ (Tropic.Mag.times _ _ _ _ q819 2)) :); have q1003 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q13 _ q69 _ (@Tropic.Mag.plus q13 _ q69 _ (Tropic.Mag.ofUnit _ _ q69 _ q753) _ q567) _
     (@Tropic.Mag.plus q13 _ q69 _ q580 _ q585)) _ q1002 :); have q1018 := (fun (q1000 : Tropic.Cmp q13 q68 q58 q66) => have q1009 := (fun (q1004 : ¬Tropic.Cmp q13 q68 q66 q27) => have q1005 := (Tropic.X.D.small _ true _ true q27 _
     (Tropic.X.NF.one q13) q1004 :); have q1006 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q1005 q884) (Tropic.X.D.negate _ _ _ _ _ q952 q953) q957 :); have q1007 := (Tropic.Step.sign_zero _ _
     (Tropic.X.D.donePos _ _ _ _ q1006 q515) q517 :); (Tropic.Step.cmp_link _ _ _ _ q1000 (Tropic.Step.cmp_link _ q68 _ _ q751 q688) q1007 :) :); have q1010 := (Tropic.Step.cmp_link _ _ _ _ q1000
     (Tropic.Step.cmp_link _ q68 _ _ q751 q688) :); have q1011 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q13 _ 41 q66 133 rfl rfl) _ _ q79 (Classical.byContradiction q1009) q1010 (Tropic.Mag.leftMark _ _ _ _ q70) :);
     have q1012 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q13 _ q69 _ (@Tropic.Mag.weak q13 _ q69 q68 q58 _ q544 q66 _ (@Tropic.spot_intro q13 _ 41 q66 133 rfl rfl) q1000 (Tropic.Step.cmp_link _ q68 _ _ q751 q688)
     (Tropic.Mag.leftMark _ _ _ _ q70)) 2) _ (Tropic.Mag.times _ _ _ _ q1011 2) :); have q1013 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q998 3) _ q1012 :); have q1014 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q602 _ q758) _ (Tropic.Mag.plus _ _ _ _ q771 _ q1013) :); have q1015 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q13 _ q69 _ (Tropic.Mag.plus _ _ _ _ q379 _ q390) _ q875) _
     (Tropic.Mag.plus _ _ _ _ q1003 _ q1014) :); have q1016 := (Tropic.Mag.forceOut _ _ _ _ _ _ q864 _ _ q865 q1 q121 _ q1015 (@Tropic.checked q13 _ _ 133 rfl (@Eq.refl Bool true)) :); have q1017 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q83 q84) q1016 :); (Tropic.Mag.finish _ _ q1017 :) :); have q1022 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q1021 _ q390) _ (Tropic.Mag.plus _ _ _ _ q722 _ q816) :);
     have q1023 := (Tropic.Mag.plus _ _ _ _ q756 _ (@Tropic.Mag.plus q13 _ q69 _ (@Tropic.Mag.times q13 _ q69 _ (@Tropic.Mag.strong q13 _ q69 q68 q27 _ q79 q15 _ q80 q81 q38) 2) _ q595) :); have q1024 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q13 _ q69 _ (Tropic.Mag.times _ _ _ _ q819 2) _ (@Tropic.Mag.times q13 _ q69 _ (@Tropic.Mag.weak q13 _ q69 q68 q27 _ q79 q60 _ q564 q562 q38 (Tropic.Mag.leftMark _ _ _ _ q70)) 3)) _
     (@Tropic.Mag.plus q13 _ q69 _ q601 _ (@Tropic.Mag.weak q13 _ q69 q68 q60 _ q564 q61 _ (@Tropic.spot_intro q13 _ 35 q61 133 rfl rfl) (Classical.byContradiction q576) (Tropic.Step.cmp_link _ q68 _ _ q562 q38)
     (Tropic.Mag.leftMark _ _ _ _ q70))) :); have q1030 := (fun (q1019 : Tropic.Cmp q13 q68 q58 q16) => have q1025 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q998 3) _ (@Tropic.Mag.times q13 _ q69 _
     (@Tropic.Mag.weak q13 _ q69 q68 q58 _ q544 q16 _ (@Tropic.spot_intro q13 _ 42 q16 133 rfl rfl) q1019 (Tropic.Step.cmp_link _ q68 _ _ q751 q688) (Tropic.Mag.leftMark _ _ _ _ q70)) 2) :); have q1026 := (Tropic.Mag.plus _ _ _ _ q880 _
     (Tropic.Mag.plus _ _ _ _ q770 _ q1025) :); have q1027 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q755 _ q1023) _ (Tropic.Mag.plus _ _ _ _ q1024 _ q1026) :);
     have q1028 := (Tropic.Mag.forceOut _ _ _ _ _ _ q864 _ _ q865 q1 q121 _ (Tropic.Mag.plus _ _ _ _ q1022 _ q1027) (@Tropic.checked q13 _ _ 133 rfl (@Eq.refl Bool true)) :); have q1029 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q83 q84) q1028 :); (Tropic.Mag.finish _ _ q1029 :) :); have q1031 := (Tropic.X.D.small _ true _ true _ _ (Tropic.X.NF.atom q13 q16) q1030 :); have q1032 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.small _ true _ false _ _ q515 q1018) (Tropic.X.D.negate _ _ _ _ _ q1031 q525) q975 :); have q1036 := (fun (q999 : ¬Tropic.Cmp q13 q68 q58 q19) => have q1033 := (Tropic.X.D.small q13 true q58 true q19 q23
     (Tropic.X.NF.atom q13 q19) q999 :); have q1034 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q1033 q871) q1032 q979 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q750)
     (Tropic.X.D.doneNeg _ _ _ _ _ q1034 q524 q981) :) :); have q1037 := (Tropic.Mag.weak _ _ _ _ _ _ q544 _ _ (@Tropic.spot_intro q13 _ 39 q19 133 rfl rfl) (Classical.byContradiction q1036) (Tropic.Step.cmp_link _ q68 _ _ q751 q688)
     (Tropic.Mag.leftMark _ _ _ _ q70) :); have q1038 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q998 3) _ (Tropic.Mag.times _ _ _ _ q1037 2) :); have q1039 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q602 _ q758) _
     (Tropic.Mag.plus _ _ _ _ q771 _ q1038) :); have q1040 := (Tropic.Mag.plus _ _ _ _ q725 _ (Tropic.Mag.plus _ _ _ _ q757 _ q1039) :); have q1042 := (Tropic.Mag.forceOut _ _ _ _ _ _ q864 _ _ q865 q1 q121 _ q1040 q1041 :);
     have q1043 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q83 q84) q1042 :); (Tropic.Mag.finish _ _ q1043 :) :); have q1046 := (fun (q687 : Tropic.Cmp q13 q68 q58 q19) => Tropic.Step.cmp_link _ _ _ _ q687
     (Tropic.Step.cmp_link _ q68 _ _ q542 q394) (Classical.byContradiction q1044) :); have q1047 := (Tropic.X.D.small q13 true q58 true q19 q23 (Tropic.X.NF.atom q13 q19) q1046 :); have q1050 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q1049 _ q126) _ (@Tropic.Mag.plus q13 _ q69 _ q127 _ (Tropic.Mag.times _ _ _ _ q347 2)) :); have q1054 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q13 _ q69 _ (@Tropic.Mag.ofUnit q13 _ q69 _
     (@Tropic.Mag.ofOne q13 _ _ q79)) _ q126) _ (@Tropic.Mag.plus q13 _ q69 _ q127 _ (Tropic.Mag.times _ _ _ _ q347 2)) :); have q1178 := (fun (q34 : Tropic.Promo q13 true q16 q21) => have q395 := (Tropic.Step.cmp_link _ q68 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q34) q394 :); have q396 := (Tropic.Step.prod_nz q13 q21 q21 q51 (Tropic.Op.powTwo q13 q21) q395 q395 :); have q469 := (fun (q391 : ¬Tropic.Promo q13 true q56 q47) =>
     have q461 := (Tropic.X.D.lack q13 q56 true q47 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q47 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))
     (Tropic.X.NF.atom q13 q47) q391 :); have q466 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q461 q462) (Tropic.X.D.good _ _ q56 _ _ _ q459 q460) q465 :); have q467 := (Tropic.Step.sign_zero _ _ q418
     (Tropic.X.D.doneNeg _ _ _ _ _ q466 q451 q456) :); (Tropic.Step.prod_nz _ q51 _ _ (Tropic.Op.divRow q13 q51 q55) q396 q410 q467 :) :); have q470 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q469) :);
     have q471 := (Tropic.Step.cmp_link _ q68 _ _ q470 (@Tropic.Step.prod_nz q13 q51 _ q56 (Tropic.Op.divRow q13 q51 q55) q396 q410) :); have q472 := (Tropic.Step.prod_nz q13 q47 q46 q48 rfl q471 q384 :);
     have q473 := (Tropic.Mag.ofMul _ _ _ _ (@Tropic.spot_intro q13 _ 18 q47 133 rfl rfl) _ _ q386 _ _ (@Tropic.spot_intro q13 _ 19 q48 133 rfl rfl) rfl q472 :); have q474 := (Tropic.Mag.ofUnit _ _ q69 _ (Tropic.Mag.negUnit _ _ _ q473) :);
     have q476 := (Tropic.Step.cmp_link q13 q68 q48 q50 (@best' G κ C V f w _ m q18) q472 :); have q480 := (Tropic.Mag.ofMul _ _ _ _ q477 _ _ q478 _ _ q479 (@Eq.refl (Hy ℝ) q50) q476 :); have q481 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.ofUnit _ _ q69 _ q480) _ (@Tropic.Mag.weak q13 _ q69 q68 q48 _ (@Tropic.spot_intro q13 _ 19 q48 133 rfl rfl) q50 _ q479 (@best' G κ C V f w _ m q18) q472 (Tropic.Mag.leftMark _ _ _ _ q70)) :);
     have q482 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q474 _ q475) _ q481 :); have q485 := (Tropic.Mag.ofMul _ _ _ _ q483 _ _ q483 _ _ q484 (Tropic.Op.powTwo q13 q21) q396 :); have q486 := (Tropic.Mag.ofUnit _ _ q69 _
     (Tropic.Mag.negUnit _ _ _ q485) :); have q491 := (Tropic.Mag.plus _ _ _ _ q486 _ (Tropic.Mag.ofUnit _ _ q69 _ q490) :); have q493 := (Tropic.Mag.plus _ _ _ _ q482 _ (Tropic.Mag.plus _ _ _ _ q491 _ q492) :);
     have q494 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q379 _ q390) _ q493 :); have q495 := (Tropic.Mag.ofUnit _ _ q69 _ (@Tropic.Mag.negUnit q13 _ _ (@Tropic.Mag.ofMul q13 _ q51 _ q484 _ _
     (@Tropic.spot_intro q13 _ 29 _ 133 rfl rfl) q56 _ (@Tropic.spot_intro q13 _ 30 q56 133 rfl rfl) (Tropic.Op.divRow q13 q51 q55) (@Tropic.Step.prod_nz q13 q51 _ q56 (Tropic.Op.divRow q13 q51 q55) q396 q410))) :);
     have q547 := (Tropic.Mag.plus _ _ _ _ q495 _ (Tropic.Mag.ofUnit _ _ q69 _ q546) :); have q581 := (Tropic.Mag.plus _ _ _ _ q547 _ (Tropic.Mag.plus _ _ _ _ q567 _ q580) :); have q596 := (Tropic.Mag.plus _ _ _ _ q581 _
     (Tropic.Mag.plus _ _ _ _ q591 _ q595) :); have q603 := (Tropic.Mag.plus _ _ _ _ q602 _ (@Tropic.Mag.plus q13 _ q69 _ (@Tropic.Mag.weak q13 _ q69 q68 q60 _ q564 q61 _ (@Tropic.spot_intro q13 _ 35 q61 133 rfl rfl)
     (Classical.byContradiction q576) (Tropic.Step.cmp_link _ q68 _ _ q562 q38) (Tropic.Mag.leftMark _ _ _ _ q70)) _ (@Tropic.Mag.weak q13 _ q69 q68 q56 _ (@Tropic.spot_intro q13 _ 30 q56 133 rfl rfl) q47 _
     (@Tropic.spot_intro q13 _ 18 q47 133 rfl rfl) q470 (@Tropic.Step.prod_nz q13 q51 _ q56 (Tropic.Op.divRow q13 q51 q55) q396 q410) (Tropic.Mag.leftMark _ _ _ _ q70))) :); have q683 := (fun (q681 : Tropic.Good q13 false false q49) =>
     Tropic.Step.cmp_link q13 q68 q48 q50 (@best' G κ C V f w _ m q18) q472 (@Tropic.Step.prod_left q13 q49 _ q50 (@Eq.refl (Hy ℝ) q50) q681) :); have q684 := (Tropic.Mag.weak _ _ _ _ _ _ q477 _ _
     (@Tropic.spot_intro q13 _ 38 q63 133 rfl rfl) (Classical.byContradiction q680) q683 (Tropic.Mag.leftMark _ _ _ _ q70) :); have q1055 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q13 _ q69 _ q353 _ (Tropic.Mag.ofUnit _ _ q69 _ q359)) _
     (@Tropic.Mag.plus q13 _ q69 _ (@Tropic.Mag.weak q13 _ q69 q68 q9 _ q865 q43 _ q358 q338 (@Tropic.Step.cmp_z q13 q2 q9 _ q1) (Tropic.Mag.leftMark _ _ _ _ q70)) _ (@Tropic.Mag.plus q13 _ q69 _ q388 _ q474)) :);
     have q1057 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q13 _ q69 q68 q48 _ (@Tropic.spot_intro q13 _ 19 q48 133 rfl rfl) q50 _ q479 (@best' G κ C V f w _ m q18) q472 (Tropic.Mag.leftMark _ _ _ _ q70)) _ q1056 :);
     have q1058 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q13 _ q69 _ q475 _ (Tropic.Mag.ofUnit _ _ q69 _ q480)) _ q1057 :); have q1059 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 _ q69 _ (@Tropic.Mag.ofInv q13 _ q55 _
     (@Tropic.spot_intro q13 _ 28 q55 133 rfl rfl) _ _ (@Tropic.spot_intro q13 _ 29 _ 133 rfl rfl) rfl (@Tropic.Step.prod_nz q13 q54 _ q55 (Tropic.Op.powSplit q13 q53 1 2) q408 q489))) _ q495 :); have q1060 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q13 _ q69 _ (@Tropic.Mag.ofMul q13 _ q54 _ (@Tropic.spot_intro q13 _ 27 q54 133 rfl rfl) _ _ q488 q55 _ (@Tropic.spot_intro q13 _ 28 q55 133 rfl rfl) (Tropic.Op.powSplit q13 q53 1 2)
     (@Tropic.Step.prod_nz q13 q54 _ q55 (Tropic.Op.powSplit q13 q53 1 2) q408 q489))) _ q1059 :); have q1061 := (Tropic.Mag.plus _ _ _ _ q1058 _ (Tropic.Mag.plus _ _ _ _ q491 _ q1060) :); have q1062 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q1054 _ q1055) _ q1061 :); have q1123 := (fun (q1048 : Tropic.Cmp q13 q68 q58 q66) => have q1069 := (fun (q1064 : ¬Tropic.Cmp q13 q68 q66 q27) => have q1065 := (Tropic.X.D.small _ true _ true q27 _
     (Tropic.X.NF.one q13) q1064 :); have q1066 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q1065 q884) (Tropic.X.D.negate _ _ _ _ _ q952 q953) q957 :); have q1067 := (Tropic.Step.sign_zero _ _
     (Tropic.X.D.donePos _ _ _ _ q1066 q515) q517 :); (Tropic.Step.cmp_link _ _ _ _ q1048 (Tropic.Step.cmp_link _ q68 _ _ q542 q394) q1067 :) :); have q1070 := (Tropic.Step.cmp_link _ _ _ _ q1048
     (Tropic.Step.cmp_link _ q68 _ _ q542 q394) :); have q1071 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q13 _ 41 q66 133 rfl rfl) _ _ q79 (Classical.byContradiction q1069) q1070 (Tropic.Mag.leftMark _ _ _ _ q70) :);
     have q1072 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q1071 2) _ (@Tropic.Mag.times q13 _ q69 _ (@Tropic.Mag.weak q13 _ q69 q68 q16 _ (@Tropic.spot_intro q13 _ 42 q16 133 rfl rfl) q21 _ q483
     (Tropic.Step.promo_cmp _ _ _ _ q34) q394 (Tropic.Mag.leftMark _ _ _ _ q70)) 2) :); have q1073 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q13 _ q69 _ (@Tropic.Mag.weak q13 _ q69 q68 q58 _ q544 q66 _
     (@Tropic.spot_intro q13 _ 41 q66 133 rfl rfl) q1048 (Tropic.Step.cmp_link _ q68 _ _ q542 q394) (Tropic.Mag.leftMark _ _ _ _ q70)) 2) _ q1072 :); have q1078 := (fun (q1053 : Tropic.Cmp q13 q68 q53 q27) =>
     have q1074 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q13 _ q69 _ q684 _ (@Tropic.Mag.times q13 _ q69 _ (@Tropic.Mag.weak q13 _ q69 q68 q53 _ q487 q27 _ q79 q1053 (Tropic.Step.cmp_link _ q68 _ _ q399 q38)
     (Tropic.Mag.leftMark _ _ _ _ q70)) 3)) _ q1073 :); have q1075 := (Tropic.Mag.plus _ _ _ _ q1063 _ (Tropic.Mag.plus _ _ _ _ q603 _ q1074) :); have q1076 := (Tropic.Mag.forceOut _ _ _ _ _ _ q864 _ _ q865 q1 q121 _
     (Tropic.Mag.plus _ _ _ _ q1062 _ q1075) (@Tropic.checked q13 _ _ 133 rfl (@Eq.refl Bool true)) :); have q1077 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q83 q84) q1076 :); (Tropic.Mag.finish _ _ q1077 :) :);
     have q1079 := (Tropic.X.D.small _ true _ true q27 _ (Tropic.X.NF.one q13) q1078 :); have q1082 := (fun (q1052 : ¬Tropic.Cmp q13 q68 q53 q52) => have q1080 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q1079 q97)
     (@Tropic.X.D.negate q13 _ q53 q365 _ (@Tropic.X.D.small q13 _ q53 _ q52 q365 (Tropic.X.NF.atom q13 q52) q1052) q369) q993 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q376)
     (Tropic.X.D.doneNeg _ _ _ _ _ q1080 q368 q995) :) :); have q1086 := (fun (q1051 : ¬Tropic.Cmp q13 q68 q52 q45) => have q1083 := (Tropic.X.D.doneNeg _ _ _ _ _ (@Tropic.X.D.plus q13 _ q52 _ _ _ (@Tropic.X.D.negate q13 _ q52 q778 _
     (@Tropic.X.D.small q13 _ q52 _ q45 q778 q781 q1051) q783) (Tropic.X.D.negate _ _ _ _ _ q795 q796) q798) (Tropic.X.NF.atom q13 q52) q800 :); have q1084 := (Tropic.Step.sign_zero q13 q52 (Cash.NSARules.nat_nonneg
     (HFinset.card S)) q1083 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1082) (Tropic.Step.cmp_link _ q68 _ _ q399 q38) q1084 :) :); have q1087 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1082)
     (Tropic.Step.cmp_link _ q68 _ _ q399 q38) :); have q1088 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1086) q1087 :); have q1089 := (Tropic.Mag.ofMul _ _ _ _ q807 _ _ q808 _ _ q809 rfl q1088 :);
     have q1090 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q69 _ q1089) 3 :); have q1091 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q13 _ q69 q68 q9 _ q865 q43 _ q358 q338 (@Tropic.Step.cmp_z q13 q2 q9 _ q1)
     (Tropic.Mag.leftMark _ _ _ _ q70)) _ (Tropic.Mag.plus _ _ _ _ q1090 _ q388) :); have q1092 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q13 _ q69 _ q353 _ (Tropic.Mag.ofUnit _ _ q69 _ q359)) _ q1091 :);
     have q1093 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q1050 _ q1092) _ (@Tropic.Mag.plus q13 _ q69 _ (@Tropic.Mag.plus q13 _ q69 _ (Tropic.Mag.plus _ _ _ _ q474 _ q475) _ (@Tropic.Mag.plus q13 _ q69 _
     (Tropic.Mag.ofUnit _ _ q69 _ q480) _ q1057)) _ (Tropic.Mag.plus _ _ _ _ q491 _ q1060)) :); have q1101 := (fun (q1097 : ¬Tropic.Cmp q13 q68 q44 q60) => have q1098 := (Tropic.X.D.doneNeg _ _ _ _ _ (@Tropic.X.D.plus q13 _ q44 q90 _ _ q828
     (@Tropic.X.D.negate q13 _ q44 q551 _ (@Tropic.X.D.small q13 _ q44 _ q60 q551 q553 q1097) q555) q831) (Tropic.X.NF.atom q13 q44) q827 :); have q1099 := (Tropic.Step.sign_zero q13 q44 (Cash.NSARules.nat_nonneg
     (HFinset.card w.S)) q1098 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1086) q1087 (Tropic.Step.prod_right q13 q10 q44 q45 rfl q1099) :) :); have q1104 := (fun (q1102 : Tropic.Good q13 false false q44) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1086) q1087 (Tropic.Step.prod_right q13 q10 q44 q45 rfl q1102) :); have q1105 := (Tropic.Mag.weak _ _ _ _ _ _ q808 _ _ q564 (Classical.byContradiction q1101) q1104
     (Tropic.Mag.leftMark _ _ _ _ q70) :); have q1110 := (fun (q1106 : ¬Tropic.Cmp q13 q68 q10 q11) => have q1107 := (Tropic.X.D.doneNeg _ _ _ _ _ (@Tropic.X.D.plus q13 _ q10 q90 _ _ q843 (@Tropic.X.D.negate q13 _ q10 q101 _
     (@Tropic.X.D.small q13 _ q10 _ q11 q101 q103 q1106) q100) q845) (Tropic.X.NF.atom q13 q10) q842 :); have q1108 := (Tropic.Step.sign_zero q13 q10 (Cash.NSARules.nat_nonneg k) q1107 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q1086) q1087 (Tropic.Step.prod_left q13 q10 q44 q45 rfl q1108) :) :); have q1113 := (fun (q1111 : Tropic.Good q13 false false q10) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1086) q1087
     (Tropic.Step.prod_left q13 q10 q44 q45 rfl q1111) :); have q1114 := (Tropic.Mag.weak _ _ _ _ _ _ q807 _ _ q122 (Classical.byContradiction q1110) q1113 (Tropic.Mag.leftMark _ _ _ _ q70) :); have q1115 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.times _ _ _ _ q1105 3) _ (Tropic.Mag.times _ _ _ _ q1114 3) :); have q1116 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q13 _ q69 _ (@Tropic.Mag.weak q13 _ q69 q68 q52 _
     (@Tropic.spot_intro q13 _ 40 q52 133 rfl rfl) q45 _ q809 (Classical.byContradiction q1086) q1087 (Tropic.Mag.leftMark _ _ _ _ q70)) 3) _ q1115 :); have q1117 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q13 _ q69 _
     (@Tropic.Mag.weak q13 _ q69 q68 q60 _ q564 q61 _ (@Tropic.spot_intro q13 _ 35 q61 133 rfl rfl) (Classical.byContradiction q576) (Tropic.Step.cmp_link _ q68 _ _ q562 q38) (Tropic.Mag.leftMark _ _ _ _ q70)) _
     (@Tropic.Mag.weak q13 _ q69 q68 q56 _ (@Tropic.spot_intro q13 _ 30 q56 133 rfl rfl) q47 _ (@Tropic.spot_intro q13 _ 18 q47 133 rfl rfl) q470 (@Tropic.Step.prod_nz q13 q51 _ q56 (Tropic.Op.divRow q13 q51 q55) q396 q410)
     (Tropic.Mag.leftMark _ _ _ _ q70))) _ q1116 :); have q1118 := (Tropic.Mag.plus _ _ _ _ q684 _ (@Tropic.Mag.times q13 _ q69 _ (@Tropic.Mag.weak q13 _ q69 q68 q53 _ q487 q52 _ (@Tropic.spot_intro q13 _ 40 q52 133 rfl rfl)
     (Classical.byContradiction q1082) (Tropic.Step.cmp_link _ q68 _ _ q399 q38) (Tropic.Mag.leftMark _ _ _ _ q70)) 3) :); have q1119 := (Tropic.Mag.plus _ _ _ _ q1117 _ (Tropic.Mag.plus _ _ _ _ q1118 _ q1073) :);
     have q1120 := (Tropic.Mag.plus _ _ _ _ q1093 _ (Tropic.Mag.plus _ _ _ _ q1096 _ q1119) :); have q1121 := (Tropic.Mag.forceOut _ _ _ _ _ _ q864 _ _ q865 q1 q121 _ q1120 (@Tropic.checked q13 _ _ 133 rfl (@Eq.refl Bool true)) :);
     have q1122 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q83 q84) q1121 :); (Tropic.Mag.finish _ _ q1122 :) :); have q1127 := (fun (q686 : ¬Tropic.Cmp q13 q68 q58 q16) => have q1124 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.small _ true _ false _ _ q515 q1123) (@Tropic.X.D.negate q13 _ q58 q25 _ (@Tropic.X.D.small q13 _ q58 _ q16 q25 (Tropic.X.NF.atom q13 q16) q686) q525) q975 :); have q1125 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.scale _ _ _ _ _ _ _ _ q1047 q871) q1124 q979 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q541) (Tropic.X.D.doneNeg _ _ _ _ _ q1125 q524 q981) :) :); have q1128 := (Tropic.Mag.weak _ _ _ _ _ _ q544 _ _
     (@Tropic.spot_intro q13 _ 42 q16 133 rfl rfl) (Classical.byContradiction q1127) (Tropic.Step.cmp_link _ q68 _ _ q542 q394) (Tropic.Mag.leftMark _ _ _ _ q70) :); have q1129 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.times _ _ _ _ q1128 2) _ (@Tropic.Mag.times q13 _ q69 _ (@Tropic.Mag.weak q13 _ q69 q68 q16 _ (@Tropic.spot_intro q13 _ 42 q16 133 rfl rfl) q21 _ q483 (Tropic.Step.promo_cmp _ _ _ _ q34) q394
     (Tropic.Mag.leftMark _ _ _ _ q70)) 2) :); have q1135 := (fun (q377 : Tropic.Cmp q13 q68 q53 q27) => have q685 := (Tropic.Mag.plus _ _ _ _ q684 _ (@Tropic.Mag.times q13 _ q69 _ (@Tropic.Mag.weak q13 _ q69 q68 q53 _ q487 q27 _ q79 q377
     (Tropic.Step.cmp_link _ q68 _ _ q399 q38) (Tropic.Mag.leftMark _ _ _ _ q70)) 3) :); have q1130 := (Tropic.Mag.plus _ _ _ _ q603 _ (Tropic.Mag.plus _ _ _ _ q685 _ q1129) :); have q1131 := (Tropic.Mag.plus _ _ _ _ q494 _
     (Tropic.Mag.plus _ _ _ _ q596 _ q1130) :); have q1133 := (Tropic.Mag.forceOut _ _ _ _ _ _ q864 _ _ q865 q1 q121 _ q1131 q1132 :); have q1134 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q83 q84) q1133 :);
     (Tropic.Mag.finish _ _ q1134 :) :); have q1136 := (Tropic.X.D.small _ true _ true q27 _ (Tropic.X.NF.one q13) q1135 :); have q1139 := (fun (q362 : ¬Tropic.Cmp q13 q68 q53 q52) => have q1137 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q1136 q97) (@Tropic.X.D.negate q13 _ q53 q365 _ (@Tropic.X.D.small q13 _ q53 _ q52 q365 (Tropic.X.NF.atom q13 q52) q362) q369) q993 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q376)
     (Tropic.X.D.doneNeg _ _ _ _ _ q1137 q368 q995) :) :); have q1143 := (fun (q361 : ¬Tropic.Cmp q13 q68 q52 q45) => have q1140 := (Tropic.X.D.doneNeg _ _ _ _ _ (@Tropic.X.D.plus q13 _ q52 _ _ _ (@Tropic.X.D.negate q13 _ q52 q778 _
     (@Tropic.X.D.small q13 _ q52 _ q45 q778 q781 q361) q783) (Tropic.X.D.negate _ _ _ _ _ q795 q796) q798) (Tropic.X.NF.atom q13 q52) q800 :); have q1141 := (Tropic.Step.sign_zero q13 q52 (Cash.NSARules.nat_nonneg
     (HFinset.card S)) q1140 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1139) (Tropic.Step.cmp_link _ q68 _ _ q399 q38) q1141 :) :); have q1144 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1139)
     (Tropic.Step.cmp_link _ q68 _ _ q399 q38) :); have q1145 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1143) q1144 :); have q1146 := (Tropic.Mag.ofMul _ _ _ _ q807 _ _ q808 _ _ q809 (@Eq.refl (Hy ℝ) q45) q1145 :);
     have q1147 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q69 _ q1146) 3 :); have q1148 := (Tropic.Mag.plus _ _ _ _ q360 _ (Tropic.Mag.plus _ _ _ _ q1147 _ q388) :); have q1149 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q355 _ q1148) _ q493 :); have q1155 := (fun (q1151 : ¬Tropic.Cmp q13 q68 q44 q60) => have q1152 := (Tropic.X.D.doneNeg _ _ _ _ _ (@Tropic.X.D.plus q13 _ q44 q90 _ _ q828 (@Tropic.X.D.negate q13 _ q44 q551 _
     (@Tropic.X.D.small q13 _ q44 _ q60 q551 q553 q1151) q555) q831) (Tropic.X.NF.atom q13 q44) q827 :); have q1153 := (Tropic.Step.sign_zero q13 q44 (Cash.NSARules.nat_nonneg (HFinset.card w.S)) q1152 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q1143) q1144 (Tropic.Step.prod_right q13 q10 q44 q45 rfl q1153) :) :); have q1158 := (fun (q1156 : Tropic.Good q13 false false q44) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1143) q1144
     (Tropic.Step.prod_right q13 q10 q44 q45 rfl q1156) :); have q1159 := (Tropic.Mag.weak _ _ _ _ _ _ q808 _ _ q564 (Classical.byContradiction q1155) q1158 (Tropic.Mag.leftMark _ _ _ _ q70) :); have q1160 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.times q13 _ q69 _ (@Tropic.Mag.weak q13 _ q69 q68 q52 _ (@Tropic.spot_intro q13 _ 40 q52 133 rfl rfl) q45 _ q809 (Classical.byContradiction q1143) q1144 (Tropic.Mag.leftMark _ _ _ _ q70)) 3) _
     (Tropic.Mag.times _ _ _ _ q1159 3) :); have q1161 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q13 _ q69 _ (@Tropic.Mag.weak q13 _ q69 q68 q60 _ q564 q61 _ (@Tropic.spot_intro q13 _ 35 q61 133 rfl rfl) (Classical.byContradiction q576)
     (Tropic.Step.cmp_link _ q68 _ _ q562 q38) (Tropic.Mag.leftMark _ _ _ _ q70)) _ (@Tropic.Mag.weak q13 _ q69 q68 q56 _ (@Tropic.spot_intro q13 _ 30 q56 133 rfl rfl) q47 _ (@Tropic.spot_intro q13 _ 18 q47 133 rfl rfl) q470
     (@Tropic.Step.prod_nz q13 q51 _ q56 (Tropic.Op.divRow q13 q51 q55) q396 q410) (Tropic.Mag.leftMark _ _ _ _ q70))) _ q1160 :); have q1166 := (fun (q1162 : ¬Tropic.Cmp q13 q68 q10 q11) => have q1163 := (Tropic.X.D.doneNeg _ _ _ _ _
     (@Tropic.X.D.plus q13 _ q10 q90 _ _ q843 (@Tropic.X.D.negate q13 _ q10 q101 _ (@Tropic.X.D.small q13 _ q10 _ q11 q101 q103 q1162) q100) q845) (Tropic.X.NF.atom q13 q10) q842 :); have q1164 := (Tropic.Step.sign_zero q13 q10
     (Cash.NSARules.nat_nonneg k) q1163 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1143) q1144 (Tropic.Step.prod_left q13 q10 q44 q45 rfl q1164) :) :); have q1169 := (fun (q1167 : Tropic.Good q13 false false q10) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1143) q1144 (Tropic.Step.prod_left q13 q10 q44 q45 rfl q1167) :); have q1170 := (Tropic.Mag.weak _ _ _ _ _ _ q807 _ _ q122 (Classical.byContradiction q1166) q1169
     (Tropic.Mag.leftMark _ _ _ _ q70) :); have q1171 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q1170 3) _ q684 :); have q1172 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q13 _ q69 _
     (@Tropic.Mag.weak q13 _ q69 q68 q53 _ q487 q52 _ (@Tropic.spot_intro q13 _ 40 q52 133 rfl rfl) (Classical.byContradiction q1139) (Tropic.Step.cmp_link _ q68 _ _ q399 q38) (Tropic.Mag.leftMark _ _ _ _ q70)) 3) _ q1129 :);
     have q1173 := (Tropic.Mag.plus _ _ _ _ q1161 _ (Tropic.Mag.plus _ _ _ _ q1171 _ q1172) :); have q1174 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q581 _ q1150) _ q1173 :);
     have q1176 := (Tropic.Mag.forceOut _ _ _ _ _ _ q864 _ _ q865 q1 q121 _ (Tropic.Mag.plus _ _ _ _ q1149 _ q1174) q1175 :); have q1177 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q83 q84) q1176 :);
     (Tropic.Mag.finish _ _ q1177 :) :); have q1179 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q13 q16 true q21 q26 q33 q1178) q702 :); have q1181 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q532 q1179 q1180)
     (Tropic.X.NF.atom q13 q16) q537 :); have q1182 := (Iff.mp (Tropic.Step.inv_good q13 q15 q16 rfl true true) q1181 :);
     (@Iff.mp (0 < q15) (¬Tropic.Good q13 true true q15) (Tropic.Op.ltNot q13 q14 q15) (@And.left _ _ (@Q_large _)) q1182 :)
   exact id (Classical.byContradiction q1184))

theorem zoom_tail {S} (m : S ⊆ deck) {k : ℕˢ}
    (h : HFinset.card S = k * HFinset.card w.S)
    {i} (ib : i ≤ 509999990) (km : (QS i).Mod k) :
    Small (QS i) w.mass (ex (w.zoom S) (w.zoom ∅) (G.res (Q (i+2))/2)) := by
  have a : w.gain * radius w.r (w.n*QN (i+1)) ≤ Q (i+2)/2 := by
    rw [gain,← div_eq_inv_mul,div_le_iff₀ w.tuning.2.1]
    unfold radius
    apply min_le_of_right_le
    apply max_le (by (set_option backward.isDefEq.respectTransparency false in
                      let q2 := Q (i + 2)
                      have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      let q4 := q2 / 2
                      let q5 := q4 * amp w
                      have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                      have q8 := Tropic.Op.flipMul q7 q2 (Tropic.Op.inv q7 2) q4 (Tropic.Op.divRow q7 q2 2)
                      have q9 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
                      have q10 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 0 (fun h => q4) fun h => q2 }) 0 q4 7 rfl rfl
                      have q11 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 0 (fun h => q4) fun h => q2 }) 1 q2 7 rfl rfl
                      have q12 := Tropic.Lin.rscale _ _ _ _ q10 _ _ q11 _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q8 q9)
                      have q16 := fun (q14 : ¬Tropic.Good q7 true false (amp w)) => @Iff.mp (0 < amp w) (¬Tropic.Good q7 true true (amp w)) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) (amp w)) (@And.left _ _ (@And.right _ _
                        (@tuning G κ C V f w))) (Tropic.Step.sign_cover _ _ q14)
                      have q22 := Tropic.checked q7 ({ base := 7, env := Tropic.fork q7 0 (fun h => q4) fun h => q2 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 0)) 2)
                        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 1)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) 2)) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 7 1))) 1))) 7 rfl rfl
                      have q23 := @Iff.mp (0 < q2) (¬Tropic.Good q7 true true q2) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q2) (@And.left _ _ (@Q_large _))
                      have q25 := fun (q1 : ¬0 ≤ q5) => have q18 := (fun (q13 : Tropic.Good q7 true false q4) => have q17 := (Tropic.Step.prod_sign q7 q4 (amp w) q5 rfl false false q13 (Classical.byContradiction q16) :); (q1 q17 :) :);
                        have q19 := (Tropic.Lin.ofGood _ _ true q2 true _ _ q10 (Tropic.Step.sign_cover _ _ q18) :); have q20 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q19 2 :);
                        have q21 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q12) _ q20 :);
                        (Tropic.Lin.finish q7 ({ base := 7, env := Tropic.fork q7 0 (fun h => q4) fun h => q2 }) true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                           (Nat.pow 7 0)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 1)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) 2)) q21 0 q22 q23 :)
                      exact Classical.byContradiction q25))
    rw [flex_mul, ← mul_assoc, ← w.tuning.1,mul_comm]
    exact mul_le_mul_of_nonneg_right (flex_Q (i+1)) w.tuning.2.1.le
  have b : w.ampR * G.res (radius w.r (w.n*QN (i+1))) ≤ G.res (Q (i+2))/2 := by
    rw [ampR, ← G.res_mul w.mg (by (set_option backward.isDefEq.respectTransparency false in
                                    let q2 := radius w.r (w.n * QN (i + 1))
                                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                    have q7 := fun (q3 : Tropic.Good q5 false false (Q i)) => @Iff.mp (0 < Q i) (¬Tropic.Good q5 true true (Q i)) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) (Q i)) (And.left (Q_large i))
                                      (Tropic.Step.of_zero q5 (Q i) true q3)
                                    let q8 := Tropic.Step.one q5
                                    have q9 := Tropic.Step.cmp_link q5 (Scale.v (QS i)) (Q i) q8 (@And.right _ _ (@QS_cmp i)) q7
                                    have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q8) }) 2 (Tropic.Op.sub q5 q2 q8) 7 rfl rfl
                                    have q12 := @Iff.mp (q2 ≤ 1) (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 q8)) (Tropic.Op.leSub q5 q2 q8) (@And.right _ _ (@radius_range G _ _))
                                    have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q8) }) 0 q8 7 rfl rfl
                                    have q21 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q8) }) 1 q2 7 rfl rfl
                                    have q23 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q8) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                      (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                                    have q25 := fun (q1 : ¬Scale.Mod G q2) => have q18 := (fun (q16 : Tropic.Good q5 true true q2) => have q17 := (Tropic.Step.sign_zero q5 q2 (@And.left _ _ (@radius_range G _ _)) q16 :);
                                      (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1 q17 :) :); have q20 := (fun (q10 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 q8) => have q14 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q13 q10) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q11 q12) :); have q15 := (Tropic.Lin.plus _ _ _ _ _
                                      (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q8 _ (@Tropic.spot_intro q5 _ 0 q8 7 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl)
                                      (@Tropic.Op.subRow q5 q2 q8))) _ q14 :); (Tropic.Lin.finish q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q8) }) true q2 true
                                      (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 0)))
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q15 0
                                      (@Tropic.checked q5 _ _ 7 rfl rfl) q18 :) :); have q22 := (Tropic.Mag.weak _ _ _ _ _ _ q21 _ _ q13 (Classical.byContradiction q20) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) (Tropic.Mag.twoMark q5
                                      (Scale.v G)) :); have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q21 q1 q9 _ q22 q23 :); (Tropic.Mag.finish _ _ q24 :)
                                    exact Classical.byContradiction q25))]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := radius w.r (w.n * QN (i + 1))
     let q3 := gain w * q2
     let q4 := Scale.res G q3
     let q5 := Q (i + 2)
     let q6 := Scale.res G q5
     have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q8 := q6 / 2
     have q10 := fun (q9 : ¬i + 2 < 510000000) => (by omega : False)
     have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q12 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 }
     let q13 := Q 510000000
     let q14 := Tropic.Step.one q12
     have q15 := @Iff.mp _ (¬Tropic.Cmp q12 q5 q13 q14) (@Iff.refl _) (Q_gap (Decidable.byContradiction q10))
     let q17 := Tropic.Step.zero q12
     have q19 := fun (q16 : Tropic.Good q12 false false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q12 true true q13) (Tropic.Op.ltNot q12 q17 q13) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q12 q13 true q16)
     have q20 := Tropic.Step.cmp_link q12 (Scale.v ledgerD) q13 q14 (@And.right _ _ (@QS_cmp _)) q19
     let q21 := Tropic.Step.cost q12 (Scale.v ledgerD)
     let q22 := q5 - Scale.R.val q6
     let q23 := Scale.R.val q4
     let q24 := @Tropic.Op.sub q12 q23 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val q6) (@Scale.R.val G 2))
     let q25 := q3 - q23
     let q26 := @Tropic.Basis.mk q12 (nat_lit 35) (@Tropic.fork q12 (nat_lit 8) (@Tropic.fork q12 (nat_lit 3) (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q21) fun h => q14) (Tropic.fork q12 2 (fun h => Scale.v ledgerD) fun h => q13))
       (@Tropic.fork q12 (nat_lit 5) (Tropic.fork q12 4 (fun h => q5) fun h => Tropic.Step.cost q12 q5) (@Tropic.fork q12 (nat_lit 6) (fun h => q22) (@Tropic.fork q12 (nat_lit 7) (fun h => q24) (fun (x36 : ℕ) => @HDiv.hDiv (NSA.Obj.El
       (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val q6) (@Scale.R.val G 2)))))) (Tropic.fork q12 12 (Tropic.fork q12 10 (Tropic.fork q12 9 (fun h => Scale.R.val q6) fun h => q23) (Tropic.fork q12 11 (fun h =>
       q5 / 2) fun h => Tropic.Op.sub q12 q3 (q5 / 2))) (Tropic.fork q12 14 (Tropic.fork q12 13 (fun h => q3) fun h => q25) (Tropic.fork q12 15 (fun h => Tropic.Op.sub q12 q2 q14) (Tropic.fork q12 16 (fun h => q2) fun h => gain w)))))
     have q27 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q12 q26 1 q14 35 rfl rfl)
     have q28 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q12 q5 (Scale.v G)) _ (Tropic.Mag.negUnit _ _ _ q27)
     have q29 := Tropic.spot_intro q12 q26 2 (Scale.v ledgerD) 35 rfl rfl
     let q31 := Tropic.Step.two q12
     have q32 := Tropic.Mag.ofUnit _ _ q5 _ (Tropic.Mag.negUnit _ _ _ q27)
     have q35 := fun (q33 : Tropic.Good q12 false false q21) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q33)
     have q40 := fun (q30 : Tropic.Cmp q12 q31 q21 q14) => have q36 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q26 0 q21 35 rfl rfl) _ _ (Tropic.spot_intro q12 q26 1 q14 35 rfl rfl) q30 q35 (Tropic.Mag.twoMark q12 q5) :);
       have q37 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q12 q26 0 q21 35 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q32 _ q36) (@Tropic.checked q12 q26 _ 35 rfl rfl) :); have q38 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q12 q26 3 q13 35 rfl rfl) _ _ (Tropic.spot_intro q12 q26 1 q14 35 rfl rfl) (@And.right _ _ (@QS_cmp _)) q19 q37 :); have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q26 1 q14 35 rfl rfl) _ _
       (Tropic.spot_intro q12 q26 3 q13 35 rfl rfl) q15 q20 _ q38 (@Tropic.checked q12 q26 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q39 :)
     have q41 := Tropic.Step.cmp_link _ q31 _ _ (Tropic.Step.cost_ub _ _ q40) q35
     have q42 := Tropic.Mag.weak _ _ _ _ _ _ q29 _ _ (Tropic.spot_intro q12 q26 1 q14 35 rfl rfl) (@coarse G κ C V f w) q41 (@Tropic.Mag.rightMark q12 _ q5 _ (@Tropic.Mag.rootMark q12 _))
     have q43 := Tropic.Mag.plus _ _ _ _ q42 _ (@Tropic.Mag.weak q12 q26 _ q31 q21 _ (Tropic.spot_intro q12 q26 0 q21 35 rfl rfl) _ _ q29 (Tropic.Step.cost_ub _ _ q40) q35 (@Tropic.Mag.twoMark q12 _))
     have q44 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q12 _ 0 _ 35 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q28 _ q43) (@Tropic.checked q12 q26 _ 35 rfl rfl)
     have q45 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q26 3 q13 35 rfl rfl) _ _ (Tropic.spot_intro q12 q26 1 q14 35 rfl rfl) (And.right (QS_cmp 510000000)) q19 q44
     have q46 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 1 _ 35 rfl rfl) _ _ (@Tropic.spot_intro _ _ 3 _ 35 rfl rfl) q15 q20 _ q45 (@Tropic.checked q12 q26 _ 35 rfl rfl)
     have q50 := Tropic.spot_intro q12 q26 9 (Scale.R.val q6) 35 rfl rfl
     have q51 := Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro q12 q26 8 _ 35 rfl rfl) _ _ q50 _ _ (@Tropic.Op.scaleMul q12 _ _ _ 2 1 (@Tropic.Op.flipMul q12 _ _ _ (@Tropic.Op.divRow q12 _ _)) (@Tropic.Op.scaleInv q12 _ 0 1
       (@Tropic.Op.castRow q12 2)))
     have q52 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q12 q26 _ (@Tropic.Lin.radd q12 q26 q24 _ (Tropic.spot_intro q12 q26 7 q24 35 rfl rfl) _ _ (@Tropic.spot_intro q12 q26 8 _ 35 rfl rfl) q23 _
       (@Tropic.spot_intro q12 q26 10 q23 35 rfl rfl) (@Tropic.Op.subRow q12 q23 _))) 2
     have q53 := Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro q12 q26 11 _ 35 rfl rfl) _ _ (Tropic.spot_intro q12 q26 4 q5 35 rfl rfl) _ _ (@Tropic.Op.scaleMul q12 _ q5 _ 2 1 (@Tropic.Op.flipMul q12 q5 _ _ (@Tropic.Op.divRow q12 q5 _))
       (@Tropic.Op.scaleInv q12 _ 0 1 (@Tropic.Op.castRow q12 2)))
     have q54 := Tropic.Lin.rzPlus _ _ _ q52 _ (Tropic.Lin.rzNeg _ _ _ q53)
     have q55 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q12 q26 _ (@Tropic.Lin.radd q12 q26 q25 _ (@Tropic.spot_intro q12 q26 14 q25 35 rfl rfl) q23 _ (@Tropic.spot_intro q12 q26 10 q23 35 rfl rfl) q3 _
       (@Tropic.spot_intro q12 q26 13 q3 35 rfl rfl) (@Tropic.Op.subRow q12 q3 q23))) 2
     have q56 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q26 6 q22 35 rfl rfl) _ _ q50 _ _ (Tropic.spot_intro q12 q26 4 q5 35 rfl rfl) (Tropic.Op.subRow q12 q5 (Scale.R.val q6))
     have q57 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q12 q26 _ (@Tropic.Lin.radd q12 q26 _ _ (@Tropic.spot_intro q12 q26 12 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q12 q26 11 _ 35 rfl rfl) q3 _
       (@Tropic.spot_intro q12 q26 13 q3 35 rfl rfl) (@Tropic.Op.subRow q12 q3 _)) 2) _ (Tropic.Lin.rzPlus _ _ _ q55 _ q56)
     have q58 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q51 _ q54) _ q57
     have q59 := Tropic.spot_intro q12 q26 12 (Tropic.Op.sub q12 q3 (q5 / 2)) 35 rfl rfl
     have q60 := @Iff.mp _ (Tropic.Good q12 true true (Tropic.Op.sub q12 q3 (q5 / 2))) (@Tropic.Op.leSub q12 q3 _) a
     have q61 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q59 q60) 2
     have q62 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q24 _ q58) _ q61
     have q65 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q27)
     have q73 := Tropic.spot_intro q12 q26 15 (Tropic.Op.sub q12 q2 q14) 35 rfl rfl
     have q74 := @Iff.mp (q2 ≤ 1) (Tropic.Good q12 true true (Tropic.Op.sub q12 q2 q14)) (Tropic.Op.leSub q12 q2 q14) (@And.right _ _ (@radius_range G _ _))
     have q89 := fun (q64 : ¬Tropic.Cmp q12 (Scale.v G) q3 q14) => have q66 := (Tropic.Mag.plus _ _ _ _ q65 _ (@Tropic.Mag.ofUnit q12 q26 _ _ (@Tropic.Mag.ofMul q12 q26 _ _ (@Tropic.spot_intro q12 q26 17 _ 35 rfl rfl) q2 _
       (@Tropic.spot_intro q12 q26 16 q2 35 rfl rfl) q3 _ (Tropic.spot_intro q12 q26 13 q3 35 rfl rfl) rfl (@Tropic.Step.cmp_z q12 _ q3 q14 q64))) :); have q69 := (fun (q67 : Tropic.Good q12 false false (gain w)) =>
       Tropic.Step.cmp_z _ _ _ _ q64 (Tropic.Step.prod_left q12 (gain w) q2 q3 rfl q67) :); have q70 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q26 17 (gain w) 35 rfl rfl) _ _ (Tropic.spot_intro q12 q26 1 q14 35 rfl rfl)
       (@mg G κ C V f w) q69 (Tropic.Mag.rootMark q12 (Scale.v G)) :); have q80 := (fun (q77 : Tropic.Good q12 true true q2) => have q78 := (Tropic.Step.sign_zero q12 q2 (@And.left _ _ (@radius_range G _ _)) q77 :);
       have q79 := (Tropic.Step.prod_right q12 (gain w) q2 q3 rfl q78 :); (Tropic.Step.cmp_z _ _ _ _ q64 q79 :) :); have q82 := (fun (q71 : ¬Tropic.Cmp q12 q31 q2 q14) => have q72 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q12 q26 1 q14 35 rfl rfl) q71 :); have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))) q72 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15)))
       (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q73 q74) :); have q76 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q26 _ q2 _ (@Tropic.Lin.radd q12 q26 _ _ (@Tropic.spot_intro q12 q26 15 _ 35 rfl rfl) q14 _
       (Tropic.spot_intro q12 q26 1 q14 35 rfl rfl) q2 _ (Tropic.spot_intro q12 q26 16 q2 35 rfl rfl) (@Tropic.Op.subRow q12 q2 q14))) _ q75 :); (Tropic.Lin.finish q12 q26 true q2 true (Tropic.Pack.spot (Nat.pow 35 16))
       (Tropic.spot_intro q12 q26 16 q2 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))))) q76 0 (@Tropic.checked q12 q26 _ 35 rfl rfl) q80 :) :); have q85 := (fun
       (q83 : Tropic.Good q12 false false q2) => have q84 := (Tropic.Step.prod_right q12 (gain w) q2 q3 rfl q83 :); (Tropic.Step.cmp_z _ _ _ _ q64 q84 :) :); have q86 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q12 q26 16 q2 35 rfl rfl) _ _ (Tropic.spot_intro q12 q26 1 q14 35 rfl rfl) (Classical.byContradiction q82) q85 (Tropic.Mag.twoMark q12 (Scale.v G)) :); have q87 := (Tropic.Mag.plus _ _ _ _ q66 _
       (Tropic.Mag.plus _ _ _ _ q70 _ q86) :); have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q26 1 q14 35 rfl rfl) _ _ (Tropic.spot_intro q12 q26 13 q3 35 rfl rfl) q64 q20 _ q87
       (@Tropic.checked q12 q26 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q88 :)
     have q90 := Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q89)
     have q91 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v G) q14 q25) (@Iff.refl _) q90
     let q93 := Scale.R.val q8
     have q125 := fun (q123 : Tropic.Good q12 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q12 true true q5) (Tropic.Op.ltNot q12 q17 q5) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q12 q5 true q123)
     have q126 := Tropic.spot_intro q12 q26 5 (Tropic.Step.cost q12 q5) 35 rfl rfl
     have q127 := Tropic.Mag.twoMark q12 (Tropic.Mag.join q12 q5 (Scale.v G))
     have q128 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q12 q26 4 q5 35 rfl rfl) _ _ q126 (Tropic.Step.cost_lb q12 q5) q125 q127
     have q129 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q12 q26 _ q5 _ (@Tropic.spot_intro q12 q26 5 _ 35 rfl rfl) (@Tropic.Mag.leftMark q12 _ q5 _ (@Tropic.Mag.rootMark q12 _))) _ q128
     have q130 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q26 _ _ q27) _ q129
     have q133 := fun (q1 : ¬q4 ≤ q8) => have q95 := (fun (q92 : Tropic.Good q12 false false q24) => have q94 := (@Iff.mpr (q23 ≤ q93) (Tropic.Good q12 true true q24) (@Tropic.Op.leSub q12 q23 _) (Tropic.Step.of_zero _ _ true q92) :); (q1
       (Iff.mpr (@RTrop.le G q4 q8) q94) :) :); have q101 := (fun (q98 : q23 = q93) => have q99 := (@Iff.mp (q23 = q93) (Tropic.Good q12 false false q24) (@Tropic.Op.eqSub q12 q23 _) q98 :); have q100 := (@Iff.mpr (q23 ≤ q93)
       (Tropic.Good q12 true true q24) (@Tropic.Op.leSub q12 q23 _) (Tropic.Step.of_zero _ _ true q99) :); (q1 (Iff.mpr (@RTrop.le G q4 q8) q100) :) :); have q102 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q4 q8) (Iff.mpr
       (@Iff.refl _) q101) :); have q104 := (fun (q97 : ¬Tropic.Cmp q12 (Scale.v G) q14 q24) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q23 - q93)) (@Iff.refl _) q102 (@Iff.mpr _ _ (@Iff.refl _) q97) :); have q105 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q12 q26 1 q14 35 rfl rfl) _ _ (Tropic.spot_intro q12 q26 7 q24 35 rfl rfl) (Classical.byContradiction q104) q20 (Tropic.Mag.rootMark q12 (Scale.v G)) :); have q108 := (fun (q63 : Tropic.Promo q12 false q24 q25) =>
       have q96 := (Tropic.Step.cmp_link _ q31 _ _ (Tropic.Step.promo_cmp _ _ _ _ q63) q95 :); have q106 := (Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q12 q26 7 q24 35 rfl rfl) _ _ (Tropic.spot_intro q12 q26 14 q25 35 rfl rfl)
       (Tropic.Step.promo_cmp _ _ _ _ q63) q95 (Tropic.Mag.twoMark q12 (Scale.v G)) :); have q107 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q26 14 q25 35 rfl rfl) _ _ (Tropic.spot_intro q12 q26 1 q14 35 rfl rfl) q91 q96 _
       (Tropic.Mag.plus _ _ _ _ q105 _ q106) (@Tropic.checked q12 q26 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q107 :) :); have q109 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q26 14 q25 35 rfl rfl) q108 :);
       have q110 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 14)) q109 2 :); have q115 := (fun (q113 : Tropic.Good q12 true true q24) => q1 (@Iff.mpr _ _ (@RTrop.le G q4 q8) (@Iff.mpr _ _
       (@Tropic.Op.leSub q12 q23 _) q113)) :); have q117 := (fun (q49 : ¬Tropic.Promo q12 true q24 q22) => have q111 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q26 6 q22 35 rfl rfl) q49 :);
       have q112 := (Tropic.Lin.plus _ _ _ _ _ q110 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))) q111 :); (Tropic.Lin.finish q12 q26 true q24 true (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.spot_intro q12 q26 7 q24 35 rfl rfl)
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 8)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 9)) 1)))
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))))) 2)
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 11)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 4)) 1)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6))
       (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 35 14)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))))) (Tropic.Lin.plus _ _ _ _ _ q62 _ q112) 1 (@Tropic.checked q12 q26 _ 35 rfl rfl) q115 :) :); have q118 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction q117) :); have q120 := (fun (q48 : ¬Tropic.Cmp q12 (Scale.v G) q14 q22) => have q119 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q26 6 q22 35 rfl rfl) _ _
       (Tropic.spot_intro q12 q26 1 q14 35 rfl rfl) q48 (Tropic.Step.cmp_link _ q31 _ _ q118 q95) _ (@Tropic.Mag.plus q12 q26 _ _ q105 _ (@Tropic.Mag.weak q12 q26 _ q31 q24 _ (Tropic.spot_intro q12 q26 7 q24 35 rfl rfl) q22 _
       (Tropic.spot_intro q12 q26 6 q22 35 rfl rfl) q118 q95 (Tropic.Mag.twoMark q12 (Scale.v G)))) (@Tropic.checked q12 q26 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q119 :) :); have q122 := (fun (q47 : Tropic.Cmp q12 (Scale.v G) q5 q14) =>
       @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v G) q14 q22) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q5) q47) (Classical.byContradiction q120) :); have q131 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q12 q26 1 q14 35 rfl rfl) _ _ (Tropic.spot_intro q12 q26 4 q5 35 rfl rfl) q122 q20 _ q130 (@Tropic.checked q12 q26 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q46 q131) :)
     exact Classical.byContradiction q133)
  unfold Small
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin chunks) (instHFiniteHFin height)
   have q3 := @instHFiniteArr _ _ (instHFiniteHFin cols) (@instHFiniteFixedOfFinite _ Bool.instFinite)
   have q4 := @instHFiniteArr _ _ q2 q3
   have q5 := @tape_nonempty Col Row
   have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q7 := ex (zoom w S) (zoom w ∅) (Scale.res G (Q (i + 2)) / 2)
   let q8 := Scale.R.val (q7 / mass w)
   have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q11 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
   let q12 := Q i
   let q13 := Tropic.Step.zero q11
   have q15 := fun (q9 : Tropic.Good q11 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q11 true true q12) (Tropic.Op.ltNot q11 q13 q12) (And.left (Q_large i)) (Tropic.Step.of_zero q11 q12 true q9)
   let q16 := Scale.v (QS i)
   let q17 := Tropic.Step.one q11
   have q18 := Tropic.Step.cmp_link q11 q16 q12 q17 (@And.right _ _ (@QS_cmp i)) q15
   let q19 := Tropic.Step.cost q11 q16
   let q20 := i + 1
   let q21 := Q q20
   let q22 := q8 ^ 2
   let q23 := Scale.R.val (echo w.Z w.r w.S w.n)
   let q24 := w.n * QN q20
   let q25 := Scale.R.val (echo w.Z w.r S q24)
   let q26 := q25 / q23
   let q27 := q26 ^ 2
   let q28 : (Hy ℝ) := hnatCast k
   let q29 : (Hy ℝ) := hnatCast (HFinset.card w.S)
   let q30 := q28 * q29
   let q31 := q25 ^ 2
   let q32 := share S q24
   let q33 := q32 * q31
   let q34 := q23 ^ 2
   let q35 := share w.S w.n
   let q36 := q35 * q34
   let q37 : (Hy ℝ) := hnatCast w.n
   let q38 : (Hy ℝ) := hnatCast (QN q20)
   let q39 := q37 * q38
   let q40 : (Hy ℝ) := hnatCast q24
   let q41 := Q 0
   let q42 := 1 / q41
   let q43 := q40 + q42
   let q44 := q43 ^ 2
   let q45 : (Hy ℝ) := hnatCast (HFinset.card S)
   let q46 := q45 + 1
   let q47 := Tropic.Op.pow q11 q46 1
   let q48 := q46 ^ 3
   let q49 := q44 / q48
   let q50 := q37 + q42
   let q51 := q50 ^ 2
   let q52 := q29 + 1
   let q53 := Tropic.Op.pow q11 q52 1
   let q54 := q52 ^ 3
   let q55 := Tropic.Op.inv q11 q54
   let q56 := q51 / q54
   let q57 := Tropic.Op.inv q11 q41
   have q58 := Tropic.spot_intro q11 ({ base := 129, env := Tropic.fork q11 21 (Tropic.fork q11 10 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q19) fun h => q17) (Tropic.fork q11 2 (fun h => q16) (Tropic.fork q11 3
                                          (fun h => q12) fun h => Tropic.Step.cost q11 q12))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => q21) (Tropic.fork q11 6 (fun h => Scale.R.val q7 / Scale.R.val (mass w)) fun h => q22))
                                          (Tropic.fork q11 8 (fun h => q23) (Tropic.fork q11 9 (fun h => Tropic.Op.inv q11 q23) fun h => q25)))) (Tropic.fork q11 15 (Tropic.fork q11 12 (Tropic.fork q11 11 (fun h => q26) fun h => q27)
                                          (Tropic.fork q11 13 (fun h => q28) (Tropic.fork q11 14 (fun h => q29) fun h => q30))) (Tropic.fork q11 18 (Tropic.fork q11 16 (fun h => q31) (Tropic.fork q11 17 (fun h => q32) fun h => q33))
                                          (Tropic.fork q11 19 (fun h => q34) (Tropic.fork q11 20 (fun h => q35) fun h => q36))))) (Tropic.fork q11 32 (Tropic.fork q11 26 (Tropic.fork q11 23 (Tropic.fork q11 22 (fun h => q37) fun h => q38)
     (Tropic.fork q11 24 (fun h => q39) (Tropic.fork q11 25 (fun h => q43) fun h => q44))) (Tropic.fork q11 29 (Tropic.fork q11 27 (fun h => q46) (Tropic.fork q11 28 (fun h => Tropic.Op.pow q11 q46 2) fun h => q47)) (Tropic.fork q11 30
     (fun h => q48) (Tropic.fork q11 31 (fun h => Tropic.Op.inv q11 q48) fun h => q49)))) (Tropic.fork q11 37 (Tropic.fork q11 34 (Tropic.fork q11 33 (fun h => q50) fun h => q51) (Tropic.fork q11 35 (fun h => q52) (Tropic.fork q11 36
     (fun h => Tropic.Op.pow q11 q52 2) fun h => q53))) (Tropic.fork q11 40 (Tropic.fork q11 38 (fun h => q54) (Tropic.fork q11 39 (fun h => q55) fun h => q56)) (Tropic.fork q11 41 (fun h => q45) (Tropic.fork q11 42 (fun h => q41) fun h =>
     q57))))) }) 4 (Tropic.Step.cost q11 q12) 129 rfl rfl
   let q59 := Tropic.Step.two q11
   let q60 := Tropic.Mag.join q11 q59 q12
   have q61 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q11 q60)
   have q62 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q11 q60)
   have q63 := Tropic.Mag.weak _ _ _ q59 _ _ (@Tropic.spot_intro q11 _ 3 q12 129 rfl rfl) _ _ q58 (Tropic.Step.cost_lb q11 q12) q15 q62
   have q64 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q58 q61) _ q63
   have q65 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 _ _ _ (@Tropic.Mag.ofOne q11 _ _ (@Tropic.spot_intro q11 _ 1 q17 129 rfl rfl))) _ q64
   have q66 := Tropic.spot_intro q11 ({ base := 129, env := Tropic.fork q11 21 (Tropic.fork q11 10 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q19) fun h => q17) (Tropic.fork q11 2 (fun h => q16) (Tropic.fork q11 3
                                          (fun h => q12) fun h => Tropic.Step.cost q11 q12))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => q21) (Tropic.fork q11 6 (fun h => Scale.R.val q7 / Scale.R.val (mass w)) fun h => q22))
                                          (Tropic.fork q11 8 (fun h => q23) (Tropic.fork q11 9 (fun h => Tropic.Op.inv q11 q23) fun h => q25)))) (Tropic.fork q11 15 (Tropic.fork q11 12 (Tropic.fork q11 11 (fun h => q26) fun h => q27)
                                          (Tropic.fork q11 13 (fun h => q28) (Tropic.fork q11 14 (fun h => q29) fun h => q30))) (Tropic.fork q11 18 (Tropic.fork q11 16 (fun h => q31) (Tropic.fork q11 17 (fun h => q32) fun h => q33))
                                          (Tropic.fork q11 19 (fun h => q34) (Tropic.fork q11 20 (fun h => q35) fun h => q36))))) (Tropic.fork q11 32 (Tropic.fork q11 26 (Tropic.fork q11 23 (Tropic.fork q11 22 (fun h => q37) fun h => q38)
     (Tropic.fork q11 24 (fun h => q39) (Tropic.fork q11 25 (fun h => q43) fun h => q44))) (Tropic.fork q11 29 (Tropic.fork q11 27 (fun h => q46) (Tropic.fork q11 28 (fun h => Tropic.Op.pow q11 q46 2) fun h => q47)) (Tropic.fork q11 30
     (fun h => q48) (Tropic.fork q11 31 (fun h => Tropic.Op.inv q11 q48) fun h => q49)))) (Tropic.fork q11 37 (Tropic.fork q11 34 (Tropic.fork q11 33 (fun h => q50) fun h => q51) (Tropic.fork q11 35 (fun h => q52) (Tropic.fork q11 36
     (fun h => Tropic.Op.pow q11 q52 2) fun h => q53))) (Tropic.fork q11 40 (Tropic.fork q11 38 (fun h => q54) (Tropic.fork q11 39 (fun h => q55) fun h => q56)) (Tropic.fork q11 41 (fun h => q45) (Tropic.fork q11 42 (fun h => q41) fun h =>
     q57))))) }) 1 q17 129 rfl rfl
   have q67 := Tropic.spot_intro q11 ({ base := 129, env := Tropic.fork q11 21 (Tropic.fork q11 10 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q19) fun h => q17) (Tropic.fork q11 2 (fun h => q16) (Tropic.fork q11 3
                                          (fun h => q12) fun h => Tropic.Step.cost q11 q12))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => q21) (Tropic.fork q11 6 (fun h => Scale.R.val q7 / Scale.R.val (mass w)) fun h => q22))
                                          (Tropic.fork q11 8 (fun h => q23) (Tropic.fork q11 9 (fun h => Tropic.Op.inv q11 q23) fun h => q25)))) (Tropic.fork q11 15 (Tropic.fork q11 12 (Tropic.fork q11 11 (fun h => q26) fun h => q27)
                                          (Tropic.fork q11 13 (fun h => q28) (Tropic.fork q11 14 (fun h => q29) fun h => q30))) (Tropic.fork q11 18 (Tropic.fork q11 16 (fun h => q31) (Tropic.fork q11 17 (fun h => q32) fun h => q33))
                                          (Tropic.fork q11 19 (fun h => q34) (Tropic.fork q11 20 (fun h => q35) fun h => q36))))) (Tropic.fork q11 32 (Tropic.fork q11 26 (Tropic.fork q11 23 (Tropic.fork q11 22 (fun h => q37) fun h => q38)
     (Tropic.fork q11 24 (fun h => q39) (Tropic.fork q11 25 (fun h => q43) fun h => q44))) (Tropic.fork q11 29 (Tropic.fork q11 27 (fun h => q46) (Tropic.fork q11 28 (fun h => Tropic.Op.pow q11 q46 2) fun h => q47)) (Tropic.fork q11 30
     (fun h => q48) (Tropic.fork q11 31 (fun h => Tropic.Op.inv q11 q48) fun h => q49)))) (Tropic.fork q11 37 (Tropic.fork q11 34 (Tropic.fork q11 33 (fun h => q50) fun h => q51) (Tropic.fork q11 35 (fun h => q52) (Tropic.fork q11 36
     (fun h => Tropic.Op.pow q11 q52 2) fun h => q53))) (Tropic.fork q11 40 (Tropic.fork q11 38 (fun h => q54) (Tropic.fork q11 39 (fun h => q55) fun h => q56)) (Tropic.fork q11 41 (fun h => q45) (Tropic.fork q11 42 (fun h => q41) fun h =>
     q57))))) }) 3 q12 129 rfl rfl
   have q68 := @Iff.mp _ (¬Tropic.Cmp q11 q59 q12 q17) (Iff.refl (¬Grow 2 q12 1)) (And.right (Q_large i))
   have q69 := Tropic.checked q11 ({ base := 129, env := Tropic.fork q11 21 (Tropic.fork q11 10 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q19) fun h => q17) (Tropic.fork q11 2 (fun h => q16) (Tropic.fork q11 3
                                       (fun h => q12) fun h => Tropic.Step.cost q11 q12))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => q21) (Tropic.fork q11 6 (fun h => Scale.R.val q7 / Scale.R.val (mass w)) fun h => q22))
                                       (Tropic.fork q11 8 (fun h => q23) (Tropic.fork q11 9 (fun h => Tropic.Op.inv q11 q23) fun h => q25)))) (Tropic.fork q11 15 (Tropic.fork q11 12 (Tropic.fork q11 11 (fun h => q26) fun h => q27)
                                       (Tropic.fork q11 13 (fun h => q28) (Tropic.fork q11 14 (fun h => q29) fun h => q30))) (Tropic.fork q11 18 (Tropic.fork q11 16 (fun h => q31) (Tropic.fork q11 17 (fun h => q32) fun h => q33))
                                       (Tropic.fork q11 19 (fun h => q34) (Tropic.fork q11 20 (fun h => q35) fun h => q36))))) (Tropic.fork q11 32 (Tropic.fork q11 26 (Tropic.fork q11 23 (Tropic.fork q11 22 (fun h => q37) fun h => q38)
     (Tropic.fork q11 24 (fun h => q39) (Tropic.fork q11 25 (fun h => q43) fun h => q44))) (Tropic.fork q11 29 (Tropic.fork q11 27 (fun h => q46) (Tropic.fork q11 28 (fun h => Tropic.Op.pow q11 q46 2) fun h => q47)) (Tropic.fork q11 30
     (fun h => q48) (Tropic.fork q11 31 (fun h => Tropic.Op.inv q11 q48) fun h => q49)))) (Tropic.fork q11 37 (Tropic.fork q11 34 (Tropic.fork q11 33 (fun h => q50) fun h => q51) (Tropic.fork q11 35 (fun h => q52) (Tropic.fork q11 36
     (fun h => Tropic.Op.pow q11 q52 2) fun h => q53))) (Tropic.fork q11 40 (Tropic.fork q11 38 (fun h => q54) (Tropic.fork q11 39 (fun h => q55) fun h => q56)) (Tropic.fork q11 41 (fun h => q45) (Tropic.fork q11 42 (fun h => q41) fun h =>
     q57))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 129 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 129 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 129 1)) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 129 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 129 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 129 3))))))) 129 rfl rfl
   have q70 := Tropic.Mag.forceOut _ _ _ _ _ _ q66 _ _ q67 q68 q18 _ q65 q69
   have q72 := Decidable.byContradiction (fun (q71 : ¬i < q20) => (by omega : False))
   have q73 := @Iff.mp _ (¬Tropic.Cmp q11 q12 q21 q17) (@Iff.refl _) (Q_gap q72)
   have q79 := fun (q77 : Tropic.Good q11 false false q19) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q77)
   have q85 := fun (q76 : Tropic.Cmp q11 q59 q19 q17) => have q80 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q11 _ 0 q19 129 rfl rfl) _ _ q66 q76 q79 (Tropic.Mag.rootMark q11 q59) :); have q81 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q11 _ q59 _ (@Tropic.Mag.negUnit q11 _ _ (@Tropic.Mag.ofOne q11 _ _ q66))) _ q80 :); have q82 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q11 _ 0 q19 129 rfl rfl) _ q81
     (@Tropic.checked q11 _ _ 129 rfl rfl) :); have q83 := (Tropic.Mag.weak _ _ _ _ _ _ q67 _ _ q66 (@And.right _ _ (@QS_cmp i)) q15 q82 :); have q84 := (Tropic.Mag.forceOut _ _ _ _ _ _ q66 _ _ q67 q68 q18 _ q83
     (@Tropic.checked q11 _ _ 129 rfl rfl) :); (Tropic.Mag.finish _ _ q84 :)
   have q86 := Tropic.spot_intro q11 ({ base := 129, env := Tropic.fork q11 21 (Tropic.fork q11 10 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q19) fun h => q17) (Tropic.fork q11 2 (fun h => q16) (Tropic.fork q11 3
                                          (fun h => q12) fun h => Tropic.Step.cost q11 q12))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => q21) (Tropic.fork q11 6 (fun h => Scale.R.val q7 / Scale.R.val (mass w)) fun h => q22))
                                          (Tropic.fork q11 8 (fun h => q23) (Tropic.fork q11 9 (fun h => Tropic.Op.inv q11 q23) fun h => q25)))) (Tropic.fork q11 15 (Tropic.fork q11 12 (Tropic.fork q11 11 (fun h => q26) fun h => q27)
                                          (Tropic.fork q11 13 (fun h => q28) (Tropic.fork q11 14 (fun h => q29) fun h => q30))) (Tropic.fork q11 18 (Tropic.fork q11 16 (fun h => q31) (Tropic.fork q11 17 (fun h => q32) fun h => q33))
                                          (Tropic.fork q11 19 (fun h => q34) (Tropic.fork q11 20 (fun h => q35) fun h => q36))))) (Tropic.fork q11 32 (Tropic.fork q11 26 (Tropic.fork q11 23 (Tropic.fork q11 22 (fun h => q37) fun h => q38)
     (Tropic.fork q11 24 (fun h => q39) (Tropic.fork q11 25 (fun h => q43) fun h => q44))) (Tropic.fork q11 29 (Tropic.fork q11 27 (fun h => q46) (Tropic.fork q11 28 (fun h => Tropic.Op.pow q11 q46 2) fun h => q47)) (Tropic.fork q11 30
     (fun h => q48) (Tropic.fork q11 31 (fun h => Tropic.Op.inv q11 q48) fun h => q49)))) (Tropic.fork q11 37 (Tropic.fork q11 34 (Tropic.fork q11 33 (fun h => q50) fun h => q51) (Tropic.fork q11 35 (fun h => q52) (Tropic.fork q11 36
     (fun h => Tropic.Op.pow q11 q52 2) fun h => q53))) (Tropic.fork q11 40 (Tropic.fork q11 38 (fun h => q54) (Tropic.fork q11 39 (fun h => q55) fun h => q56)) (Tropic.fork q11 41 (fun h => q45) (Tropic.fork q11 42 (fun h => q41) fun h =>
     q57))))) }) 0 q19 129 rfl rfl
   have q87 := Tropic.spot_intro q11 ({ base := 129, env := Tropic.fork q11 21 (Tropic.fork q11 10 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q19) fun h => q17) (Tropic.fork q11 2 (fun h => q16) (Tropic.fork q11 3
                                          (fun h => q12) fun h => Tropic.Step.cost q11 q12))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => q21) (Tropic.fork q11 6 (fun h => Scale.R.val q7 / Scale.R.val (mass w)) fun h => q22))
                                          (Tropic.fork q11 8 (fun h => q23) (Tropic.fork q11 9 (fun h => Tropic.Op.inv q11 q23) fun h => q25)))) (Tropic.fork q11 15 (Tropic.fork q11 12 (Tropic.fork q11 11 (fun h => q26) fun h => q27)
                                          (Tropic.fork q11 13 (fun h => q28) (Tropic.fork q11 14 (fun h => q29) fun h => q30))) (Tropic.fork q11 18 (Tropic.fork q11 16 (fun h => q31) (Tropic.fork q11 17 (fun h => q32) fun h => q33))
                                          (Tropic.fork q11 19 (fun h => q34) (Tropic.fork q11 20 (fun h => q35) fun h => q36))))) (Tropic.fork q11 32 (Tropic.fork q11 26 (Tropic.fork q11 23 (Tropic.fork q11 22 (fun h => q37) fun h => q38)
     (Tropic.fork q11 24 (fun h => q39) (Tropic.fork q11 25 (fun h => q43) fun h => q44))) (Tropic.fork q11 29 (Tropic.fork q11 27 (fun h => q46) (Tropic.fork q11 28 (fun h => Tropic.Op.pow q11 q46 2) fun h => q47)) (Tropic.fork q11 30
     (fun h => q48) (Tropic.fork q11 31 (fun h => Tropic.Op.inv q11 q48) fun h => q49)))) (Tropic.fork q11 37 (Tropic.fork q11 34 (Tropic.fork q11 33 (fun h => q50) fun h => q51) (Tropic.fork q11 35 (fun h => q52) (Tropic.fork q11 36
     (fun h => Tropic.Op.pow q11 q52 2) fun h => q53))) (Tropic.fork q11 40 (Tropic.fork q11 38 (fun h => q54) (Tropic.fork q11 39 (fun h => q55) fun h => q56)) (Tropic.fork q11 41 (fun h => q45) (Tropic.fork q11 42 (fun h => q41) fun h =>
     q57))))) }) 2 q16 129 rfl rfl
   have q88 := Tropic.Mag.weak _ _ _ q59 _ _ q86 _ _ q87 (Tropic.Step.cost_ub _ _ q85) q79 q62
   have q89 := Tropic.Mag.plus _ _ _ _ q88 _ (@Tropic.Mag.weak q11 _ q60 q12 q16 _ q87 q17 _ q66 (@And.left _ _ (@QS_cmp i)) (@Tropic.Step.cmp_link q11 q59 q19 q16 (Tropic.Step.cost_ub _ _ q85) q79) q61)
   have q90 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 _ q60 _ (@Tropic.Mag.negUnit q11 _ _ (@Tropic.Mag.ofOne q11 _ _ q66))) _ q89
   have q91 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q11 _ 0 q19 129 rfl rfl) _ q90 (@Tropic.checked q11 _ _ 129 rfl rfl)
   have q94 := Tropic.spot_intro q11 ({ base := 129, env := Tropic.fork q11 21 (Tropic.fork q11 10 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q19) fun h => q17) (Tropic.fork q11 2 (fun h => q16) (Tropic.fork q11 3
                                          (fun h => q12) fun h => Tropic.Step.cost q11 q12))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => q21) (Tropic.fork q11 6 (fun h => Scale.R.val q7 / Scale.R.val (mass w)) fun h => q22))
                                          (Tropic.fork q11 8 (fun h => q23) (Tropic.fork q11 9 (fun h => Tropic.Op.inv q11 q23) fun h => q25)))) (Tropic.fork q11 15 (Tropic.fork q11 12 (Tropic.fork q11 11 (fun h => q26) fun h => q27)
                                          (Tropic.fork q11 13 (fun h => q28) (Tropic.fork q11 14 (fun h => q29) fun h => q30))) (Tropic.fork q11 18 (Tropic.fork q11 16 (fun h => q31) (Tropic.fork q11 17 (fun h => q32) fun h => q33))
                                          (Tropic.fork q11 19 (fun h => q34) (Tropic.fork q11 20 (fun h => q35) fun h => q36))))) (Tropic.fork q11 32 (Tropic.fork q11 26 (Tropic.fork q11 23 (Tropic.fork q11 22 (fun h => q37) fun h => q38)
     (Tropic.fork q11 24 (fun h => q39) (Tropic.fork q11 25 (fun h => q43) fun h => q44))) (Tropic.fork q11 29 (Tropic.fork q11 27 (fun h => q46) (Tropic.fork q11 28 (fun h => Tropic.Op.pow q11 q46 2) fun h => q47)) (Tropic.fork q11 30
     (fun h => q48) (Tropic.fork q11 31 (fun h => Tropic.Op.inv q11 q48) fun h => q49)))) (Tropic.fork q11 37 (Tropic.fork q11 34 (Tropic.fork q11 33 (fun h => q50) fun h => q51) (Tropic.fork q11 35 (fun h => q52) (Tropic.fork q11 36
     (fun h => Tropic.Op.pow q11 q52 2) fun h => q53))) (Tropic.fork q11 40 (Tropic.fork q11 38 (fun h => q54) (Tropic.fork q11 39 (fun h => q55) fun h => q56)) (Tropic.fork q11 41 (fun h => q45) (Tropic.fork q11 42 (fun h => q41) fun h =>
     q57))))) }) 6 (Scale.R.val q7 / Scale.R.val (mass w)) 129 rfl rfl
   have q95 := Tropic.spot_intro q11 ({ base := 129, env := Tropic.fork q11 21 (Tropic.fork q11 10 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q19) fun h => q17) (Tropic.fork q11 2 (fun h => q16) (Tropic.fork q11 3
                                          (fun h => q12) fun h => Tropic.Step.cost q11 q12))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => q21) (Tropic.fork q11 6 (fun h => Scale.R.val q7 / Scale.R.val (mass w)) fun h => q22))
                                          (Tropic.fork q11 8 (fun h => q23) (Tropic.fork q11 9 (fun h => Tropic.Op.inv q11 q23) fun h => q25)))) (Tropic.fork q11 15 (Tropic.fork q11 12 (Tropic.fork q11 11 (fun h => q26) fun h => q27)
                                          (Tropic.fork q11 13 (fun h => q28) (Tropic.fork q11 14 (fun h => q29) fun h => q30))) (Tropic.fork q11 18 (Tropic.fork q11 16 (fun h => q31) (Tropic.fork q11 17 (fun h => q32) fun h => q33))
                                          (Tropic.fork q11 19 (fun h => q34) (Tropic.fork q11 20 (fun h => q35) fun h => q36))))) (Tropic.fork q11 32 (Tropic.fork q11 26 (Tropic.fork q11 23 (Tropic.fork q11 22 (fun h => q37) fun h => q38)
     (Tropic.fork q11 24 (fun h => q39) (Tropic.fork q11 25 (fun h => q43) fun h => q44))) (Tropic.fork q11 29 (Tropic.fork q11 27 (fun h => q46) (Tropic.fork q11 28 (fun h => Tropic.Op.pow q11 q46 2) fun h => q47)) (Tropic.fork q11 30
     (fun h => q48) (Tropic.fork q11 31 (fun h => Tropic.Op.inv q11 q48) fun h => q49)))) (Tropic.fork q11 37 (Tropic.fork q11 34 (Tropic.fork q11 33 (fun h => q50) fun h => q51) (Tropic.fork q11 35 (fun h => q52) (Tropic.fork q11 36
     (fun h => Tropic.Op.pow q11 q52 2) fun h => q53))) (Tropic.fork q11 40 (Tropic.fork q11 38 (fun h => q54) (Tropic.fork q11 39 (fun h => q55) fun h => q56)) (Tropic.fork q11 41 (fun h => q45) (Tropic.fork q11 42 (fun h => q41) fun h =>
     q57))))) }) 7 q22 129 rfl rfl
   have q96 := Tropic.Op.powTwo q11 (Scale.R.val q7 / Scale.R.val (mass w))
   have q106 := Tropic.spot_intro q11 ({ base := 129, env := Tropic.fork q11 21 (Tropic.fork q11 10 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q19) fun h => q17) (Tropic.fork q11 2 (fun h => q16) (Tropic.fork q11 3
                                           (fun h => q12) fun h => Tropic.Step.cost q11 q12))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => q21) (Tropic.fork q11 6 (fun h => Scale.R.val q7 / Scale.R.val (mass w)) fun h => q22))
                                           (Tropic.fork q11 8 (fun h => q23) (Tropic.fork q11 9 (fun h => Tropic.Op.inv q11 q23) fun h => q25)))) (Tropic.fork q11 15 (Tropic.fork q11 12 (Tropic.fork q11 11 (fun h => q26) fun h => q27)
                                           (Tropic.fork q11 13 (fun h => q28) (Tropic.fork q11 14 (fun h => q29) fun h => q30))) (Tropic.fork q11 18 (Tropic.fork q11 16 (fun h => q31) (Tropic.fork q11 17 (fun h => q32) fun h => q33))
                                           (Tropic.fork q11 19 (fun h => q34) (Tropic.fork q11 20 (fun h => q35) fun h => q36))))) (Tropic.fork q11 32 (Tropic.fork q11 26 (Tropic.fork q11 23 (Tropic.fork q11 22 (fun h => q37) fun h => q38)
     (Tropic.fork q11 24 (fun h => q39) (Tropic.fork q11 25 (fun h => q43) fun h => q44))) (Tropic.fork q11 29 (Tropic.fork q11 27 (fun h => q46) (Tropic.fork q11 28 (fun h => Tropic.Op.pow q11 q46 2) fun h => q47)) (Tropic.fork q11 30
     (fun h => q48) (Tropic.fork q11 31 (fun h => Tropic.Op.inv q11 q48) fun h => q49)))) (Tropic.fork q11 37 (Tropic.fork q11 34 (Tropic.fork q11 33 (fun h => q50) fun h => q51) (Tropic.fork q11 35 (fun h => q52) (Tropic.fork q11 36
     (fun h => Tropic.Op.pow q11 q52 2) fun h => q53))) (Tropic.fork q11 40 (Tropic.fork q11 38 (fun h => q54) (Tropic.fork q11 39 (fun h => q55) fun h => q56)) (Tropic.fork q11 41 (fun h => q45) (Tropic.fork q11 42 (fun h => q41) fun h =>
     q57))))) }) 8 q23 129 rfl rfl
   have q107 := Tropic.spot_intro q11 ({ base := 129, env := Tropic.fork q11 21 (Tropic.fork q11 10 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q19) fun h => q17) (Tropic.fork q11 2 (fun h => q16) (Tropic.fork q11 3
                                           (fun h => q12) fun h => Tropic.Step.cost q11 q12))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => q21) (Tropic.fork q11 6 (fun h => Scale.R.val q7 / Scale.R.val (mass w)) fun h => q22))
                                           (Tropic.fork q11 8 (fun h => q23) (Tropic.fork q11 9 (fun h => Tropic.Op.inv q11 q23) fun h => q25)))) (Tropic.fork q11 15 (Tropic.fork q11 12 (Tropic.fork q11 11 (fun h => q26) fun h => q27)
                                           (Tropic.fork q11 13 (fun h => q28) (Tropic.fork q11 14 (fun h => q29) fun h => q30))) (Tropic.fork q11 18 (Tropic.fork q11 16 (fun h => q31) (Tropic.fork q11 17 (fun h => q32) fun h => q33))
                                           (Tropic.fork q11 19 (fun h => q34) (Tropic.fork q11 20 (fun h => q35) fun h => q36))))) (Tropic.fork q11 32 (Tropic.fork q11 26 (Tropic.fork q11 23 (Tropic.fork q11 22 (fun h => q37) fun h => q38)
     (Tropic.fork q11 24 (fun h => q39) (Tropic.fork q11 25 (fun h => q43) fun h => q44))) (Tropic.fork q11 29 (Tropic.fork q11 27 (fun h => q46) (Tropic.fork q11 28 (fun h => Tropic.Op.pow q11 q46 2) fun h => q47)) (Tropic.fork q11 30
     (fun h => q48) (Tropic.fork q11 31 (fun h => Tropic.Op.inv q11 q48) fun h => q49)))) (Tropic.fork q11 37 (Tropic.fork q11 34 (Tropic.fork q11 33 (fun h => q50) fun h => q51) (Tropic.fork q11 35 (fun h => q52) (Tropic.fork q11 36
     (fun h => Tropic.Op.pow q11 q52 2) fun h => q53))) (Tropic.fork q11 40 (Tropic.fork q11 38 (fun h => q54) (Tropic.fork q11 39 (fun h => q55) fun h => q56)) (Tropic.fork q11 41 (fun h => q45) (Tropic.fork q11 42 (fun h => q41) fun h =>
     q57))))) }) 9 (Tropic.Op.inv q11 q23) 129 rfl rfl
   have q118 := Tropic.spot_intro q11 ({ base := 129, env := Tropic.fork q11 21 (Tropic.fork q11 10 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q19) fun h => q17) (Tropic.fork q11 2 (fun h => q16) (Tropic.fork q11 3
                                           (fun h => q12) fun h => Tropic.Step.cost q11 q12))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => q21) (Tropic.fork q11 6 (fun h => Scale.R.val q7 / Scale.R.val (mass w)) fun h => q22))
                                           (Tropic.fork q11 8 (fun h => q23) (Tropic.fork q11 9 (fun h => Tropic.Op.inv q11 q23) fun h => q25)))) (Tropic.fork q11 15 (Tropic.fork q11 12 (Tropic.fork q11 11 (fun h => q26) fun h => q27)
                                           (Tropic.fork q11 13 (fun h => q28) (Tropic.fork q11 14 (fun h => q29) fun h => q30))) (Tropic.fork q11 18 (Tropic.fork q11 16 (fun h => q31) (Tropic.fork q11 17 (fun h => q32) fun h => q33))
                                           (Tropic.fork q11 19 (fun h => q34) (Tropic.fork q11 20 (fun h => q35) fun h => q36))))) (Tropic.fork q11 32 (Tropic.fork q11 26 (Tropic.fork q11 23 (Tropic.fork q11 22 (fun h => q37) fun h => q38)
     (Tropic.fork q11 24 (fun h => q39) (Tropic.fork q11 25 (fun h => q43) fun h => q44))) (Tropic.fork q11 29 (Tropic.fork q11 27 (fun h => q46) (Tropic.fork q11 28 (fun h => Tropic.Op.pow q11 q46 2) fun h => q47)) (Tropic.fork q11 30
     (fun h => q48) (Tropic.fork q11 31 (fun h => Tropic.Op.inv q11 q48) fun h => q49)))) (Tropic.fork q11 37 (Tropic.fork q11 34 (Tropic.fork q11 33 (fun h => q50) fun h => q51) (Tropic.fork q11 35 (fun h => q52) (Tropic.fork q11 36
     (fun h => Tropic.Op.pow q11 q52 2) fun h => q53))) (Tropic.fork q11 40 (Tropic.fork q11 38 (fun h => q54) (Tropic.fork q11 39 (fun h => q55) fun h => q56)) (Tropic.fork q11 41 (fun h => q45) (Tropic.fork q11 42 (fun h => q41) fun h =>
     q57))))) }) 11 q26 129 rfl rfl
   have q119 := Tropic.spot_intro q11 ({ base := 129, env := Tropic.fork q11 21 (Tropic.fork q11 10 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q19) fun h => q17) (Tropic.fork q11 2 (fun h => q16) (Tropic.fork q11 3
                                           (fun h => q12) fun h => Tropic.Step.cost q11 q12))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => q21) (Tropic.fork q11 6 (fun h => Scale.R.val q7 / Scale.R.val (mass w)) fun h => q22))
                                           (Tropic.fork q11 8 (fun h => q23) (Tropic.fork q11 9 (fun h => Tropic.Op.inv q11 q23) fun h => q25)))) (Tropic.fork q11 15 (Tropic.fork q11 12 (Tropic.fork q11 11 (fun h => q26) fun h => q27)
                                           (Tropic.fork q11 13 (fun h => q28) (Tropic.fork q11 14 (fun h => q29) fun h => q30))) (Tropic.fork q11 18 (Tropic.fork q11 16 (fun h => q31) (Tropic.fork q11 17 (fun h => q32) fun h => q33))
                                           (Tropic.fork q11 19 (fun h => q34) (Tropic.fork q11 20 (fun h => q35) fun h => q36))))) (Tropic.fork q11 32 (Tropic.fork q11 26 (Tropic.fork q11 23 (Tropic.fork q11 22 (fun h => q37) fun h => q38)
     (Tropic.fork q11 24 (fun h => q39) (Tropic.fork q11 25 (fun h => q43) fun h => q44))) (Tropic.fork q11 29 (Tropic.fork q11 27 (fun h => q46) (Tropic.fork q11 28 (fun h => Tropic.Op.pow q11 q46 2) fun h => q47)) (Tropic.fork q11 30
     (fun h => q48) (Tropic.fork q11 31 (fun h => Tropic.Op.inv q11 q48) fun h => q49)))) (Tropic.fork q11 37 (Tropic.fork q11 34 (Tropic.fork q11 33 (fun h => q50) fun h => q51) (Tropic.fork q11 35 (fun h => q52) (Tropic.fork q11 36
     (fun h => Tropic.Op.pow q11 q52 2) fun h => q53))) (Tropic.fork q11 40 (Tropic.fork q11 38 (fun h => q54) (Tropic.fork q11 39 (fun h => q55) fun h => q56)) (Tropic.fork q11 41 (fun h => q45) (Tropic.fork q11 42 (fun h => q41) fun h =>
     q57))))) }) 12 q27 129 rfl rfl
   have q125 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   have q126 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q125 rfl
   have q127 := Tropic.X.NF.scale q11 q17 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q11))) 0 2 1 0 rfl (Tropic.Op.castRow q11 2) (Tropic.X.NF.one q11) q126
   have q130 := fun (q128 : ¬Tropic.Good q11 true false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q11 2) (Tropic.Step.sign_cover _ _ q128)
   have q131 := Tropic.X.D.good _ _ q17 _ _ _ q127 (Classical.byContradiction q130)
   have q132 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q125 rfl
   have q133 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q131 q132) (Tropic.X.NF.one q11)
   let q134 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q45 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
   have q135 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q45 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))
   have q136 := Tropic.X.NF.add _ q45 q17 q46 _ _ _ (@Eq.refl (Hy ℝ) q46) (Tropic.X.NF.atom q11 q45) (Tropic.X.NF.one q11) q135
   have q137 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q138 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q45 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q139 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11))
   have q140 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q137 q138 q139
   have q142 := Tropic.X.D.good q11 true q17 false q45 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q45 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
     (Tropic.X.NF.atom q11 q45) (Cash.NSARules.nat_nonneg (HFinset.card S))
   have q143 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))
   have q144 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q138 q143
   have q145 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q148 := fun (q124 : ¬Tropic.Promo q11 true q17 q46) => have q141 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q11 q17 true q46 q134 q136 q124) q140 :); have q146 := (Tropic.X.D.doneNeg _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q142 q141 q144) (Tropic.X.NF.one q11) q145 :); (Tropic.Step.cmp_link q11 q16 q12 q17 (@And.right _ _ (@QS_cmp i)) q15 (Tropic.Step.sign_zero _ _ q133 q146) :)
   have q156 := Tropic.spot_intro q11 ({ base := 129, env := Tropic.fork q11 21 (Tropic.fork q11 10 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q19) fun h => q17) (Tropic.fork q11 2 (fun h => q16) (Tropic.fork q11 3
                                           (fun h => q12) fun h => Tropic.Step.cost q11 q12))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => q21) (Tropic.fork q11 6 (fun h => Scale.R.val q7 / Scale.R.val (mass w)) fun h => q22))
                                           (Tropic.fork q11 8 (fun h => q23) (Tropic.fork q11 9 (fun h => Tropic.Op.inv q11 q23) fun h => q25)))) (Tropic.fork q11 15 (Tropic.fork q11 12 (Tropic.fork q11 11 (fun h => q26) fun h => q27)
                                           (Tropic.fork q11 13 (fun h => q28) (Tropic.fork q11 14 (fun h => q29) fun h => q30))) (Tropic.fork q11 18 (Tropic.fork q11 16 (fun h => q31) (Tropic.fork q11 17 (fun h => q32) fun h => q33))
                                           (Tropic.fork q11 19 (fun h => q34) (Tropic.fork q11 20 (fun h => q35) fun h => q36))))) (Tropic.fork q11 32 (Tropic.fork q11 26 (Tropic.fork q11 23 (Tropic.fork q11 22 (fun h => q37) fun h => q38)
     (Tropic.fork q11 24 (fun h => q39) (Tropic.fork q11 25 (fun h => q43) fun h => q44))) (Tropic.fork q11 29 (Tropic.fork q11 27 (fun h => q46) (Tropic.fork q11 28 (fun h => Tropic.Op.pow q11 q46 2) fun h => q47)) (Tropic.fork q11 30
     (fun h => q48) (Tropic.fork q11 31 (fun h => Tropic.Op.inv q11 q48) fun h => q49)))) (Tropic.fork q11 37 (Tropic.fork q11 34 (Tropic.fork q11 33 (fun h => q50) fun h => q51) (Tropic.fork q11 35 (fun h => q52) (Tropic.fork q11 36
     (fun h => Tropic.Op.pow q11 q52 2) fun h => q53))) (Tropic.fork q11 40 (Tropic.fork q11 38 (fun h => q54) (Tropic.fork q11 39 (fun h => q55) fun h => q56)) (Tropic.fork q11 41 (fun h => q45) (Tropic.fork q11 42 (fun h => q41) fun h =>
     q57))))) }) 10 q25 129 rfl rfl
   have q157 := Tropic.spot_intro q11 ({ base := 129, env := Tropic.fork q11 21 (Tropic.fork q11 10 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q19) fun h => q17) (Tropic.fork q11 2 (fun h => q16) (Tropic.fork q11 3
                                           (fun h => q12) fun h => Tropic.Step.cost q11 q12))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => q21) (Tropic.fork q11 6 (fun h => Scale.R.val q7 / Scale.R.val (mass w)) fun h => q22))
                                           (Tropic.fork q11 8 (fun h => q23) (Tropic.fork q11 9 (fun h => Tropic.Op.inv q11 q23) fun h => q25)))) (Tropic.fork q11 15 (Tropic.fork q11 12 (Tropic.fork q11 11 (fun h => q26) fun h => q27)
                                           (Tropic.fork q11 13 (fun h => q28) (Tropic.fork q11 14 (fun h => q29) fun h => q30))) (Tropic.fork q11 18 (Tropic.fork q11 16 (fun h => q31) (Tropic.fork q11 17 (fun h => q32) fun h => q33))
                                           (Tropic.fork q11 19 (fun h => q34) (Tropic.fork q11 20 (fun h => q35) fun h => q36))))) (Tropic.fork q11 32 (Tropic.fork q11 26 (Tropic.fork q11 23 (Tropic.fork q11 22 (fun h => q37) fun h => q38)
     (Tropic.fork q11 24 (fun h => q39) (Tropic.fork q11 25 (fun h => q43) fun h => q44))) (Tropic.fork q11 29 (Tropic.fork q11 27 (fun h => q46) (Tropic.fork q11 28 (fun h => Tropic.Op.pow q11 q46 2) fun h => q47)) (Tropic.fork q11 30
     (fun h => q48) (Tropic.fork q11 31 (fun h => Tropic.Op.inv q11 q48) fun h => q49)))) (Tropic.fork q11 37 (Tropic.fork q11 34 (Tropic.fork q11 33 (fun h => q50) fun h => q51) (Tropic.fork q11 35 (fun h => q52) (Tropic.fork q11 36
     (fun h => Tropic.Op.pow q11 q52 2) fun h => q53))) (Tropic.fork q11 40 (Tropic.fork q11 38 (fun h => q54) (Tropic.fork q11 39 (fun h => q55) fun h => q56)) (Tropic.fork q11 41 (fun h => q45) (Tropic.fork q11 42 (fun h => q41) fun h =>
     q57))))) }) 16 q31 129 rfl rfl
   let q165 := Tropic.Op.sub q11 q37 (hnatCast 0)
   have q166 := Tropic.X.Map.strict q11 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal w.n 0
   let q167 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q37 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))
   have q169 := Tropic.Op.aliasEq q11 (hnatCast 0) q13 Cash.NSARules.nat_zero
   have q170 := @Cash.Proof.mzr (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))
   have q171 := Tropic.X.NF.scale q11 q13 (hnatCast 0) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) 0 1 0 0 rfl q169 rfl q170
   have q172 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) q167
   have q173 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q37 (hnatCast 0)) (Tropic.X.NF.atom q11 q37) q171 q172
   have q176 := fun (q164 : ¬Tropic.Cmp q11 q59 q165 q37) => have q168 := (Tropic.X.D.small q11 false q165 false q37 q167 (Tropic.X.NF.atom q11 q37) q164 :); have q174 := (Tropic.Step.of_zero _ _ true
     (Tropic.X.D.donePos _ _ _ _ q168 q173) :); (@Iff.mp _ (¬Tropic.Good q11 true true q165) q166 (And.left (@fits G κ C V f w)) q174 :)
   have q179 := fun (q177 : Tropic.Good q11 false false q165) => @Iff.mp _ (¬Tropic.Good q11 true true q165) q166 (And.left (@fits G κ C V f w)) (Tropic.Step.of_zero _ _ true q177)
   have q180 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q176) q179
   have q182 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q183 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q38 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   have q184 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q183)
   have q185 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q182 q184
   have q186 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q38 q21) (Tropic.X.NF.atom q11 q38) (Tropic.X.NF.atom q11 q21) q185
   have q187 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q11 q38 q21) (@QN_cast q20))
   have q188 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q183 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q190 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q183 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q191 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
   have q192 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q190 q191
   have q196 := fun (q181 : ¬Tropic.Cmp q11 q59 q21 q38) => have q189 := (Tropic.X.D.small q11 true q21 true q38 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q183) (Tropic.X.NF.atom q11 q38) q181 :);
     have q193 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q189 q188) (Tropic.X.D.good _ _ q21 _ _ _ q186 q187) q192 :); have q194 := (Tropic.X.D.doneNeg _ _ _ _ _ q193 (Tropic.X.NF.atom q11 q21) q182 :);
     (@Iff.mp (0 < q21) (¬Tropic.Good q11 true true q21) (Tropic.Op.ltNot q11 q13 q21) (@And.left _ _ (@Q_large q20)) q194 :)
   have q199 := fun (q197 : Tropic.Good q11 false false q21) => @Iff.mp (0 < q21) (¬Tropic.Good q11 true true q21) (Tropic.Op.ltNot q11 q13 q21) (@And.left _ _ (@Q_large q20)) (Tropic.Step.of_zero q11 q21 true q197)
   have q200 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q196) q199
   have q201 := Tropic.Op.aliasEq q11 q40 q39 (Cash.NSARules.nat_mul w.n (QN q20))
   let q202 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q37 (nat_lit 1) q183)
   have q203 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q11) q183
   have q204 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) q37 _ _ _ 1 q203
   have q205 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q204 rfl
   have q206 := Tropic.X.NF.mul q11 q37 q38 q39 q167 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q183) q202 (@Eq.refl (Hy ℝ) q39) (Tropic.X.NF.atom q11 q37) (Tropic.X.NF.atom q11 q38) q205
   have q207 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q37 (nat_lit 1) q183)
   have q208 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q207 (@Eq.refl Bool true)
   have q209 := Tropic.X.NF.scale q11 q39 q40 q202 q202 0 1 0 0 (@Eq.refl Bool true) q201 q206 q208
   have q210 := Tropic.X.D.good q11 true q39 false q40 q202 q209 (trop_hnatCast q24)
   have q213 := fun (q211 : ¬Tropic.Good q11 true false q57) => @Iff.mp (0 < q41) (¬Tropic.Good q11 true true q41) (Tropic.Op.ltNot q11 q13 q41) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _ (@Tropic.Step.inv_good q11 q41 q57 rfl _ _)
     (@Tropic.Step.sign_cover q11 q57 q211))
   have q214 := Tropic.X.D.good _ _ q39 _ _ _ (Tropic.X.NF.atom q11 q57) (Classical.byContradiction q213)
   let q215 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q57 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   let q216 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q215
   let q217 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q202 q216
   have q218 := Tropic.Op.scaleMul _ _ _ q42 _ _ (Tropic.Op.divRow q11 q17 q41) (Tropic.Op.oneRow q11)
   have q219 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q11) q215
   have q220 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q219 rfl
   have q221 := Tropic.X.NF.scale q11 q57 q42 q216 q216 0 1 0 0 rfl q218 (Tropic.X.NF.atom q11 q57) q220
   have q222 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q202 q216
   have q223 := Tropic.X.NF.add q11 q40 q42 q43 q202 q216 q217 (@Eq.refl (Hy ℝ) q43) q209 q221 q222
   have q224 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q215 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q225 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q37 (nat_lit 1) q183) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q226 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q225 q224 q139
   have q228 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q37 (nat_lit 1) q183))
   have q229 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q224 q228
   have q230 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q37 (nat_lit 1) q183) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q234 := fun (q163 : ¬Tropic.Promo q11 true q39 q43) => have q227 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q11 q39 true q43 q217 q223 q163) q226 :); have q231 := (Tropic.X.D.doneNeg _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q214 q227 q229) q206 q230 :); have q232 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q210 q206) q231 :); (Tropic.Step.prod_nz q11 q37 q38 q39 rfl q180 q200 q232 :)
   have q235 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q234)
   have q236 := Tropic.Step.prod_nz q11 q37 q38 q39 rfl q180 q200
   have q237 := Tropic.Step.prod_nz q11 q43 q43 q44 (Tropic.Op.powTwo q11 q43) (Tropic.Step.cmp_link _ q59 _ _ q235 q236) (Tropic.Step.cmp_link _ q59 _ _ q235 q236)
   have q240 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q148)
   have q241 := Tropic.Op.aliasEq _ _ _ (Tropic.Op.powOne q11 q46)
   have q242 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q125 rfl
   have q243 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q45 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))
   have q244 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q243 rfl
   have q245 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q45 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
   have q246 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q242 q244 q245
   have q247 := Tropic.X.NF.scale q11 q46 q47 q134 q134 0 1 0 0 (@Eq.refl Bool true) q241 q136 q246
   have q249 := fun (q239 : ¬Tropic.Cmp q11 q59 q46 q47) => have q248 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q247 q239) q136 :); (Tropic.Step.cmp_link _ q59 _ _ q240 q18 q248 :)
   have q250 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q249) (Tropic.Step.cmp_link _ q59 _ _ q240 q18)
   have q252 := fun (q238 : Tropic.Good q11 false false (Tropic.Op.inv q11 q48)) => Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.powSplit q11 q46 1 2) q250 (@Tropic.Step.prod_nz q11 q46 q46 _ (@Tropic.Op.powTwo q11 q46)
     (Tropic.Step.cmp_link _ q59 _ _ q240 q18) (Tropic.Step.cmp_link _ q59 _ _ q240 q18)) (@Iff.mp _ _ (@Tropic.Step.inv_good q11 q48 _ rfl _ _) q238)
   have q253 := Tropic.Step.square q11 q43 q44 (Tropic.Op.powTwo q11 q43)
   have q256 := fun (q254 : ¬Tropic.Good q11 true false q46) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q148) (Tropic.Step.sign_cover _ _ q254)
   have q257 := Tropic.X.D.good _ _ q47 _ _ q134 q136 (Classical.byContradiction q256)
   have q258 := Tropic.Step.prod_sign _ _ _ _ (Tropic.Op.powSplit q11 q46 1 2) _ false (Tropic.X.D.donePos _ _ _ _ q257 q247) (@Tropic.Step.square q11 q46 _ (@Tropic.Op.powTwo q11 q46))
   have q259 := Tropic.Step.inv_good q11 q48 (Tropic.Op.inv q11 q48) rfl true false
   have q260 := Tropic.Step.prod_sign q11 q44 (Tropic.Op.inv q11 q48) q49 (Tropic.Op.divRow q11 q44 q48) false false q253 (Iff.mpr q259 q258)
   have q261 := @Cash.Proof.preB _ (Tropic.X.NF.setup q11) q38 _ _ _ 1 1 q125
   have q262 := @Cash.Proof.preB _ (Tropic.X.NF.setup q11) q37 _ _ _ 1 1 q261
   have q263 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q262 (@Eq.refl Bool true)
   have q264 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) q38 _ _ _ 1 q219
   have q265 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) q37 _ _ _ 1 q264
   have q266 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q265 (@Eq.refl Bool true)
   have q267 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q37 (nat_lit 2) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q38
     (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q37 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q11) q38 (nat_lit 1) q215)))
   have q268 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q263 q266 q267
   have q269 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q11) q215
   have q270 := @Cash.Proof.preR _ (Tropic.X.NF.setup q11) q38 _ _ _ 1 q269
   have q271 := @Cash.Proof.preR _ (Tropic.X.NF.setup q11) q37 _ _ _ 1 q270
   have q272 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q271 (@Eq.refl Bool true)
   have q273 := @Cash.Proof.preB _ (Tropic.X.NF.setup q11) q57 _ _ _ 1 1 q125
   have q274 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q273 rfl
   let q275 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q57 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))
   have q276 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q37 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q38
     (nat_lit 1) q215))) q275
   have q277 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q272 q274 q276
   have q278 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q37 (nat_lit 2) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q38
     (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))) q275
   have q279 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q37 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q38 (nat_lit 1) q215)) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q280 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q37 (nat_lit 2)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q38 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))) q275) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q37
     (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q38 (nat_lit 1) q215)))
   have q281 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q278 q279 q280
   have q282 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q268 q277 q281
   have q283 := Tropic.X.NF.mul _ q43 q43 q44 _ _ _ (Tropic.Op.powTwo q11 q43) q223 q223 q282
   have q284 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Tropic.Op.inv q11 q48) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))
   have q285 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) q38 _ _ _ 2 q284
   have q286 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) q37 _ _ _ 2 q285
   have q287 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q286 (@Eq.refl Bool true)
   have q288 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) q57 _ _ _ 2 q284
   have q289 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q288 (@Eq.refl Bool true)
   have q290 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q37 (nat_lit 2) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q38
     (nat_lit 2) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Tropic.Op.inv q11 q48) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q11) q57 (nat_lit 2) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Tropic.Op.inv q11 q48) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))))
   have q291 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q287 q289 q290
   have q292 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) q57 _ _ _ 1 q284
   have q293 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) q38 _ _ _ 1 q292
   have q294 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) q37 _ _ _ 1 q293
   have q295 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q294 (@Eq.refl Bool true)
   have q296 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q37 (nat_lit 2)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q38 (nat_lit 2) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Tropic.Op.inv q11 q48) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))))) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q57 (nat_lit 2) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Tropic.Op.inv q11 q48) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q11)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q37 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q38 (nat_lit 1) (@Cash.Proof.pre
     (Hy ℝ) (Tropic.X.NF.setup q11) q57 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Tropic.Op.inv q11 q48) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))))))
   have q297 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q291 q295 q296
   have q298 := Tropic.X.NF.mul _ q44 _ q49 _ _ _ (Tropic.Op.divRow q11 q44 q48) q283 (@Tropic.X.NF.atom q11 _) q297
   have q299 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q37 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q38 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q11) q57 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Tropic.Op.inv q11 q48) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))))) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q300 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q37 (nat_lit 2) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q38 (nat_lit 2) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11)
     (Tropic.Op.inv q11 q48) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q301 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q57 (nat_lit 2) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Tropic.Op.inv q11 q48) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q11)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q302 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q32 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
   have q303 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q301 q302
   have q304 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q300 q303 q302
   have q305 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q299 q304 q302
   have q306 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q32 q49) (Tropic.X.NF.atom q11 q32) q298 q305
   have q307 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q11 q32 q49) (@share_value S q24))
   have q308 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q32 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q309 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q57 (nat_lit 2) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11)
     (Tropic.Op.inv q11 q48) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))))
   have q310 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q308 q309
   have q311 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q37 (nat_lit 2) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q38
     (nat_lit 2) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Tropic.Op.inv q11 q48) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q11) q57 (nat_lit 2) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Tropic.Op.inv q11 q48) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))))
   have q312 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q310 q311
   have q313 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 2, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q37 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q38
     (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q57 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Tropic.Op.inv q11 q48) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))))) (@Cash.Proof.node
     (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q37 (nat_lit 2) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q38 (nat_lit 2)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Tropic.Op.inv q11 q48) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q11) q57 (nat_lit 2) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Tropic.Op.inv q11 q48) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))))
   have q314 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q312 q313
   have q316 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q32 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q318 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q300 q301 q139
   have q319 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q299 q318 q139
   have q322 := fun (q162 : ¬Tropic.Promo q11 true q49 q32) => have q315 := (Tropic.X.D.lack q11 q49 true q32 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q32 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))) (Tropic.X.NF.atom q11 q32) q162 :); have q317 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q315 q316) (Tropic.X.D.good _ _ q49 _ _ _ q306 q307) q314 :);
     have q320 := (Tropic.Step.sign_zero _ _ q260 (Tropic.X.D.doneNeg _ _ _ _ _ q317 q298 q319) :); (Tropic.Step.prod_nz _ q44 _ _ (Tropic.Op.divRow q11 q44 q48) q237 q252 q320 :)
   have q323 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q322)
   have q324 := Tropic.Step.cmp_link _ q59 _ _ q323 (@Tropic.Step.prod_nz q11 q44 _ q49 (Tropic.Op.divRow q11 q44 q48) q237 q252)
   have q330 := Tropic.spot_intro q11 ({ base := 129, env := Tropic.fork q11 21 (Tropic.fork q11 10 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q19) fun h => q17) (Tropic.fork q11 2 (fun h => q16) (Tropic.fork q11 3
                                           (fun h => q12) fun h => Tropic.Step.cost q11 q12))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => q21) (Tropic.fork q11 6 (fun h => Scale.R.val q7 / Scale.R.val (mass w)) fun h => q22))
                                           (Tropic.fork q11 8 (fun h => q23) (Tropic.fork q11 9 (fun h => Tropic.Op.inv q11 q23) fun h => q25)))) (Tropic.fork q11 15 (Tropic.fork q11 12 (Tropic.fork q11 11 (fun h => q26) fun h => q27)
                                           (Tropic.fork q11 13 (fun h => q28) (Tropic.fork q11 14 (fun h => q29) fun h => q30))) (Tropic.fork q11 18 (Tropic.fork q11 16 (fun h => q31) (Tropic.fork q11 17 (fun h => q32) fun h => q33))
                                           (Tropic.fork q11 19 (fun h => q34) (Tropic.fork q11 20 (fun h => q35) fun h => q36))))) (Tropic.fork q11 32 (Tropic.fork q11 26 (Tropic.fork q11 23 (Tropic.fork q11 22 (fun h => q37) fun h => q38)
     (Tropic.fork q11 24 (fun h => q39) (Tropic.fork q11 25 (fun h => q43) fun h => q44))) (Tropic.fork q11 29 (Tropic.fork q11 27 (fun h => q46) (Tropic.fork q11 28 (fun h => Tropic.Op.pow q11 q46 2) fun h => q47)) (Tropic.fork q11 30
     (fun h => q48) (Tropic.fork q11 31 (fun h => Tropic.Op.inv q11 q48) fun h => q49)))) (Tropic.fork q11 37 (Tropic.fork q11 34 (Tropic.fork q11 33 (fun h => q50) fun h => q51) (Tropic.fork q11 35 (fun h => q52) (Tropic.fork q11 36
     (fun h => Tropic.Op.pow q11 q52 2) fun h => q53))) (Tropic.fork q11 40 (Tropic.fork q11 38 (fun h => q54) (Tropic.fork q11 39 (fun h => q55) fun h => q56)) (Tropic.fork q11 41 (fun h => q45) (Tropic.fork q11 42 (fun h => q41) fun h =>
     q57))))) }) 20 q35 129 rfl rfl
   have q331 := Tropic.spot_intro q11 ({ base := 129, env := Tropic.fork q11 21 (Tropic.fork q11 10 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q19) fun h => q17) (Tropic.fork q11 2 (fun h => q16) (Tropic.fork q11 3
                                           (fun h => q12) fun h => Tropic.Step.cost q11 q12))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => q21) (Tropic.fork q11 6 (fun h => Scale.R.val q7 / Scale.R.val (mass w)) fun h => q22))
                                           (Tropic.fork q11 8 (fun h => q23) (Tropic.fork q11 9 (fun h => Tropic.Op.inv q11 q23) fun h => q25)))) (Tropic.fork q11 15 (Tropic.fork q11 12 (Tropic.fork q11 11 (fun h => q26) fun h => q27)
                                           (Tropic.fork q11 13 (fun h => q28) (Tropic.fork q11 14 (fun h => q29) fun h => q30))) (Tropic.fork q11 18 (Tropic.fork q11 16 (fun h => q31) (Tropic.fork q11 17 (fun h => q32) fun h => q33))
                                           (Tropic.fork q11 19 (fun h => q34) (Tropic.fork q11 20 (fun h => q35) fun h => q36))))) (Tropic.fork q11 32 (Tropic.fork q11 26 (Tropic.fork q11 23 (Tropic.fork q11 22 (fun h => q37) fun h => q38)
     (Tropic.fork q11 24 (fun h => q39) (Tropic.fork q11 25 (fun h => q43) fun h => q44))) (Tropic.fork q11 29 (Tropic.fork q11 27 (fun h => q46) (Tropic.fork q11 28 (fun h => Tropic.Op.pow q11 q46 2) fun h => q47)) (Tropic.fork q11 30
     (fun h => q48) (Tropic.fork q11 31 (fun h => Tropic.Op.inv q11 q48) fun h => q49)))) (Tropic.fork q11 37 (Tropic.fork q11 34 (Tropic.fork q11 33 (fun h => q50) fun h => q51) (Tropic.fork q11 35 (fun h => q52) (Tropic.fork q11 36
     (fun h => Tropic.Op.pow q11 q52 2) fun h => q53))) (Tropic.fork q11 40 (Tropic.fork q11 38 (fun h => q54) (Tropic.fork q11 39 (fun h => q55) fun h => q56)) (Tropic.fork q11 41 (fun h => q45) (Tropic.fork q11 42 (fun h => q41) fun h =>
     q57))))) }) 19 q34 129 rfl rfl
   have q332 := Tropic.spot_intro q11 ({ base := 129, env := Tropic.fork q11 21 (Tropic.fork q11 10 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q19) fun h => q17) (Tropic.fork q11 2 (fun h => q16) (Tropic.fork q11 3
                                           (fun h => q12) fun h => Tropic.Step.cost q11 q12))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => q21) (Tropic.fork q11 6 (fun h => Scale.R.val q7 / Scale.R.val (mass w)) fun h => q22))
                                           (Tropic.fork q11 8 (fun h => q23) (Tropic.fork q11 9 (fun h => Tropic.Op.inv q11 q23) fun h => q25)))) (Tropic.fork q11 15 (Tropic.fork q11 12 (Tropic.fork q11 11 (fun h => q26) fun h => q27)
                                           (Tropic.fork q11 13 (fun h => q28) (Tropic.fork q11 14 (fun h => q29) fun h => q30))) (Tropic.fork q11 18 (Tropic.fork q11 16 (fun h => q31) (Tropic.fork q11 17 (fun h => q32) fun h => q33))
                                           (Tropic.fork q11 19 (fun h => q34) (Tropic.fork q11 20 (fun h => q35) fun h => q36))))) (Tropic.fork q11 32 (Tropic.fork q11 26 (Tropic.fork q11 23 (Tropic.fork q11 22 (fun h => q37) fun h => q38)
     (Tropic.fork q11 24 (fun h => q39) (Tropic.fork q11 25 (fun h => q43) fun h => q44))) (Tropic.fork q11 29 (Tropic.fork q11 27 (fun h => q46) (Tropic.fork q11 28 (fun h => Tropic.Op.pow q11 q46 2) fun h => q47)) (Tropic.fork q11 30
     (fun h => q48) (Tropic.fork q11 31 (fun h => Tropic.Op.inv q11 q48) fun h => q49)))) (Tropic.fork q11 37 (Tropic.fork q11 34 (Tropic.fork q11 33 (fun h => q50) fun h => q51) (Tropic.fork q11 35 (fun h => q52) (Tropic.fork q11 36
     (fun h => Tropic.Op.pow q11 q52 2) fun h => q53))) (Tropic.fork q11 40 (Tropic.fork q11 38 (fun h => q54) (Tropic.fork q11 39 (fun h => q55) fun h => q56)) (Tropic.fork q11 41 (fun h => q45) (Tropic.fork q11 42 (fun h => q41) fun h =>
     q57))))) }) 21 q36 129 rfl rfl
   have q336 := Tropic.spot_intro q11 ({ base := 129, env := Tropic.fork q11 21 (Tropic.fork q11 10 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q19) fun h => q17) (Tropic.fork q11 2 (fun h => q16) (Tropic.fork q11 3
                                           (fun h => q12) fun h => Tropic.Step.cost q11 q12))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => q21) (Tropic.fork q11 6 (fun h => Scale.R.val q7 / Scale.R.val (mass w)) fun h => q22))
                                           (Tropic.fork q11 8 (fun h => q23) (Tropic.fork q11 9 (fun h => Tropic.Op.inv q11 q23) fun h => q25)))) (Tropic.fork q11 15 (Tropic.fork q11 12 (Tropic.fork q11 11 (fun h => q26) fun h => q27)
                                           (Tropic.fork q11 13 (fun h => q28) (Tropic.fork q11 14 (fun h => q29) fun h => q30))) (Tropic.fork q11 18 (Tropic.fork q11 16 (fun h => q31) (Tropic.fork q11 17 (fun h => q32) fun h => q33))
                                           (Tropic.fork q11 19 (fun h => q34) (Tropic.fork q11 20 (fun h => q35) fun h => q36))))) (Tropic.fork q11 32 (Tropic.fork q11 26 (Tropic.fork q11 23 (Tropic.fork q11 22 (fun h => q37) fun h => q38)
     (Tropic.fork q11 24 (fun h => q39) (Tropic.fork q11 25 (fun h => q43) fun h => q44))) (Tropic.fork q11 29 (Tropic.fork q11 27 (fun h => q46) (Tropic.fork q11 28 (fun h => Tropic.Op.pow q11 q46 2) fun h => q47)) (Tropic.fork q11 30
     (fun h => q48) (Tropic.fork q11 31 (fun h => Tropic.Op.inv q11 q48) fun h => q49)))) (Tropic.fork q11 37 (Tropic.fork q11 34 (Tropic.fork q11 33 (fun h => q50) fun h => q51) (Tropic.fork q11 35 (fun h => q52) (Tropic.fork q11 36
     (fun h => Tropic.Op.pow q11 q52 2) fun h => q53))) (Tropic.fork q11 40 (Tropic.fork q11 38 (fun h => q54) (Tropic.fork q11 39 (fun h => q55) fun h => q56)) (Tropic.fork q11 41 (fun h => q45) (Tropic.fork q11 42 (fun h => q41) fun h =>
     q57))))) }) 22 q37 129 rfl rfl
   have q337 := Tropic.spot_intro q11 ({ base := 129, env := Tropic.fork q11 21 (Tropic.fork q11 10 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q19) fun h => q17) (Tropic.fork q11 2 (fun h => q16) (Tropic.fork q11 3
                                           (fun h => q12) fun h => Tropic.Step.cost q11 q12))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => q21) (Tropic.fork q11 6 (fun h => Scale.R.val q7 / Scale.R.val (mass w)) fun h => q22))
                                           (Tropic.fork q11 8 (fun h => q23) (Tropic.fork q11 9 (fun h => Tropic.Op.inv q11 q23) fun h => q25)))) (Tropic.fork q11 15 (Tropic.fork q11 12 (Tropic.fork q11 11 (fun h => q26) fun h => q27)
                                           (Tropic.fork q11 13 (fun h => q28) (Tropic.fork q11 14 (fun h => q29) fun h => q30))) (Tropic.fork q11 18 (Tropic.fork q11 16 (fun h => q31) (Tropic.fork q11 17 (fun h => q32) fun h => q33))
                                           (Tropic.fork q11 19 (fun h => q34) (Tropic.fork q11 20 (fun h => q35) fun h => q36))))) (Tropic.fork q11 32 (Tropic.fork q11 26 (Tropic.fork q11 23 (Tropic.fork q11 22 (fun h => q37) fun h => q38)
     (Tropic.fork q11 24 (fun h => q39) (Tropic.fork q11 25 (fun h => q43) fun h => q44))) (Tropic.fork q11 29 (Tropic.fork q11 27 (fun h => q46) (Tropic.fork q11 28 (fun h => Tropic.Op.pow q11 q46 2) fun h => q47)) (Tropic.fork q11 30
     (fun h => q48) (Tropic.fork q11 31 (fun h => Tropic.Op.inv q11 q48) fun h => q49)))) (Tropic.fork q11 37 (Tropic.fork q11 34 (Tropic.fork q11 33 (fun h => q50) fun h => q51) (Tropic.fork q11 35 (fun h => q52) (Tropic.fork q11 36
     (fun h => Tropic.Op.pow q11 q52 2) fun h => q53))) (Tropic.fork q11 40 (Tropic.fork q11 38 (fun h => q54) (Tropic.fork q11 39 (fun h => q55) fun h => q56)) (Tropic.fork q11 41 (fun h => q45) (Tropic.fork q11 42 (fun h => q41) fun h =>
     q57))))) }) 23 q38 129 rfl rfl
   have q338 := Tropic.spot_intro q11 ({ base := 129, env := Tropic.fork q11 21 (Tropic.fork q11 10 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q19) fun h => q17) (Tropic.fork q11 2 (fun h => q16) (Tropic.fork q11 3
                                           (fun h => q12) fun h => Tropic.Step.cost q11 q12))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => q21) (Tropic.fork q11 6 (fun h => Scale.R.val q7 / Scale.R.val (mass w)) fun h => q22))
                                           (Tropic.fork q11 8 (fun h => q23) (Tropic.fork q11 9 (fun h => Tropic.Op.inv q11 q23) fun h => q25)))) (Tropic.fork q11 15 (Tropic.fork q11 12 (Tropic.fork q11 11 (fun h => q26) fun h => q27)
                                           (Tropic.fork q11 13 (fun h => q28) (Tropic.fork q11 14 (fun h => q29) fun h => q30))) (Tropic.fork q11 18 (Tropic.fork q11 16 (fun h => q31) (Tropic.fork q11 17 (fun h => q32) fun h => q33))
                                           (Tropic.fork q11 19 (fun h => q34) (Tropic.fork q11 20 (fun h => q35) fun h => q36))))) (Tropic.fork q11 32 (Tropic.fork q11 26 (Tropic.fork q11 23 (Tropic.fork q11 22 (fun h => q37) fun h => q38)
     (Tropic.fork q11 24 (fun h => q39) (Tropic.fork q11 25 (fun h => q43) fun h => q44))) (Tropic.fork q11 29 (Tropic.fork q11 27 (fun h => q46) (Tropic.fork q11 28 (fun h => Tropic.Op.pow q11 q46 2) fun h => q47)) (Tropic.fork q11 30
     (fun h => q48) (Tropic.fork q11 31 (fun h => Tropic.Op.inv q11 q48) fun h => q49)))) (Tropic.fork q11 37 (Tropic.fork q11 34 (Tropic.fork q11 33 (fun h => q50) fun h => q51) (Tropic.fork q11 35 (fun h => q52) (Tropic.fork q11 36
     (fun h => Tropic.Op.pow q11 q52 2) fun h => q53))) (Tropic.fork q11 40 (Tropic.fork q11 38 (fun h => q54) (Tropic.fork q11 39 (fun h => q55) fun h => q56)) (Tropic.fork q11 41 (fun h => q45) (Tropic.fork q11 42 (fun h => q41) fun h =>
     q57))))) }) 24 q39 129 rfl rfl
   have q339 := Tropic.Mag.ofMul _ _ _ _ q336 _ _ q337 _ _ q338 (@Eq.refl (Hy ℝ) q39) q236
   have q340 := Tropic.Mag.ofUnit _ _ q60 _ (Tropic.Mag.negUnit _ _ _ q339)
   have q341 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q11 _ q60 q12 q17 _ q66 q21 _ (@Tropic.spot_intro q11 _ 5 q21 129 rfl rfl) q73 q18) _ (Tropic.Mag.times _ _ _ _ q340 2)
   have q342 := Tropic.spot_intro q11 ({ base := 129, env := Tropic.fork q11 21 (Tropic.fork q11 10 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q19) fun h => q17) (Tropic.fork q11 2 (fun h => q16) (Tropic.fork q11 3
                                           (fun h => q12) fun h => Tropic.Step.cost q11 q12))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => q21) (Tropic.fork q11 6 (fun h => Scale.R.val q7 / Scale.R.val (mass w)) fun h => q22))
                                           (Tropic.fork q11 8 (fun h => q23) (Tropic.fork q11 9 (fun h => Tropic.Op.inv q11 q23) fun h => q25)))) (Tropic.fork q11 15 (Tropic.fork q11 12 (Tropic.fork q11 11 (fun h => q26) fun h => q27)
                                           (Tropic.fork q11 13 (fun h => q28) (Tropic.fork q11 14 (fun h => q29) fun h => q30))) (Tropic.fork q11 18 (Tropic.fork q11 16 (fun h => q31) (Tropic.fork q11 17 (fun h => q32) fun h => q33))
                                           (Tropic.fork q11 19 (fun h => q34) (Tropic.fork q11 20 (fun h => q35) fun h => q36))))) (Tropic.fork q11 32 (Tropic.fork q11 26 (Tropic.fork q11 23 (Tropic.fork q11 22 (fun h => q37) fun h => q38)
     (Tropic.fork q11 24 (fun h => q39) (Tropic.fork q11 25 (fun h => q43) fun h => q44))) (Tropic.fork q11 29 (Tropic.fork q11 27 (fun h => q46) (Tropic.fork q11 28 (fun h => Tropic.Op.pow q11 q46 2) fun h => q47)) (Tropic.fork q11 30
     (fun h => q48) (Tropic.fork q11 31 (fun h => Tropic.Op.inv q11 q48) fun h => q49)))) (Tropic.fork q11 37 (Tropic.fork q11 34 (Tropic.fork q11 33 (fun h => q50) fun h => q51) (Tropic.fork q11 35 (fun h => q52) (Tropic.fork q11 36
     (fun h => Tropic.Op.pow q11 q52 2) fun h => q53))) (Tropic.fork q11 40 (Tropic.fork q11 38 (fun h => q54) (Tropic.fork q11 39 (fun h => q55) fun h => q56)) (Tropic.fork q11 41 (fun h => q45) (Tropic.fork q11 42 (fun h => q41) fun h =>
     q57))))) }) 25 q43 129 rfl rfl
   have q343 := Tropic.spot_intro q11 ({ base := 129, env := Tropic.fork q11 21 (Tropic.fork q11 10 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q19) fun h => q17) (Tropic.fork q11 2 (fun h => q16) (Tropic.fork q11 3
                                           (fun h => q12) fun h => Tropic.Step.cost q11 q12))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => q21) (Tropic.fork q11 6 (fun h => Scale.R.val q7 / Scale.R.val (mass w)) fun h => q22))
                                           (Tropic.fork q11 8 (fun h => q23) (Tropic.fork q11 9 (fun h => Tropic.Op.inv q11 q23) fun h => q25)))) (Tropic.fork q11 15 (Tropic.fork q11 12 (Tropic.fork q11 11 (fun h => q26) fun h => q27)
                                           (Tropic.fork q11 13 (fun h => q28) (Tropic.fork q11 14 (fun h => q29) fun h => q30))) (Tropic.fork q11 18 (Tropic.fork q11 16 (fun h => q31) (Tropic.fork q11 17 (fun h => q32) fun h => q33))
                                           (Tropic.fork q11 19 (fun h => q34) (Tropic.fork q11 20 (fun h => q35) fun h => q36))))) (Tropic.fork q11 32 (Tropic.fork q11 26 (Tropic.fork q11 23 (Tropic.fork q11 22 (fun h => q37) fun h => q38)
     (Tropic.fork q11 24 (fun h => q39) (Tropic.fork q11 25 (fun h => q43) fun h => q44))) (Tropic.fork q11 29 (Tropic.fork q11 27 (fun h => q46) (Tropic.fork q11 28 (fun h => Tropic.Op.pow q11 q46 2) fun h => q47)) (Tropic.fork q11 30
     (fun h => q48) (Tropic.fork q11 31 (fun h => Tropic.Op.inv q11 q48) fun h => q49)))) (Tropic.fork q11 37 (Tropic.fork q11 34 (Tropic.fork q11 33 (fun h => q50) fun h => q51) (Tropic.fork q11 35 (fun h => q52) (Tropic.fork q11 36
     (fun h => Tropic.Op.pow q11 q52 2) fun h => q53))) (Tropic.fork q11 40 (Tropic.fork q11 38 (fun h => q54) (Tropic.fork q11 39 (fun h => q55) fun h => q56)) (Tropic.fork q11 41 (fun h => q45) (Tropic.fork q11 42 (fun h => q41) fun h =>
     q57))))) }) 26 q44 129 rfl rfl
   have q344 := Tropic.Mag.ofMul _ _ _ _ q342 _ _ q342 _ _ q343 (Tropic.Op.powTwo q11 q43) q237
   have q345 := Tropic.Mag.ofUnit _ _ q60 _ (Tropic.Mag.negUnit _ _ _ q344)
   have q346 := Tropic.spot_intro q11 ({ base := 129, env := Tropic.fork q11 21 (Tropic.fork q11 10 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q19) fun h => q17) (Tropic.fork q11 2 (fun h => q16) (Tropic.fork q11 3
                                           (fun h => q12) fun h => Tropic.Step.cost q11 q12))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => q21) (Tropic.fork q11 6 (fun h => Scale.R.val q7 / Scale.R.val (mass w)) fun h => q22))
                                           (Tropic.fork q11 8 (fun h => q23) (Tropic.fork q11 9 (fun h => Tropic.Op.inv q11 q23) fun h => q25)))) (Tropic.fork q11 15 (Tropic.fork q11 12 (Tropic.fork q11 11 (fun h => q26) fun h => q27)
                                           (Tropic.fork q11 13 (fun h => q28) (Tropic.fork q11 14 (fun h => q29) fun h => q30))) (Tropic.fork q11 18 (Tropic.fork q11 16 (fun h => q31) (Tropic.fork q11 17 (fun h => q32) fun h => q33))
                                           (Tropic.fork q11 19 (fun h => q34) (Tropic.fork q11 20 (fun h => q35) fun h => q36))))) (Tropic.fork q11 32 (Tropic.fork q11 26 (Tropic.fork q11 23 (Tropic.fork q11 22 (fun h => q37) fun h => q38)
     (Tropic.fork q11 24 (fun h => q39) (Tropic.fork q11 25 (fun h => q43) fun h => q44))) (Tropic.fork q11 29 (Tropic.fork q11 27 (fun h => q46) (Tropic.fork q11 28 (fun h => Tropic.Op.pow q11 q46 2) fun h => q47)) (Tropic.fork q11 30
     (fun h => q48) (Tropic.fork q11 31 (fun h => Tropic.Op.inv q11 q48) fun h => q49)))) (Tropic.fork q11 37 (Tropic.fork q11 34 (Tropic.fork q11 33 (fun h => q50) fun h => q51) (Tropic.fork q11 35 (fun h => q52) (Tropic.fork q11 36
     (fun h => Tropic.Op.pow q11 q52 2) fun h => q53))) (Tropic.fork q11 40 (Tropic.fork q11 38 (fun h => q54) (Tropic.fork q11 39 (fun h => q55) fun h => q56)) (Tropic.fork q11 41 (fun h => q45) (Tropic.fork q11 42 (fun h => q41) fun h =>
     q57))))) }) 27 q46 129 rfl rfl
   have q347 := Tropic.spot_intro q11 ({ base := 129, env := Tropic.fork q11 21 (Tropic.fork q11 10 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q19) fun h => q17) (Tropic.fork q11 2 (fun h => q16) (Tropic.fork q11 3
                                           (fun h => q12) fun h => Tropic.Step.cost q11 q12))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => q21) (Tropic.fork q11 6 (fun h => Scale.R.val q7 / Scale.R.val (mass w)) fun h => q22))
                                           (Tropic.fork q11 8 (fun h => q23) (Tropic.fork q11 9 (fun h => Tropic.Op.inv q11 q23) fun h => q25)))) (Tropic.fork q11 15 (Tropic.fork q11 12 (Tropic.fork q11 11 (fun h => q26) fun h => q27)
                                           (Tropic.fork q11 13 (fun h => q28) (Tropic.fork q11 14 (fun h => q29) fun h => q30))) (Tropic.fork q11 18 (Tropic.fork q11 16 (fun h => q31) (Tropic.fork q11 17 (fun h => q32) fun h => q33))
                                           (Tropic.fork q11 19 (fun h => q34) (Tropic.fork q11 20 (fun h => q35) fun h => q36))))) (Tropic.fork q11 32 (Tropic.fork q11 26 (Tropic.fork q11 23 (Tropic.fork q11 22 (fun h => q37) fun h => q38)
     (Tropic.fork q11 24 (fun h => q39) (Tropic.fork q11 25 (fun h => q43) fun h => q44))) (Tropic.fork q11 29 (Tropic.fork q11 27 (fun h => q46) (Tropic.fork q11 28 (fun h => Tropic.Op.pow q11 q46 2) fun h => q47)) (Tropic.fork q11 30
     (fun h => q48) (Tropic.fork q11 31 (fun h => Tropic.Op.inv q11 q48) fun h => q49)))) (Tropic.fork q11 37 (Tropic.fork q11 34 (Tropic.fork q11 33 (fun h => q50) fun h => q51) (Tropic.fork q11 35 (fun h => q52) (Tropic.fork q11 36
     (fun h => Tropic.Op.pow q11 q52 2) fun h => q53))) (Tropic.fork q11 40 (Tropic.fork q11 38 (fun h => q54) (Tropic.fork q11 39 (fun h => q55) fun h => q56)) (Tropic.fork q11 41 (fun h => q45) (Tropic.fork q11 42 (fun h => q41) fun h =>
     q57))))) }) 28 (Tropic.Op.pow q11 q46 2) 129 rfl rfl
   have q348 := Tropic.Step.prod_nz q11 q46 q46 (Tropic.Op.pow q11 q46 2) (Tropic.Op.powTwo q11 q46) (Tropic.Step.cmp_link _ q59 _ _ q240 q18) (Tropic.Step.cmp_link _ q59 _ _ q240 q18)
   have q349 := Tropic.Mag.ofMul _ _ _ _ q346 _ _ q346 _ _ q347 (Tropic.Op.powTwo q11 q46) q348
   have q350 := Tropic.Mag.plus _ _ _ _ q345 _ (Tropic.Mag.ofUnit _ _ q60 _ q349)
   have q352 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 _ q60 _ (@Tropic.Mag.ofMul q11 _ q47 _ (@Tropic.spot_intro q11 _ 29 q47 129 rfl rfl) _ _ q347 q48 _ (@Tropic.spot_intro q11 _ 30 q48 129 rfl rfl)
     (Tropic.Op.powSplit q11 q46 1 2) (@Tropic.Step.prod_nz q11 q47 _ q48 (Tropic.Op.powSplit q11 q46 1 2) q250 q348))) _ (@Tropic.Mag.ofUnit q11 _ q60 _ (@Tropic.Mag.ofInv q11 _ q48 _ (@Tropic.spot_intro q11 _ 30 q48 129 rfl rfl) _ _
     (@Tropic.spot_intro q11 _ 31 _ 129 rfl rfl) rfl (@Tropic.Step.prod_nz q11 q47 _ q48 (Tropic.Op.powSplit q11 q46 1 2) q250 q348)))
   have q353 := Tropic.Mag.ofUnit _ _ q60 _ (@Tropic.Mag.negUnit q11 _ _ (@Tropic.Mag.ofMul q11 _ q44 _ q343 _ _ (@Tropic.spot_intro q11 _ 31 _ 129 rfl rfl) q49 _ (@Tropic.spot_intro q11 _ 32 q49 129 rfl rfl) (Tropic.Op.divRow q11 q44 q48)
     (@Tropic.Step.prod_nz q11 q44 _ q49 (Tropic.Op.divRow q11 q44 q48) q237 q252)))
   have q355 := Tropic.X.D.good _ _ q37 _ _ _ (Tropic.X.NF.atom q11 q57) (Classical.byContradiction q213)
   let q356 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q167 q216
   have q357 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q167 q216
   have q358 := Tropic.X.NF.add q11 q37 q42 q50 q167 q216 q356 rfl (Tropic.X.NF.atom q11 q37) q221 q357
   have q359 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q37 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q360 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q359 q224 q139
   have q362 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q37 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
   have q363 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q224 q362
   have q364 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q37 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q368 := fun (q354 : ¬Tropic.Promo q11 true q37 q50) => have q361 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q11 q37 true q50 q356 q358 q354) q360 :); have q365 := (Tropic.X.D.doneNeg _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q355 q361 q363) (Tropic.X.NF.atom q11 q37) q364 :); have q366 := (Tropic.Step.sign_zero q11 q37 (Cash.NSARules.nat_nonneg w.n) q365 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q176) q179 q366 :)
   have q369 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q368)
   have q370 := Tropic.Step.prod_nz q11 q50 q50 q51 (Tropic.Op.powTwo q11 q50) (Tropic.Step.cmp_link _ q59 _ _ q369 q180) (Tropic.Step.cmp_link _ q59 _ _ q369 q180)
   have q371 := Tropic.spot_intro q11 ({ base := 129, env := Tropic.fork q11 21 (Tropic.fork q11 10 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q19) fun h => q17) (Tropic.fork q11 2 (fun h => q16) (Tropic.fork q11 3
                                           (fun h => q12) fun h => Tropic.Step.cost q11 q12))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => q21) (Tropic.fork q11 6 (fun h => Scale.R.val q7 / Scale.R.val (mass w)) fun h => q22))
                                           (Tropic.fork q11 8 (fun h => q23) (Tropic.fork q11 9 (fun h => Tropic.Op.inv q11 q23) fun h => q25)))) (Tropic.fork q11 15 (Tropic.fork q11 12 (Tropic.fork q11 11 (fun h => q26) fun h => q27)
                                           (Tropic.fork q11 13 (fun h => q28) (Tropic.fork q11 14 (fun h => q29) fun h => q30))) (Tropic.fork q11 18 (Tropic.fork q11 16 (fun h => q31) (Tropic.fork q11 17 (fun h => q32) fun h => q33))
                                           (Tropic.fork q11 19 (fun h => q34) (Tropic.fork q11 20 (fun h => q35) fun h => q36))))) (Tropic.fork q11 32 (Tropic.fork q11 26 (Tropic.fork q11 23 (Tropic.fork q11 22 (fun h => q37) fun h => q38)
     (Tropic.fork q11 24 (fun h => q39) (Tropic.fork q11 25 (fun h => q43) fun h => q44))) (Tropic.fork q11 29 (Tropic.fork q11 27 (fun h => q46) (Tropic.fork q11 28 (fun h => Tropic.Op.pow q11 q46 2) fun h => q47)) (Tropic.fork q11 30
     (fun h => q48) (Tropic.fork q11 31 (fun h => Tropic.Op.inv q11 q48) fun h => q49)))) (Tropic.fork q11 37 (Tropic.fork q11 34 (Tropic.fork q11 33 (fun h => q50) fun h => q51) (Tropic.fork q11 35 (fun h => q52) (Tropic.fork q11 36
     (fun h => Tropic.Op.pow q11 q52 2) fun h => q53))) (Tropic.fork q11 40 (Tropic.fork q11 38 (fun h => q54) (Tropic.fork q11 39 (fun h => q55) fun h => q56)) (Tropic.fork q11 41 (fun h => q45) (Tropic.fork q11 42 (fun h => q41) fun h =>
     q57))))) }) 33 q50 129 rfl rfl
   have q372 := Tropic.spot_intro q11 ({ base := 129, env := Tropic.fork q11 21 (Tropic.fork q11 10 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q19) fun h => q17) (Tropic.fork q11 2 (fun h => q16) (Tropic.fork q11 3
                                           (fun h => q12) fun h => Tropic.Step.cost q11 q12))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => q21) (Tropic.fork q11 6 (fun h => Scale.R.val q7 / Scale.R.val (mass w)) fun h => q22))
                                           (Tropic.fork q11 8 (fun h => q23) (Tropic.fork q11 9 (fun h => Tropic.Op.inv q11 q23) fun h => q25)))) (Tropic.fork q11 15 (Tropic.fork q11 12 (Tropic.fork q11 11 (fun h => q26) fun h => q27)
                                           (Tropic.fork q11 13 (fun h => q28) (Tropic.fork q11 14 (fun h => q29) fun h => q30))) (Tropic.fork q11 18 (Tropic.fork q11 16 (fun h => q31) (Tropic.fork q11 17 (fun h => q32) fun h => q33))
                                           (Tropic.fork q11 19 (fun h => q34) (Tropic.fork q11 20 (fun h => q35) fun h => q36))))) (Tropic.fork q11 32 (Tropic.fork q11 26 (Tropic.fork q11 23 (Tropic.fork q11 22 (fun h => q37) fun h => q38)
     (Tropic.fork q11 24 (fun h => q39) (Tropic.fork q11 25 (fun h => q43) fun h => q44))) (Tropic.fork q11 29 (Tropic.fork q11 27 (fun h => q46) (Tropic.fork q11 28 (fun h => Tropic.Op.pow q11 q46 2) fun h => q47)) (Tropic.fork q11 30
     (fun h => q48) (Tropic.fork q11 31 (fun h => Tropic.Op.inv q11 q48) fun h => q49)))) (Tropic.fork q11 37 (Tropic.fork q11 34 (Tropic.fork q11 33 (fun h => q50) fun h => q51) (Tropic.fork q11 35 (fun h => q52) (Tropic.fork q11 36
     (fun h => Tropic.Op.pow q11 q52 2) fun h => q53))) (Tropic.fork q11 40 (Tropic.fork q11 38 (fun h => q54) (Tropic.fork q11 39 (fun h => q55) fun h => q56)) (Tropic.fork q11 41 (fun h => q45) (Tropic.fork q11 42 (fun h => q41) fun h =>
     q57))))) }) 34 q51 129 rfl rfl
   have q373 := Tropic.Mag.ofMul _ _ _ _ q371 _ _ q371 _ _ q372 (Tropic.Op.powTwo q11 q50) q370
   have q374 := Tropic.Mag.plus _ _ _ _ q353 _ (Tropic.Mag.ofUnit _ _ q60 _ q373)
   let q376 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q29 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   let q377 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q376
   let q378 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) q377
   have q379 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q11) q377 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))
   have q380 := Tropic.X.NF.add _ q29 q17 q52 _ _ _ rfl (Tropic.X.NF.atom q11 q29) (Tropic.X.NF.one q11) q379
   have q381 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q376 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q382 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q137 q381 q139
   have q384 := Tropic.X.D.good q11 true q17 false q29 q377 (Tropic.X.NF.atom q11 q29) (Cash.NSARules.nat_nonneg (HFinset.card w.S))
   have q385 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q381 q143
   have q388 := fun (q375 : ¬Tropic.Promo q11 true q17 q52) => have q383 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q11 q17 true q52 q378 q380 q375) q382 :); have q386 := (Tropic.X.D.doneNeg _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q384 q383 q385) (Tropic.X.NF.one q11) q145 :); (Tropic.Step.cmp_link q11 q16 q12 q17 (@And.right _ _ (@QS_cmp i)) q15 (Tropic.Step.sign_zero _ _ q133 q386) :)
   have q389 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q388)
   have q390 := Tropic.Step.prod_nz q11 q52 q52 (Tropic.Op.pow q11 q52 2) (Tropic.Op.powTwo q11 q52) (Tropic.Step.cmp_link _ q59 _ _ q389 q18) (Tropic.Step.cmp_link _ q59 _ _ q389 q18)
   have q391 := Tropic.spot_intro q11 ({ base := 129, env := Tropic.fork q11 21 (Tropic.fork q11 10 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q19) fun h => q17) (Tropic.fork q11 2 (fun h => q16) (Tropic.fork q11 3
                                           (fun h => q12) fun h => Tropic.Step.cost q11 q12))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => q21) (Tropic.fork q11 6 (fun h => Scale.R.val q7 / Scale.R.val (mass w)) fun h => q22))
                                           (Tropic.fork q11 8 (fun h => q23) (Tropic.fork q11 9 (fun h => Tropic.Op.inv q11 q23) fun h => q25)))) (Tropic.fork q11 15 (Tropic.fork q11 12 (Tropic.fork q11 11 (fun h => q26) fun h => q27)
                                           (Tropic.fork q11 13 (fun h => q28) (Tropic.fork q11 14 (fun h => q29) fun h => q30))) (Tropic.fork q11 18 (Tropic.fork q11 16 (fun h => q31) (Tropic.fork q11 17 (fun h => q32) fun h => q33))
                                           (Tropic.fork q11 19 (fun h => q34) (Tropic.fork q11 20 (fun h => q35) fun h => q36))))) (Tropic.fork q11 32 (Tropic.fork q11 26 (Tropic.fork q11 23 (Tropic.fork q11 22 (fun h => q37) fun h => q38)
     (Tropic.fork q11 24 (fun h => q39) (Tropic.fork q11 25 (fun h => q43) fun h => q44))) (Tropic.fork q11 29 (Tropic.fork q11 27 (fun h => q46) (Tropic.fork q11 28 (fun h => Tropic.Op.pow q11 q46 2) fun h => q47)) (Tropic.fork q11 30
     (fun h => q48) (Tropic.fork q11 31 (fun h => Tropic.Op.inv q11 q48) fun h => q49)))) (Tropic.fork q11 37 (Tropic.fork q11 34 (Tropic.fork q11 33 (fun h => q50) fun h => q51) (Tropic.fork q11 35 (fun h => q52) (Tropic.fork q11 36
     (fun h => Tropic.Op.pow q11 q52 2) fun h => q53))) (Tropic.fork q11 40 (Tropic.fork q11 38 (fun h => q54) (Tropic.fork q11 39 (fun h => q55) fun h => q56)) (Tropic.fork q11 41 (fun h => q45) (Tropic.fork q11 42 (fun h => q41) fun h =>
     q57))))) }) 35 q52 129 rfl rfl
   have q392 := Tropic.spot_intro q11 ({ base := 129, env := Tropic.fork q11 21 (Tropic.fork q11 10 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q19) fun h => q17) (Tropic.fork q11 2 (fun h => q16) (Tropic.fork q11 3
                                           (fun h => q12) fun h => Tropic.Step.cost q11 q12))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => q21) (Tropic.fork q11 6 (fun h => Scale.R.val q7 / Scale.R.val (mass w)) fun h => q22))
                                           (Tropic.fork q11 8 (fun h => q23) (Tropic.fork q11 9 (fun h => Tropic.Op.inv q11 q23) fun h => q25)))) (Tropic.fork q11 15 (Tropic.fork q11 12 (Tropic.fork q11 11 (fun h => q26) fun h => q27)
                                           (Tropic.fork q11 13 (fun h => q28) (Tropic.fork q11 14 (fun h => q29) fun h => q30))) (Tropic.fork q11 18 (Tropic.fork q11 16 (fun h => q31) (Tropic.fork q11 17 (fun h => q32) fun h => q33))
                                           (Tropic.fork q11 19 (fun h => q34) (Tropic.fork q11 20 (fun h => q35) fun h => q36))))) (Tropic.fork q11 32 (Tropic.fork q11 26 (Tropic.fork q11 23 (Tropic.fork q11 22 (fun h => q37) fun h => q38)
     (Tropic.fork q11 24 (fun h => q39) (Tropic.fork q11 25 (fun h => q43) fun h => q44))) (Tropic.fork q11 29 (Tropic.fork q11 27 (fun h => q46) (Tropic.fork q11 28 (fun h => Tropic.Op.pow q11 q46 2) fun h => q47)) (Tropic.fork q11 30
     (fun h => q48) (Tropic.fork q11 31 (fun h => Tropic.Op.inv q11 q48) fun h => q49)))) (Tropic.fork q11 37 (Tropic.fork q11 34 (Tropic.fork q11 33 (fun h => q50) fun h => q51) (Tropic.fork q11 35 (fun h => q52) (Tropic.fork q11 36
     (fun h => Tropic.Op.pow q11 q52 2) fun h => q53))) (Tropic.fork q11 40 (Tropic.fork q11 38 (fun h => q54) (Tropic.fork q11 39 (fun h => q55) fun h => q56)) (Tropic.fork q11 41 (fun h => q45) (Tropic.fork q11 42 (fun h => q41) fun h =>
     q57))))) }) 36 (Tropic.Op.pow q11 q52 2) 129 rfl rfl
   have q393 := Tropic.Mag.ofMul _ _ _ _ q391 _ _ q391 _ _ q392 (Tropic.Op.powTwo q11 q52) q390
   have q394 := Tropic.Mag.ofUnit _ _ q60 _ (Tropic.Mag.negUnit _ _ _ q393)
   have q396 := Tropic.Op.aliasEq _ _ _ (Tropic.Op.powOne q11 q52)
   have q397 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q11) q376
   have q398 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q397 rfl
   have q399 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) q377
   have q400 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q242 q398 q399
   have q401 := Tropic.X.NF.scale q11 q52 q53 q378 q378 0 1 0 0 rfl q396 q380 q400
   have q403 := fun (q395 : ¬Tropic.Cmp q11 q59 q52 q53) => have q402 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q401 q395) q380 :); (Tropic.Step.cmp_link _ q59 _ _ q389 q18 q402 :)
   have q404 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q403) (Tropic.Step.cmp_link _ q59 _ _ q389 q18)
   have q405 := Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.powSplit q11 q52 1 2) q404 q390
   have q406 := Tropic.Mag.ofMul _ _ _ _ (@Tropic.spot_intro q11 _ 37 q53 129 rfl rfl) _ _ q392 _ _ (@Tropic.spot_intro q11 _ 38 q54 129 rfl rfl) (Tropic.Op.powSplit q11 q52 1 2) q405
   have q407 := Tropic.Mag.ofUnit _ _ q60 _ (Tropic.Mag.negUnit _ _ _ q406)
   have q408 := Tropic.spot_intro q11 ({ base := 129, env := Tropic.fork q11 21 (Tropic.fork q11 10 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q19) fun h => q17) (Tropic.fork q11 2 (fun h => q16) (Tropic.fork q11 3
                                           (fun h => q12) fun h => Tropic.Step.cost q11 q12))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => q21) (Tropic.fork q11 6 (fun h => Scale.R.val q7 / Scale.R.val (mass w)) fun h => q22))
                                           (Tropic.fork q11 8 (fun h => q23) (Tropic.fork q11 9 (fun h => Tropic.Op.inv q11 q23) fun h => q25)))) (Tropic.fork q11 15 (Tropic.fork q11 12 (Tropic.fork q11 11 (fun h => q26) fun h => q27)
                                           (Tropic.fork q11 13 (fun h => q28) (Tropic.fork q11 14 (fun h => q29) fun h => q30))) (Tropic.fork q11 18 (Tropic.fork q11 16 (fun h => q31) (Tropic.fork q11 17 (fun h => q32) fun h => q33))
                                           (Tropic.fork q11 19 (fun h => q34) (Tropic.fork q11 20 (fun h => q35) fun h => q36))))) (Tropic.fork q11 32 (Tropic.fork q11 26 (Tropic.fork q11 23 (Tropic.fork q11 22 (fun h => q37) fun h => q38)
     (Tropic.fork q11 24 (fun h => q39) (Tropic.fork q11 25 (fun h => q43) fun h => q44))) (Tropic.fork q11 29 (Tropic.fork q11 27 (fun h => q46) (Tropic.fork q11 28 (fun h => Tropic.Op.pow q11 q46 2) fun h => q47)) (Tropic.fork q11 30
     (fun h => q48) (Tropic.fork q11 31 (fun h => Tropic.Op.inv q11 q48) fun h => q49)))) (Tropic.fork q11 37 (Tropic.fork q11 34 (Tropic.fork q11 33 (fun h => q50) fun h => q51) (Tropic.fork q11 35 (fun h => q52) (Tropic.fork q11 36
     (fun h => Tropic.Op.pow q11 q52 2) fun h => q53))) (Tropic.fork q11 40 (Tropic.fork q11 38 (fun h => q54) (Tropic.fork q11 39 (fun h => q55) fun h => q56)) (Tropic.fork q11 41 (fun h => q45) (Tropic.fork q11 42 (fun h => q41) fun h =>
     q57))))) }) 38 q54 129 rfl rfl
   have q409 := Tropic.spot_intro q11 ({ base := 129, env := Tropic.fork q11 21 (Tropic.fork q11 10 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q19) fun h => q17) (Tropic.fork q11 2 (fun h => q16) (Tropic.fork q11 3
                                           (fun h => q12) fun h => Tropic.Step.cost q11 q12))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => q21) (Tropic.fork q11 6 (fun h => Scale.R.val q7 / Scale.R.val (mass w)) fun h => q22))
                                           (Tropic.fork q11 8 (fun h => q23) (Tropic.fork q11 9 (fun h => Tropic.Op.inv q11 q23) fun h => q25)))) (Tropic.fork q11 15 (Tropic.fork q11 12 (Tropic.fork q11 11 (fun h => q26) fun h => q27)
                                           (Tropic.fork q11 13 (fun h => q28) (Tropic.fork q11 14 (fun h => q29) fun h => q30))) (Tropic.fork q11 18 (Tropic.fork q11 16 (fun h => q31) (Tropic.fork q11 17 (fun h => q32) fun h => q33))
                                           (Tropic.fork q11 19 (fun h => q34) (Tropic.fork q11 20 (fun h => q35) fun h => q36))))) (Tropic.fork q11 32 (Tropic.fork q11 26 (Tropic.fork q11 23 (Tropic.fork q11 22 (fun h => q37) fun h => q38)
     (Tropic.fork q11 24 (fun h => q39) (Tropic.fork q11 25 (fun h => q43) fun h => q44))) (Tropic.fork q11 29 (Tropic.fork q11 27 (fun h => q46) (Tropic.fork q11 28 (fun h => Tropic.Op.pow q11 q46 2) fun h => q47)) (Tropic.fork q11 30
     (fun h => q48) (Tropic.fork q11 31 (fun h => Tropic.Op.inv q11 q48) fun h => q49)))) (Tropic.fork q11 37 (Tropic.fork q11 34 (Tropic.fork q11 33 (fun h => q50) fun h => q51) (Tropic.fork q11 35 (fun h => q52) (Tropic.fork q11 36
     (fun h => Tropic.Op.pow q11 q52 2) fun h => q53))) (Tropic.fork q11 40 (Tropic.fork q11 38 (fun h => q54) (Tropic.fork q11 39 (fun h => q55) fun h => q56)) (Tropic.fork q11 41 (fun h => q45) (Tropic.fork q11 42 (fun h => q41) fun h =>
     q57))))) }) 39 q55 129 rfl rfl
   have q410 := Tropic.Mag.ofInv _ _ _ _ q408 _ _ q409 (@Eq.refl (Hy ℝ) q55) q405
   have q411 := Tropic.Mag.ofUnit _ _ q60 _ (Tropic.Mag.negUnit _ _ _ q410)
   have q414 := fun (q412 : Tropic.Good q11 false false q55) => Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.powSplit q11 q52 1 2) q404 q390 (@Iff.mp _ _ (@Tropic.Step.inv_good q11 q54 q55 (@Eq.refl (Hy ℝ) q55) _ _) q412)
   have q415 := Tropic.Step.prod_nz _ q51 _ q56 (Tropic.Op.divRow q11 q51 q54) q370 q414
   have q416 := Tropic.Mag.ofMul _ _ _ _ q372 _ _ q409 _ _ (@Tropic.spot_intro q11 _ 40 q56 129 rfl rfl) (Tropic.Op.divRow q11 q51 q54) q415
   have q417 := Tropic.Mag.plus _ _ _ _ q411 _ (Tropic.Mag.ofUnit _ _ q60 _ q416)
   have q418 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q394 _ q407) _ q417
   have q419 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q352 _ q374) _ q418
   have q423 := fun (q420 : ¬Tropic.Cmp q11 q59 q47 q46) => have q421 := (Tropic.X.D.small q11 false q47 false q46 q134 q136 q420 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q249) (Tropic.Step.cmp_link _ q59 _ _ q240 q18) (Tropic.X.D.donePos _ _ _ _ q421 q247) :)
   have q424 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q11 _ 29 q47 129 rfl rfl) _ _ q346 (Classical.byContradiction q423) q250 q62
   have q425 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q11 _ q60 _ (@Tropic.Mag.weak q11 _ q60 q59 q17 _ q66 q52 _ q391 q389 q18 q62) 3) _ q424
   have q426 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q11 _ q60 q59 q52 _ q391 q53 _ (@Tropic.spot_intro q11 _ 37 q53 129 rfl rfl) (Classical.byContradiction q403) (Tropic.Step.cmp_link _ q59 _ _ q389 q18) q62) _
     (@Tropic.Mag.times q11 _ q60 _ (@Tropic.Mag.weak q11 _ q60 q59 q21 _ (@Tropic.spot_intro q11 _ 5 q21 129 rfl rfl) q38 _ q337 (Classical.byContradiction q196) q199 q62) 2)
   have q428 := @Cash.Proof.preB _ (Tropic.X.NF.setup q11) q37 _ _ _ 1 1 q125
   have q429 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q428 rfl
   have q430 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) q37 _ _ _ 1 q219
   have q431 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q430 rfl
   have q432 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q37 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q37 (nat_lit 1) q215))
   have q433 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q429 q431 q432
   have q434 := @Cash.Proof.preR _ (Tropic.X.NF.setup q11) q37 _ _ _ 1 q269
   have q435 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q434 rfl
   have q436 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q37 (nat_lit 1) q215)) q275
   have q437 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q435 q274 q436
   have q438 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q37 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q11)))) q275
   have q439 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q37 (nat_lit 1) q215) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q440 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q37 (nat_lit 2)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))) q275) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q37 (nat_lit 1) q215))
   have q441 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q438 q439 q440
   have q442 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q433 q437 q441
   have q443 := Tropic.X.NF.mul _ q50 q50 q51 _ _ _ (Tropic.Op.powTwo q11 q50) q358 q358 q442
   let q444 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q55 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   have q445 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q11) q444
   have q446 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) q37 _ _ _ 2 q445
   have q447 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q446 (@Eq.refl Bool true)
   have q448 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) q57 _ _ _ 2 q445
   have q449 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q448 rfl
   have q450 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q37 (nat_lit 2) q444)) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q57 (nat_lit 2) q444))
   have q451 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q447 q449 q450
   have q452 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) q57 _ _ _ 1 q445
   have q453 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) q37 _ _ _ 1 q452
   have q454 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q453 (@Eq.refl Bool true)
   have q455 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q57
     (nat_lit 2) q444)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q37 (nat_lit 2) q444))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨2, 0, 0⟩) (@Cash.Proof.pre
     (Hy ℝ) (Tropic.X.NF.setup q11) q37 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q57 (nat_lit 1) q444)))
   have q456 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q451 q454 q455
   have q457 := Tropic.X.NF.mul _ q51 _ q56 _ _ _ (Tropic.Op.divRow q11 q51 q54) q443 (Tropic.X.NF.atom q11 q55) q456
   have q459 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q57 (nat_lit 2) q444) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q460 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q37 (nat_lit 2) q444) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q461 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q459 q460 q139
   have q462 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q37 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q57 (nat_lit 1) q444)) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q463 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q461 q462 q139
   have q464 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q57 (nat_lit 2) q444) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q465 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q37 (nat_lit 2) q444) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q466 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q35 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
   have q467 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q465 q466
   have q468 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q464 q467 q466
   have q469 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q37 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q57 (nat_lit 1) q444)) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q470 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q35 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
   have q471 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q468 q469 q470
   have q472 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q35 q56) (Tropic.X.NF.atom q11 q35) q457 q471
   have q473 := Tropic.X.D.good _ false q35 true _ _ q472 (@Iff.mp _ _ (@Tropic.Op.eqSub q11 q35 q56) (@share_value _ _))
   have q474 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q35 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q475 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q465 q474 q139
   have q476 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q464 q475 q139
   have q477 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q476 q469 q139
   have q478 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q35 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
   have q479 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q465 q478
   have q480 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q464 q479 q478
   have q481 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q35 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
   have q482 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q480 q469 q481
   have q484 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q35 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q497 := fun (q493 : Tropic.Good q11 false false q41) => have q494 := (Iff.mpr (Tropic.Step.inv_good q11 q41 q57 rfl false false) q493 :); have q495 := (Iff.mp (Tropic.Step.inv_good q11 q41 q57 rfl true true)
     (Tropic.Step.of_zero _ _ true q494) :); (@Iff.mp (0 < q41) (¬Tropic.Good q11 true true q41) (Tropic.Op.ltNot q11 q13 q41) (@And.left _ _ (@Q_large _)) q495 :)
   have q498 := Tropic.spot_intro q11 ({ base := 129, env := Tropic.fork q11 21 (Tropic.fork q11 10 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q19) fun h => q17) (Tropic.fork q11 2 (fun h => q16) (Tropic.fork q11 3
                                           (fun h => q12) fun h => Tropic.Step.cost q11 q12))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => q21) (Tropic.fork q11 6 (fun h => Scale.R.val q7 / Scale.R.val (mass w)) fun h => q22))
                                           (Tropic.fork q11 8 (fun h => q23) (Tropic.fork q11 9 (fun h => Tropic.Op.inv q11 q23) fun h => q25)))) (Tropic.fork q11 15 (Tropic.fork q11 12 (Tropic.fork q11 11 (fun h => q26) fun h => q27)
                                           (Tropic.fork q11 13 (fun h => q28) (Tropic.fork q11 14 (fun h => q29) fun h => q30))) (Tropic.fork q11 18 (Tropic.fork q11 16 (fun h => q31) (Tropic.fork q11 17 (fun h => q32) fun h => q33))
                                           (Tropic.fork q11 19 (fun h => q34) (Tropic.fork q11 20 (fun h => q35) fun h => q36))))) (Tropic.fork q11 32 (Tropic.fork q11 26 (Tropic.fork q11 23 (Tropic.fork q11 22 (fun h => q37) fun h => q38)
     (Tropic.fork q11 24 (fun h => q39) (Tropic.fork q11 25 (fun h => q43) fun h => q44))) (Tropic.fork q11 29 (Tropic.fork q11 27 (fun h => q46) (Tropic.fork q11 28 (fun h => Tropic.Op.pow q11 q46 2) fun h => q47)) (Tropic.fork q11 30
     (fun h => q48) (Tropic.fork q11 31 (fun h => Tropic.Op.inv q11 q48) fun h => q49)))) (Tropic.fork q11 37 (Tropic.fork q11 34 (Tropic.fork q11 33 (fun h => q50) fun h => q51) (Tropic.fork q11 35 (fun h => q52) (Tropic.fork q11 36
     (fun h => Tropic.Op.pow q11 q52 2) fun h => q53))) (Tropic.fork q11 40 (Tropic.fork q11 38 (fun h => q54) (Tropic.fork q11 39 (fun h => q55) fun h => q56)) (Tropic.fork q11 41 (fun h => q45) (Tropic.fork q11 42 (fun h => q41) fun h =>
     q57))))) }) 42 q41 129 rfl rfl
   have q499 := Tropic.spot_intro q11 ({ base := 129, env := Tropic.fork q11 21 (Tropic.fork q11 10 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q19) fun h => q17) (Tropic.fork q11 2 (fun h => q16) (Tropic.fork q11 3
                                           (fun h => q12) fun h => Tropic.Step.cost q11 q12))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => q21) (Tropic.fork q11 6 (fun h => Scale.R.val q7 / Scale.R.val (mass w)) fun h => q22))
                                           (Tropic.fork q11 8 (fun h => q23) (Tropic.fork q11 9 (fun h => Tropic.Op.inv q11 q23) fun h => q25)))) (Tropic.fork q11 15 (Tropic.fork q11 12 (Tropic.fork q11 11 (fun h => q26) fun h => q27)
                                           (Tropic.fork q11 13 (fun h => q28) (Tropic.fork q11 14 (fun h => q29) fun h => q30))) (Tropic.fork q11 18 (Tropic.fork q11 16 (fun h => q31) (Tropic.fork q11 17 (fun h => q32) fun h => q33))
                                           (Tropic.fork q11 19 (fun h => q34) (Tropic.fork q11 20 (fun h => q35) fun h => q36))))) (Tropic.fork q11 32 (Tropic.fork q11 26 (Tropic.fork q11 23 (Tropic.fork q11 22 (fun h => q37) fun h => q38)
     (Tropic.fork q11 24 (fun h => q39) (Tropic.fork q11 25 (fun h => q43) fun h => q44))) (Tropic.fork q11 29 (Tropic.fork q11 27 (fun h => q46) (Tropic.fork q11 28 (fun h => Tropic.Op.pow q11 q46 2) fun h => q47)) (Tropic.fork q11 30
     (fun h => q48) (Tropic.fork q11 31 (fun h => Tropic.Op.inv q11 q48) fun h => q49)))) (Tropic.fork q11 37 (Tropic.fork q11 34 (Tropic.fork q11 33 (fun h => q50) fun h => q51) (Tropic.fork q11 35 (fun h => q52) (Tropic.fork q11 36
     (fun h => Tropic.Op.pow q11 q52 2) fun h => q53))) (Tropic.fork q11 40 (Tropic.fork q11 38 (fun h => q54) (Tropic.fork q11 39 (fun h => q55) fun h => q56)) (Tropic.fork q11 41 (fun h => q45) (Tropic.fork q11 42 (fun h => q41) fun h =>
     q57))))) }) 43 q57 129 rfl rfl
   have q500 := Tropic.Mag.ofInv _ _ _ _ q498 _ _ q499 (@Eq.refl (Hy ℝ) q57) q497
   have q501 := Tropic.Mag.ofUnit _ _ q59 _ (Tropic.Mag.negUnit _ _ _ q500)
   have q502 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q11 _ q59 _ (@Tropic.Mag.ofUnit q11 _ q59 _ (@Tropic.Mag.ofOne q11 _ _ q66)) 2) _ q501
   have q503 := Tropic.X.Gap.lower _ _ (Tropic.X.G.gap _ _ _ (XRTrop.hnat w.n) rfl) q180
   have q504 := Tropic.Mag.weak _ _ _ q59 _ _ q66 _ _ q336 q503 q18 (Tropic.Mag.rootMark q11 q59)
   have q508 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q37 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q215)
   have q510 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q215 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q511 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q364 q510 q139
   have q517 := @Iff.mp _ (¬Tropic.Cmp q11 q59 q41 q17) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q518 := Tropic.checked q11 ({ base := 129, env := Tropic.fork q11 21 (Tropic.fork q11 10 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q19) fun h => q17) (Tropic.fork q11 2 (fun h => q16) (Tropic.fork q11 3
                                        (fun h => q12) fun h => Tropic.Step.cost q11 q12))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => q21) (Tropic.fork q11 6 (fun h => Scale.R.val q7 / Scale.R.val (mass w)) fun h => q22))
                                        (Tropic.fork q11 8 (fun h => q23) (Tropic.fork q11 9 (fun h => Tropic.Op.inv q11 q23) fun h => q25)))) (Tropic.fork q11 15 (Tropic.fork q11 12 (Tropic.fork q11 11 (fun h => q26) fun h => q27)
                                        (Tropic.fork q11 13 (fun h => q28) (Tropic.fork q11 14 (fun h => q29) fun h => q30))) (Tropic.fork q11 18 (Tropic.fork q11 16 (fun h => q31) (Tropic.fork q11 17 (fun h => q32) fun h => q33))
                                        (Tropic.fork q11 19 (fun h => q34) (Tropic.fork q11 20 (fun h => q35) fun h => q36))))) (Tropic.fork q11 32 (Tropic.fork q11 26 (Tropic.fork q11 23 (Tropic.fork q11 22 (fun h => q37) fun h => q38)
     (Tropic.fork q11 24 (fun h => q39) (Tropic.fork q11 25 (fun h => q43) fun h => q44))) (Tropic.fork q11 29 (Tropic.fork q11 27 (fun h => q46) (Tropic.fork q11 28 (fun h => Tropic.Op.pow q11 q46 2) fun h => q47)) (Tropic.fork q11 30
     (fun h => q48) (Tropic.fork q11 31 (fun h => Tropic.Op.inv q11 q48) fun h => q49)))) (Tropic.fork q11 37 (Tropic.fork q11 34 (Tropic.fork q11 33 (fun h => q50) fun h => q51) (Tropic.fork q11 35 (fun h => q52) (Tropic.fork q11 36
     (fun h => Tropic.Op.pow q11 q52 2) fun h => q53))) (Tropic.fork q11 40 (Tropic.fork q11 38 (fun h => q54) (Tropic.fork q11 39 (fun h => q55) fun h => q56)) (Tropic.fork q11 41 (fun h => q45) (Tropic.fork q11 42 (fun h => q41) fun h =>
     q57))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 129 42)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 129 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 129 1)) 2)
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 129 42)) (Tropic.Pack.spot (Nat.pow 129 43))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 129 22)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 129 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 129 33)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 129 22)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 129 43)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 129 33)))))))) 129 rfl rfl
   have q520 := fun (q492 : ¬Tropic.Cmp q11 q59 q50 q37) => have q506 := (Tropic.X.D.small q11 true q50 true q37 q167 (Tropic.X.NF.atom q11 q37) q492 :); have q513 := (fun (q505 : ¬Tropic.Cmp q11 q59 q50 q57) =>
     have q507 := (Tropic.X.D.small _ true _ true _ _ (Tropic.X.NF.atom q11 q57) q505 :); have q509 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q506 q359) (Tropic.X.D.negate _ _ _ _ _ q507 q224) q508 :);
     (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q368) (Tropic.X.D.doneNeg _ _ _ _ _ q509 q358 q511) :) :); have q514 := (Tropic.Mag.weak _ _ _ _ _ _ q371 _ _ q499 (Classical.byContradiction q513)
     (Tropic.Step.cmp_link _ q59 _ _ q369 q180) (Tropic.Mag.rootMark q11 q59) :); have q515 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q11 _ q59 q59 q37 _ q336 q50 _ q371 q492 q180) _ q514 :);
     have q516 := (Tropic.Mag.plus _ _ _ _ q502 _ (Tropic.Mag.plus _ _ _ _ q504 _ q515) :); have q519 := (Tropic.Mag.forceOut _ _ _ _ _ _ q66 _ _ q498 q517 q18 _ q516 q518 :); (Tropic.Mag.finish _ _ q519 :)
   have q521 := Tropic.Mag.weak _ _ _ _ _ _ q371 _ _ q336 (Classical.byContradiction q520) (Tropic.Step.cmp_link _ q59 _ _ q369 q180) q62
   have q532 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q45 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
   have q534 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q45 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q535 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q145 q534 q139
   let q538 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q28 (nat_lit 1) q376)
   have q539 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) q28 _ _ _ 1 q397
   have q540 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q539 rfl
   have q541 := Tropic.X.NF.mul q11 q28 q29 q30 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q28 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))) q377 q538
     (@Eq.refl (Hy ℝ) q30) (Tropic.X.NF.atom q11 q28) (Tropic.X.NF.atom q11 q29) q540
   have q543 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q28 (nat_lit 1) q376) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q544 := Tropic.Op.subRow q11 q45 (hnatCast (k * HFinset.card w.S))
   have q545 := Tropic.Op.aliasEq q11 (hnatCast (k * HFinset.card w.S)) q30 (Cash.NSARules.nat_mul k (HFinset.card w.S))
   have q546 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q28 (nat_lit 1) q376)
   have q547 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q546 (@Eq.refl Bool true)
   have q548 := Tropic.X.NF.scale q11 q30 (hnatCast (k * HFinset.card w.S)) q538 q538 0 1 0 0 (@Eq.refl Bool true) q545 q541 q547
   have q549 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q28 (nat_lit 1) q376) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q550 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q45 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
   have q551 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q549 q550
   have q552 := Tropic.X.NF.sub _ _ _ _ _ _ _ q544 (Tropic.X.NF.atom q11 q45) q548 q551
   have q553 := Tropic.X.Map.eq q11 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal (HFinset.card S) (k * HFinset.card w.S)
   have q554 := @Iff.mp _ (Tropic.Good q11 false false (Tropic.Op.sub q11 q45 (hnatCast (k * HFinset.card w.S)))) q553 h
   have q555 := Tropic.X.D.good _ _ q45 _ _ _ q552 (Tropic.Step.of_zero _ _ true q554)
   have q556 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q138 q549 q139
   have q557 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q45 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
   have q558 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q549 q557
   have q566 := Tropic.spot_intro q11 ({ base := 129, env := Tropic.fork q11 21 (Tropic.fork q11 10 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q19) fun h => q17) (Tropic.fork q11 2 (fun h => q16) (Tropic.fork q11 3
                                           (fun h => q12) fun h => Tropic.Step.cost q11 q12))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => q21) (Tropic.fork q11 6 (fun h => Scale.R.val q7 / Scale.R.val (mass w)) fun h => q22))
                                           (Tropic.fork q11 8 (fun h => q23) (Tropic.fork q11 9 (fun h => Tropic.Op.inv q11 q23) fun h => q25)))) (Tropic.fork q11 15 (Tropic.fork q11 12 (Tropic.fork q11 11 (fun h => q26) fun h => q27)
                                           (Tropic.fork q11 13 (fun h => q28) (Tropic.fork q11 14 (fun h => q29) fun h => q30))) (Tropic.fork q11 18 (Tropic.fork q11 16 (fun h => q31) (Tropic.fork q11 17 (fun h => q32) fun h => q33))
                                           (Tropic.fork q11 19 (fun h => q34) (Tropic.fork q11 20 (fun h => q35) fun h => q36))))) (Tropic.fork q11 32 (Tropic.fork q11 26 (Tropic.fork q11 23 (Tropic.fork q11 22 (fun h => q37) fun h => q38)
     (Tropic.fork q11 24 (fun h => q39) (Tropic.fork q11 25 (fun h => q43) fun h => q44))) (Tropic.fork q11 29 (Tropic.fork q11 27 (fun h => q46) (Tropic.fork q11 28 (fun h => Tropic.Op.pow q11 q46 2) fun h => q47)) (Tropic.fork q11 30
     (fun h => q48) (Tropic.fork q11 31 (fun h => Tropic.Op.inv q11 q48) fun h => q49)))) (Tropic.fork q11 37 (Tropic.fork q11 34 (Tropic.fork q11 33 (fun h => q50) fun h => q51) (Tropic.fork q11 35 (fun h => q52) (Tropic.fork q11 36
     (fun h => Tropic.Op.pow q11 q52 2) fun h => q53))) (Tropic.fork q11 40 (Tropic.fork q11 38 (fun h => q54) (Tropic.fork q11 39 (fun h => q55) fun h => q56)) (Tropic.fork q11 41 (fun h => q45) (Tropic.fork q11 42 (fun h => q41) fun h =>
     q57))))) }) 13 q28 129 rfl rfl
   have q567 := Tropic.spot_intro q11 ({ base := 129, env := Tropic.fork q11 21 (Tropic.fork q11 10 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q19) fun h => q17) (Tropic.fork q11 2 (fun h => q16) (Tropic.fork q11 3
                                           (fun h => q12) fun h => Tropic.Step.cost q11 q12))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => q21) (Tropic.fork q11 6 (fun h => Scale.R.val q7 / Scale.R.val (mass w)) fun h => q22))
                                           (Tropic.fork q11 8 (fun h => q23) (Tropic.fork q11 9 (fun h => Tropic.Op.inv q11 q23) fun h => q25)))) (Tropic.fork q11 15 (Tropic.fork q11 12 (Tropic.fork q11 11 (fun h => q26) fun h => q27)
                                           (Tropic.fork q11 13 (fun h => q28) (Tropic.fork q11 14 (fun h => q29) fun h => q30))) (Tropic.fork q11 18 (Tropic.fork q11 16 (fun h => q31) (Tropic.fork q11 17 (fun h => q32) fun h => q33))
                                           (Tropic.fork q11 19 (fun h => q34) (Tropic.fork q11 20 (fun h => q35) fun h => q36))))) (Tropic.fork q11 32 (Tropic.fork q11 26 (Tropic.fork q11 23 (Tropic.fork q11 22 (fun h => q37) fun h => q38)
     (Tropic.fork q11 24 (fun h => q39) (Tropic.fork q11 25 (fun h => q43) fun h => q44))) (Tropic.fork q11 29 (Tropic.fork q11 27 (fun h => q46) (Tropic.fork q11 28 (fun h => Tropic.Op.pow q11 q46 2) fun h => q47)) (Tropic.fork q11 30
     (fun h => q48) (Tropic.fork q11 31 (fun h => Tropic.Op.inv q11 q48) fun h => q49)))) (Tropic.fork q11 37 (Tropic.fork q11 34 (Tropic.fork q11 33 (fun h => q50) fun h => q51) (Tropic.fork q11 35 (fun h => q52) (Tropic.fork q11 36
     (fun h => Tropic.Op.pow q11 q52 2) fun h => q53))) (Tropic.fork q11 40 (Tropic.fork q11 38 (fun h => q54) (Tropic.fork q11 39 (fun h => q55) fun h => q56)) (Tropic.fork q11 41 (fun h => q45) (Tropic.fork q11 42 (fun h => q41) fun h =>
     q57))))) }) 14 q29 129 rfl rfl
   have q568 := Tropic.spot_intro q11 ({ base := 129, env := Tropic.fork q11 21 (Tropic.fork q11 10 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q19) fun h => q17) (Tropic.fork q11 2 (fun h => q16) (Tropic.fork q11 3
                                           (fun h => q12) fun h => Tropic.Step.cost q11 q12))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => q21) (Tropic.fork q11 6 (fun h => Scale.R.val q7 / Scale.R.val (mass w)) fun h => q22))
                                           (Tropic.fork q11 8 (fun h => q23) (Tropic.fork q11 9 (fun h => Tropic.Op.inv q11 q23) fun h => q25)))) (Tropic.fork q11 15 (Tropic.fork q11 12 (Tropic.fork q11 11 (fun h => q26) fun h => q27)
                                           (Tropic.fork q11 13 (fun h => q28) (Tropic.fork q11 14 (fun h => q29) fun h => q30))) (Tropic.fork q11 18 (Tropic.fork q11 16 (fun h => q31) (Tropic.fork q11 17 (fun h => q32) fun h => q33))
                                           (Tropic.fork q11 19 (fun h => q34) (Tropic.fork q11 20 (fun h => q35) fun h => q36))))) (Tropic.fork q11 32 (Tropic.fork q11 26 (Tropic.fork q11 23 (Tropic.fork q11 22 (fun h => q37) fun h => q38)
     (Tropic.fork q11 24 (fun h => q39) (Tropic.fork q11 25 (fun h => q43) fun h => q44))) (Tropic.fork q11 29 (Tropic.fork q11 27 (fun h => q46) (Tropic.fork q11 28 (fun h => Tropic.Op.pow q11 q46 2) fun h => q47)) (Tropic.fork q11 30
     (fun h => q48) (Tropic.fork q11 31 (fun h => Tropic.Op.inv q11 q48) fun h => q49)))) (Tropic.fork q11 37 (Tropic.fork q11 34 (Tropic.fork q11 33 (fun h => q50) fun h => q51) (Tropic.fork q11 35 (fun h => q52) (Tropic.fork q11 36
     (fun h => Tropic.Op.pow q11 q52 2) fun h => q53))) (Tropic.fork q11 40 (Tropic.fork q11 38 (fun h => q54) (Tropic.fork q11 39 (fun h => q55) fun h => q56)) (Tropic.fork q11 41 (fun h => q45) (Tropic.fork q11 42 (fun h => q41) fun h =>
     q57))))) }) 15 q30 129 rfl rfl
   have q580 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q352 _ q374) _ (@Tropic.Mag.plus q11 _ q60 _ (Tropic.Mag.plus _ _ _ _ q394 _ q407) _ (@Tropic.Mag.plus q11 _ q60 _ q411 _ (@Tropic.Mag.plus q11 _ q60 _
     (Tropic.Mag.ofUnit _ _ q60 _ q416) _ q424)))
   have q581 := Tropic.Mag.plus _ _ _ _ q426 _ (@Tropic.Mag.plus q11 _ q60 _ (@Tropic.Mag.times q11 _ q60 _ (@Tropic.Mag.weak q11 _ q60 q59 q39 _ q338 q43 _ q342 q235 q236 q62) 2) _ (@Tropic.Mag.weak q11 _ q60 q59 q49 _
     (@Tropic.spot_intro q11 _ 32 q49 129 rfl rfl) q32 _ (@Tropic.spot_intro q11 _ 17 q32 129 rfl rfl) q323 (@Tropic.Step.prod_nz q11 q44 _ q49 (Tropic.Op.divRow q11 q44 q48) q237 q252) q62))
   have q583 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q376 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q584 := Tropic.X.D.good _ _ q29 _ q17 _ (Tropic.X.NF.one q11) q133
   have q586 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q376)
   have q587 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q137 q586
   have q603 := fun (q1 : ¬Scale.Tiny (QS i) q8) => have q75 := (fun (q74 : ¬Tropic.Cmp q11 q16 q17 (Scale.R.val q7 / Scale.R.val (mass w))) => q1 (@Iff.mpr _ _ (@Iff.refl _) q74) :); have q92 := (Tropic.Mag.weak _ _ _ _ _ _ q66 _ _
     (@Tropic.spot_intro q11 _ 6 _ 129 rfl rfl) (Classical.byContradiction q75) q18 q91 :); have q93 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 _ q60 _ (@Tropic.Mag.ofOne q11 _ _ q66)) _ (Tropic.Mag.times _ _ _ _ q92 2) :);
     have q97 := (Tropic.Step.prod_nz q11 (Scale.R.val q7 / Scale.R.val (mass w)) (Scale.R.val q7 / Scale.R.val (mass w)) q22 q96 (@Tropic.Step.cmp_link q11 q16 q17 _ (Classical.byContradiction q75) q18) (@Tropic.Step.cmp_link q11 q16 q17 _
     (Classical.byContradiction q75) q18) :); have q98 := (Tropic.Mag.ofMul _ _ _ _ q94 _ _ q94 _ _ q95 q96 q97 :); have q99 := (Tropic.Mag.ofUnit _ _ q60 _ (Tropic.Mag.negUnit _ _ _ q98) :); have q105 := (fun
     (q100 : Tropic.Good q11 false false q23) => have q101 := (Iff.mpr (@Tropic.Step.inv_good q11 q23 _ rfl _ _) q100 :); have q102 := (Tropic.Step.prod_right _ q25 _ q26 (Tropic.Op.divRow q11 q25 q23) q101 :);
     have q103 := (Tropic.Step.prod_left q11 q26 q26 q27 (Tropic.Op.powTwo q11 q26) q102 :); (Tropic.Step.cmp_link q11 q59 q22 q27 (@zoom_fee G κ C V f w S q24 _ b) q97 q103 :) :); have q108 := (Tropic.Mag.ofInv _ _ _ _ q106 _ _ q107
     (@Eq.refl (Hy ℝ) (Tropic.Op.inv q11 q23)) q105 :); have q109 := (Tropic.Mag.ofUnit _ _ q60 _ (Tropic.Mag.negUnit _ _ _ q108) :); have q110 := (Tropic.Mag.plus _ _ _ _ q99 _ (Tropic.Mag.times _ _ _ _ q109 2) :); have q114 := (fun
     (q111 : Tropic.Good q11 false false q26) => have q112 := (Tropic.Step.prod_left q11 q26 q26 q27 (Tropic.Op.powTwo q11 q26) q111 :); (Tropic.Step.cmp_link q11 q59 q22 q27 (@zoom_fee G κ C V f w S q24 _ b) q97 q112 :) :);
     have q115 := (Tropic.Mag.ofMul _ _ _ _ (@Tropic.spot_intro q11 _ 10 q25 129 rfl rfl) _ _ q107 _ _ (@Tropic.spot_intro q11 _ 11 q26 129 rfl rfl) (Tropic.Op.divRow q11 q25 q23) q114 :); have q116 := (Tropic.Mag.times _ _ _ _
     (Tropic.Mag.ofUnit _ _ q60 _ q115) 2 :); have q117 := (Tropic.Step.cmp_link q11 q59 q22 q27 (@zoom_fee G κ C V f w S q24 _ b) q97 :); have q120 := (Tropic.Mag.ofMul _ _ _ _ q118 _ _ q118 _ _ q119 (Tropic.Op.powTwo q11 q26) q117 :);
     have q121 := (Tropic.Mag.plus _ _ _ _ q116 _ (Tropic.Mag.ofUnit _ _ q60 _ q120) :); have q150 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q11 _ q60 _ (@Tropic.Mag.ofUnit q11 _ q60 _ (@Tropic.Mag.ofOne q11 _ _ q66)) 4) _
     (Tropic.Mag.times _ _ _ _ q92 2) :); have q154 := (fun (q151 : Tropic.Good q11 false false q25) => have q152 := (Tropic.Step.prod_left q11 q26 q26 q27 (Tropic.Op.powTwo q11 q26) (@Tropic.Step.prod_left q11 q25 _ q26
     (Tropic.Op.divRow q11 q25 q23) q151) :); (Tropic.Step.cmp_link q11 q59 q22 q27 (@zoom_fee G κ C V f w S q24 _ b) q97 q152 :) :); have q155 := (Tropic.Step.prod_nz q11 q25 q25 q31 (Tropic.Op.powTwo q11 q25) q154 q154 :);
     have q158 := (Tropic.Mag.ofMul _ _ _ _ q156 _ _ q156 _ _ q157 (Tropic.Op.powTwo q11 q25) q155 :); have q159 := (Tropic.Mag.ofUnit _ _ q60 _ (Tropic.Mag.negUnit _ _ _ q158) :); have q160 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q11 _ q60 q59 q22 _ q95 q27 _ q119 (@zoom_fee G κ C V f w S q24 _ b) q97 q62) _ q159 :); have q161 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q150 _ q110) _ (Tropic.Mag.plus _ _ _ _ q121 _ q160) :);
     have q325 := (Tropic.Step.prod_nz q11 q32 q31 q33 rfl q324 q155 :); have q326 := (Tropic.Mag.ofMul _ _ _ _ (@Tropic.spot_intro q11 _ 17 q32 129 rfl rfl) _ _ q157 _ _ (@Tropic.spot_intro q11 _ 18 q33 129 rfl rfl) rfl q325 :);
     have q327 := (Tropic.Mag.ofUnit _ _ q60 _ (Tropic.Mag.negUnit _ _ _ q326) :); have q328 := (Tropic.Mag.ofUnit _ _ q60 _ (@Tropic.Mag.ofMul q11 _ q23 _ q106 q23 _ q106 q34 _ (@Tropic.spot_intro q11 _ 19 q34 129 rfl rfl)
     (@Tropic.Op.powTwo q11 q23) (@Tropic.Step.prod_nz q11 q23 q23 q34 (@Tropic.Op.powTwo q11 q23) q105 q105)) :); have q329 := (Tropic.Step.cmp_link q11 q59 q33 q36 (@best' G κ C V f w _ m q24) q325 :);
     have q333 := (Tropic.Mag.ofMul _ _ _ _ q330 _ _ q331 _ _ q332 (@Eq.refl (Hy ℝ) q36) q329 :); have q334 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q60 _ q333) _ (@Tropic.Mag.weak q11 _ q60 q59 q33 _
     (@Tropic.spot_intro q11 _ 18 q33 129 rfl rfl) q36 _ q332 (@best' G κ C V f w _ m q24) q325 q62) :); have q335 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q327 _ q328) _ q334 :); have q351 := (Tropic.Mag.plus _ _ _ _ q335 _
     (Tropic.Mag.plus _ _ _ _ q341 _ q350) :); have q487 := (fun (q427 : ¬Tropic.Cmp q11 q59 q35 q56) => have q458 := (Tropic.X.D.small q11 false q35 true q56 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q57 (nat_lit 2) q444)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre
     (Hy ℝ) (Tropic.X.NF.setup q11) q37 (nat_lit 2) q444))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q37 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q57
     (nat_lit 1) q444)))) q457 q427 :); have q483 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q458 q463) (Tropic.X.D.negate _ _ _ _ _ q473 q477) q482 :); have q485 := (Tropic.X.D.doneNeg _ _ _ _ _ q483
     (Tropic.X.NF.atom q11 q35) q484 :); (Tropic.Step.cmp_link q11 q59 q33 q36 (@best' G κ C V f w _ m q24) q325 (Tropic.Step.prod_left q11 q35 q34 q36 rfl q485) :) :); have q490 := (fun (q488 : Tropic.Good q11 false false q35) =>
     Tropic.Step.cmp_link q11 q59 q33 q36 (@best' G κ C V f w _ m q24) q325 (Tropic.Step.prod_left q11 q35 q34 q36 rfl q488) :); have q491 := (Tropic.Mag.weak _ _ _ _ _ _ q330 _ _ (@Tropic.spot_intro q11 _ 40 q56 129 rfl rfl)
     (Classical.byContradiction q487) q490 q62 :); have q522 := (Tropic.Mag.plus _ _ _ _ q491 _ (Tropic.Mag.times _ _ _ _ q521 2) :); have q529 := (fun (q149 : Tropic.Cmp q11 q59 q46 q17) => have q523 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.times q11 _ q60 _ (@Tropic.Mag.weak q11 _ q60 q59 q46 _ q346 q17 _ q66 q149 (Tropic.Step.cmp_link _ q59 _ _ q240 q18) q62) 3) _ q522 :); have q524 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q11 _ q60 _
     (@Tropic.Mag.times q11 _ q60 _ (@Tropic.Mag.weak q11 _ q60 q59 q39 _ q338 q43 _ q342 q235 q236 q62) 2) _ (@Tropic.Mag.weak q11 _ q60 q59 q49 _ (@Tropic.spot_intro q11 _ 32 q49 129 rfl rfl) q32 _
     (@Tropic.spot_intro q11 _ 17 q32 129 rfl rfl) q323 (@Tropic.Step.prod_nz q11 q44 _ q49 (Tropic.Op.divRow q11 q44 q48) q237 q252) q62)) _ q523 :); have q525 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q425 _ q426) _ q524 :);
     have q526 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q161 _ q351) _ (Tropic.Mag.plus _ _ _ _ q419 _ q525) :); have q527 := (Tropic.Mag.forceOut _ _ _ _ _ _ q66 _ _ (@Tropic.spot_intro q11 _ 5 q21 129 rfl rfl) q73 q18 _ q526
     (@Tropic.checked q11 _ _ 129 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q70 q527) :) :); have q530 := (Tropic.X.D.small _ true _ true q17 _ (Tropic.X.NF.one q11) q529 :); have q537 := (fun
     (q123 : ¬Tropic.Cmp q11 q59 q46 q45) => have q531 := (Tropic.X.D.small q11 true q46 true q45 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q45 (nat_lit 1) (@Cash.Proof.eps
     (Hy ℝ) (Tropic.X.NF.setup q11)))) (Tropic.X.NF.atom q11 q45) q123 :); have q533 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q530 q137) (Tropic.X.D.negate _ _ _ _ _ q531 q138) q532 :); (Tropic.Step.promo_sign _ _ _ _
     (Classical.byContradiction q148) (Tropic.X.D.doneNeg _ _ _ _ _ q533 q136 q535) :) :); have q563 := (fun (q122 : ¬Tropic.Cmp q11 q59 q45 q30) => have q542 := (Tropic.X.D.small q11 true q45 true q30 q538 q541 q122 :);
     have q559 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q542 q543) (Tropic.X.D.negate _ _ _ _ _ q555 q556) q558 :); have q560 := (Tropic.X.D.doneNeg _ _ _ _ _ q559 (Tropic.X.NF.atom q11 q45) q534 :);
     have q561 := (Tropic.Step.sign_zero q11 q45 (Cash.NSARules.nat_nonneg (HFinset.card S)) q560 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q537) (Tropic.Step.cmp_link _ q59 _ _ q240 q18) q561 :) :);
     have q564 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q537) (Tropic.Step.cmp_link _ q59 _ _ q240 q18) :); have q565 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q563) q564 :);
     have q569 := (Tropic.Mag.ofMul _ _ _ _ q566 _ _ q567 _ _ q568 (@Eq.refl (Hy ℝ) q30) q565 :); have q570 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q60 _ q569) 3 :); have q571 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q11 _ q60 q59 q22 _ q95 q27 _ q119 (@zoom_fee G κ C V f w S q24 _ b) q97 q62) _ (Tropic.Mag.plus _ _ _ _ q570 _ q159) :); have q572 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q93 _ q110) _
     (Tropic.Mag.plus _ _ _ _ q121 _ q571) :); have q575 := (fun (q573 : Tropic.Good q11 false false q28) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q563) q564 (Tropic.Step.prod_left q11 q28 q29 q30 rfl q573) :);
     have q576 := (Tropic.Mag.weak _ _ _ _ _ _ q566 _ _ q66 km q575 q91 :); have q577 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q576 3) _ (@Tropic.Mag.strong q11 _ q60 q12 q17 _ q66 q21 _
     (@Tropic.spot_intro q11 _ 5 q21 129 rfl rfl) q73 q18) :); have q578 := (Tropic.Mag.plus _ _ _ _ q577 _ (@Tropic.Mag.plus q11 _ q60 _ (Tropic.Mag.times _ _ _ _ q340 2) _ q350) :); have q579 := (Tropic.Mag.plus _ _ _ _ q572 _
     (Tropic.Mag.plus _ _ _ _ q335 _ q578) :); have q592 := (fun (q582 : ¬Tropic.Cmp q11 q59 q29 q52) => have q585 := (Tropic.X.D.small q11 true q29 true q52 q378 q380 q582 :); have q588 := (Tropic.X.D.plus _ _ _ _ _ _ q584
     (Tropic.X.D.negate _ _ _ _ _ q585 q382) q587 :); have q589 := (Tropic.X.D.doneNeg _ _ _ _ _ q588 (Tropic.X.NF.atom q11 q29) q583 :); have q590 := (Tropic.Step.sign_zero q11 q29 (Cash.NSARules.nat_nonneg (HFinset.card w.S)) q589 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q563) q564 (Tropic.Step.prod_right q11 q28 q29 q30 rfl q590) :) :); have q595 := (fun (q593 : Tropic.Good q11 false false q29) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q563) q564 (Tropic.Step.prod_right q11 q28 q29 q30 rfl q593) :); have q596 := (Tropic.Mag.weak _ _ _ _ _ _ q567 _ _ q391 (Classical.byContradiction q592) q595 q62 :); have q597 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.times q11 _ q60 _ (@Tropic.Mag.weak q11 _ q60 q59 q45 _ (@Tropic.spot_intro q11 _ 41 q45 129 rfl rfl) q30 _ q568 (Classical.byContradiction q563) q564 q62) 3) _ (Tropic.Mag.times _ _ _ _ q596 3) :);
     have q598 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q11 _ q60 _ (@Tropic.Mag.weak q11 _ q60 q59 q46 _ q346 q45 _ (@Tropic.spot_intro q11 _ 41 q45 129 rfl rfl) (Classical.byContradiction q537)
     (Tropic.Step.cmp_link _ q59 _ _ q240 q18) q62) 3) _ q522 :); have q599 := (Tropic.Mag.plus _ _ _ _ q581 _ (Tropic.Mag.plus _ _ _ _ q597 _ q598) :); have q600 := (Tropic.Mag.plus _ _ _ _ q579 _ (Tropic.Mag.plus _ _ _ _ q580 _ q599) :);
     have q601 := (Tropic.Mag.forceOut _ _ _ _ _ _ q66 _ _ (@Tropic.spot_intro q11 _ 5 q21 129 rfl rfl) q73 q18 _ q600 (@Tropic.checked q11 _ _ 129 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q70 q601) :)
   exact Classical.byContradiction q603)
