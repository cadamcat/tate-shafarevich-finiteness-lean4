-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Center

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

set_option maxHeartbeats 4000000 in
theorem twins (X Y : Sea A → V.Flag) (r)
    (lx : Legal X) (ly : Legal Y) :
    ex X Y r + ex X Y (-r) = 2*(d2 X Y + V.dim*r^2) := by
  unfold ex d2; (suffices q0 : ∀ (i : NSA.Obj.El (Sea A)), Flag.excess (X i) (Y i) r + Flag.excess (X i) (Y i) (-r) = 2 * (e (X i) (Y i) + dim V * r ^ 2) from (by
                    set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1
                    have q7 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (Sea A)) (q3 : Plot q2) => have q4 := (Plot.app (@Flag.legal_excess G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q5 := (Plot.app
                      (Plot.app q4 (Plot.app (lx q1) q3)) (Plot.app (ly q1) q3) :); (Plot.app q5 (@legal_auto _ _ _ (Scale.instAllLegalR G) r q1) :)
                    let q8 : (Space.{1}) := Space.witness (internalSpace Dyn)
                    have q9 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) (internalSpace Dyn) q8 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.excess (X i) (Y i) r) q7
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
                    have q25 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q17) (fun i => Flag.excess (X i) (Y i) r) q9
                    have q33 := fun (q26 : Probe) (q27 : NSA.Obj.El q26.obj → NSA.Obj.El (Sea A)) (q28 : Plot q27) => have q29 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q26 :); have q30 := (Plot.app (Plot.app
                      (@Flag.legal_excess G κ C q26) q29) (Plot.app (lx q26) q28) :); have q31 := (@legal_auto _ _ _ (Scale.instAllLegalR G) (-r) q26 :); (Plot.app (Plot.app q30 (Plot.app (ly q26) q28)) q31 :)
                    have q34 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) (internalSpace Dyn) q8 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.excess (X i) (Y i) (-r)) q33
                    have q35 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q17) (fun i => Flag.excess (X i) (Y i) (-r)) q34
                    have q41 := fun (q36 : Probe) (q37 : NSA.Obj.El q36.obj → NSA.Obj.El (Sea A)) (q38 : Plot q37) => have q39 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q36 :); have q40 := (Plot.app (Plot.app
                      (@legal_e G κ C q36) q39) (Plot.app (lx q36) q38) :); (Plot.app q40 (Plot.app (ly q36) q38) :)
                    have q42 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) (internalSpace Dyn) q8 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X i) (Y i)) q41
                    have q43 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q17) (fun i => e (X i) (Y i)) q42
                    have q44 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q23) (dim V * r ^ 2 :) rfl
                    have q45 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    have q46 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q23 q24 _ (@instSupportSupp (Sea A) q17)
                    have q47 := @Scale.instIsStrictOrderedRingR G
                    exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ (Sums.add _ q25 q35) (Sums.mul_left _ 2 (Sums.add _ q43 q44)) True.intro q0)); intro i
  unfold Flag.excess e; (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → max (x + -Scale.R.val r - y) 0 ^ 2 + max (y + -Scale.R.val r - x) 0 ^ 2 + (max (x + - -Scale.R.val r - y) 0 ^ 2 + max
                           (y + - -Scale.R.val r - x) 0 ^ 2) = 2 * ((x - y) ^ 2 + 1 * Scale.R.val r ^ 2) from (by
                            set_option backward.isDefEq.respectTransparency false in
                            have q1 := @Stage.Eval.x G κ C V (X i) (Y i) (stageOf (X i) (Y i))
                            have q2 := @Stage.Eval.y G κ C V (X i) (Y i) (stageOf (X i) (Y i))
                            have q3 := Stage.Eval.tail q1 q2 (Stage.Scalar.neg (@Stage.scalar_default G r))
                            have q4 := Stage.Eval.tail q2 q1 (Stage.Scalar.neg (@Stage.scalar_default G r))
                            have q5 := Stage.Val.add (Stage.Val.add q3 q4) (@Stage.Val.add G κ C V _ _ _ _ _ _ _ (@Stage.Eval.tail G κ C V _ _ _ _ _ _ _ q1 q2 _ _ (@Stage.Scalar.neg G _ _ (Stage.Scalar.neg (@Stage.scalar_default G r))))
                              (@Stage.Eval.tail G κ C V _ _ _ _ _ _ _ q2 q1 _ _ (@Stage.Scalar.neg G _ _ (Stage.Scalar.neg (@Stage.scalar_default G r)))))
                            have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                            have q7 := @Stage.dim G κ C V (X i) (Y i) (stageOf (X i) (Y i))
                            have q8 := Stage.Val.mul_r q7 (Stage.Scalar.pow (@Stage.scalar_default G r) 2)
                            have q9 := Stage.Val.mul_l (Stage.Val.add (Stage.Eval.d q1 q2) q8) (@Stage.scalar_default G 2)
                            have q10 := @id (∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → @Eq (NSA.Obj.El (fixed ℝ)) (max (x + -Scale.R.val r - y) 0 ^ 2 + max
                              (y + -Scale.R.val r - x) 0 ^ 2 + (max (x + - -Scale.R.val r - y) 0 ^ 2 + max (y + - -Scale.R.val r - x) 0 ^ 2)) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
                              (@Scale.R.val G 2) ((x - y) ^ 2 + 1 * Scale.R.val r ^ 2)) :) q0
                            exact Stage.finish _ (Stage.eq q5 q9) q10)); intros; (set_option backward.isDefEq.respectTransparency false in
                                                                                  rename_i qi1 qi2 _ _
                                                                                  let q2 := fixed ℝ
                                                                                  let q3 := qi1 + -Scale.R.val r - qi2
                                                                                  let q4 := max q3 0
                                                                                  let q5 := qi2 + -Scale.R.val r - qi1
                                                                                  let q6 := max q5 0
                                                                                  let q7 := qi1 + - -Scale.R.val r - qi2
                                                                                  let q8 := max q7 0
                                                                                  let q9 := qi2 + - -Scale.R.val r - qi1
                                                                                  let q10 := max q9 0
                                                                                  let q11 := q4 ^ 2 + q6 ^ 2 + (q8 ^ 2 + q10 ^ 2)
                                                                                  have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                  let q13 := 2 * ((qi1 - qi2) ^ 2 + 1 * Scale.R.val r ^ 2)
                                                                                  have q15 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                  let q16 : (Cash.Proof.Setup (NSA.Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q15 }
                                                                                  let q17 := Cash.Proof.pre qi2 1 Cash.Proof.eps
                                                                                  have q18 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q16 qi2) q18
                                                                                  let q20 := Cash.Proof.pre qi1 1 Cash.Proof.eps
                                                                                  let q21 := Cash.Proof.leaf ⟨1, 0, 0⟩ q20
                                                                                  let q22 := Cash.Proof.leaf ⟨0, 1, 0⟩ q17
                                                                                  have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q16 qi1) q19 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q21 q22)
                                                                                  have q24 := @Cash.Proof.epsL (NSA.Obj.El q2) q16 Cash.Proof.eps
                                                                                  have q25 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB qi2 _ _ _ 1 1 q24) rfl
                                                                                  have q26 := Cash.Proof.preR qi1 _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q17)
                                                                                  have q27 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q26 rfl
                                                                                  have q28 := Cash.Proof.mulR _ _ _ _ _ _ q25 q27 (@Cash.Proof.aj _ _ _ _)
                                                                                  have q29 := Cash.Proof.preL qi1 _ _ _ 1 (@Cash.Proof.epsL (NSA.Obj.El q2) q16 q17)
                                                                                  have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q29 rfl
                                                                                  have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB qi1 _ _ _ 1 1 q24) rfl
                                                                                  have q32 := Cash.Proof.mulR _ _ _ _ _ _ q30 q31 (@Cash.Proof.ajs _ _ _ _)
                                                                                  let q33 := Cash.Proof.pre qi2 2 Cash.Proof.eps
                                                                                  let q34 := Cash.Proof.leaf ⟨1, 0, 0⟩ q33
                                                                                  let q35 := Cash.Proof.pre qi1 2 Cash.Proof.eps
                                                                                  let q36 := Cash.Proof.leaf ⟨1, 0, 0⟩ q35
                                                                                  let q37 := Cash.Proof.pre qi1 1 q17
                                                                                  have q38 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q37 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  have q39 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q34 q36) q38 (@Cash.Proof.aj _ _ _ _)
                                                                                  have q40 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q23) (Cash.Proof.mulL _ _ _ _ _ _ q28 q32 q39)
                                                                                  have q41 := @Cash.Proof.normAtom (NSA.Obj.El q2) q16 (Scale.R.val r)
                                                                                  have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB (Scale.R.val r) _ _ _ 1 1 q24) rfl
                                                                                  have q43 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q41) q42
                                                                                  let q44 := Cash.Proof.pre (Scale.R.val r) 2 Cash.Proof.eps
                                                                                  have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (NSA.Obj.El q2) q16 q44) rfl
                                                                                  have q46 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne (NSA.Obj.El q2) q16) q43 q45
                                                                                  have q47 := Cash.Proof.normAdd _ _ _ _ _ q40 q46 (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.left1 _ _ q34 q36 _ _ _ (@Cash.Proof.ajs _ _ q36 _)
                                                                                    (@Cash.Proof.aj _ _ q34 _)) (@Cash.Proof.aj _ _ _ _))
                                                                                  have q48 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (NSA.Obj.El q2) q16 q33) rfl
                                                                                  have q49 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (NSA.Obj.El q2) q16 q44) rfl
                                                                                  have q50 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (NSA.Obj.El q2) q16 q35) rfl
                                                                                  let q51 := Cash.Proof.leaf ⟨2, 0, 0⟩ q44
                                                                                  let q52 := Cash.Proof.leaf ⟨2, 0, 0⟩ q35
                                                                                  have q53 := Cash.Proof.mulR _ _ _ _ _ _ q49 q50 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q51 q52)
                                                                                  let q54 := Cash.Proof.leaf ⟨2, 0, 0⟩ q33
                                                                                  let q55 := Cash.Proof.node q51 q52
                                                                                  have q56 := Cash.Proof.mulR _ _ _ _ _ _ q48 q53 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q54 q55)
                                                                                  have q57 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsL (NSA.Obj.El q2) q16 q37) rfl
                                                                                  have q58 := Cash.Proof.mulR _ _ _ _ _ _ q56 q57 (@Cash.Proof.aj _ _ _ _)
                                                                                  have q59 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (NSA.Obj.El q2) q16 2) q47 q58
                                                                                  have q60 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q16 q4)
                                                                                  have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q4 _ _ _ 1 1 q24) rfl
                                                                                  have q62 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q16 q6)
                                                                                  have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q6 _ _ _ 1 1 q24) rfl
                                                                                  let q64 := Cash.Proof.pre q4 2 Cash.Proof.eps
                                                                                  let q65 := Cash.Proof.leaf ⟨1, 0, 0⟩ q64
                                                                                  let q66 := Cash.Proof.pre q6 2 Cash.Proof.eps
                                                                                  let q67 := Cash.Proof.leaf ⟨1, 0, 0⟩ q66
                                                                                  have q68 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q60 q61) (Cash.Proof.powDouble _ _ _ _ q62 q63) (@Cash.Proof.ajs
                                                                                    (NSA.Obj.El q2) q16 q65 q67)
                                                                                  have q69 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q16 q8)
                                                                                  have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q8 _ _ _ 1 1 q24) rfl
                                                                                  have q71 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q16 q10)
                                                                                  have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q10 _ _ _ 1 1 q24) rfl
                                                                                  let q73 := Cash.Proof.pre q8 2 Cash.Proof.eps
                                                                                  let q74 := Cash.Proof.leaf ⟨1, 0, 0⟩ q73
                                                                                  let q75 := Cash.Proof.pre q10 2 Cash.Proof.eps
                                                                                  let q76 := Cash.Proof.leaf ⟨1, 0, 0⟩ q75
                                                                                  have q77 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q69 q70) (Cash.Proof.powDouble _ _ _ _ q71 q72) (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q74 q76)
                                                                                  have q78 := Cash.Proof.normAdd _ _ _ _ _ q68 q77 (@Cash.Proof.both _ _ q67 q65 q74 q76 _ _ _ (@Cash.Proof.ajs _ _ q67 q74) (@Cash.Proof.aj _ _ q65 q76)
                                                                                    (@Cash.Proof.aj _ _ _ _))
                                                                                  have q79 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q73 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q80 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q81 := Cash.Proof.both _ _ _ _ _ _ _ q79 q80 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q82 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q83 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q75 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q84 := Cash.Proof.both _ _ _ _ _ _ _ q82 q83 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q85 := Cash.Proof.both _ _ _ _ _ _ _ q81 q84 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  let q86 := Cash.Proof.leaf ⟨0, 1, 0⟩ q66
                                                                                  let q87 := Cash.Proof.leaf ⟨0, 1, 0⟩ q73
                                                                                  let q88 := Cash.Proof.node q54 q86
                                                                                  have q89 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q54 q86) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q87 q88)
                                                                                  let q90 := Cash.Proof.leaf ⟨0, 1, 0⟩ q75
                                                                                  let q91 := Cash.Proof.leaf ⟨0, 1, 0⟩ q64
                                                                                  let q92 := Cash.Proof.node q90 q52
                                                                                  have q93 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q52 q90) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q91 q92)
                                                                                  let q94 := Cash.Proof.node q91 q92
                                                                                  have q95 := Cash.Proof.left1 _ _ _ _ _ q93 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q51 q94)
                                                                                  let q96 := Cash.Proof.node q87 q88
                                                                                  let q97 := Cash.Proof.node q51 q94
                                                                                  have q98 := Cash.Proof.both _ _ _ _ _ _ _ q89 q95 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q96 q97)
                                                                                  let q99 := Cash.Proof.node q96 q97
                                                                                  let q100 := Cash.Proof.leaf ⟨0, 4, 0⟩ q37
                                                                                  have q101 := Cash.Proof.left0 _ _ _ _ _ q98 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q99 q100)
                                                                                  have q102 := Cash.Proof.normSub _ _ _ _ _ q59 (Cash.Proof.normNeg _ _ _ q78 q85) q101
                                                                                  have q103 := fun (q14 : Cash.Proof.cmp Cash.Proof.Kind.gt q11 q13) => Cash.Proof.certify _ _ _ _ q102 q14
                                                                                  have q105 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q37 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                                                                  have q106 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q33 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  have q107 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q44 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  have q108 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q35 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  have q109 := Cash.Proof.both _ _ _ _ _ _ _ q107 q108 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q110 := Cash.Proof.both _ _ _ _ _ _ _ q106 q109 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q111 := Cash.Proof.both _ _ _ _ _ _ _ q110 q105 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  let q112 := Cash.Proof.leaf ⟨0, 2, 0⟩ q33
                                                                                  let q113 := Cash.Proof.node q112 q67
                                                                                  have q114 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q67 q112) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q74 q113)
                                                                                  let q115 := Cash.Proof.leaf ⟨0, 2, 0⟩ q35
                                                                                  let q116 := Cash.Proof.node q76 q115
                                                                                  have q117 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q76 q115) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q65 q116)
                                                                                  let q118 := Cash.Proof.leaf ⟨0, 2, 0⟩ q44
                                                                                  let q119 := Cash.Proof.node q65 q116
                                                                                  have q120 := Cash.Proof.right1 _ _ _ _ _ q117 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q118 q119)
                                                                                  let q121 := Cash.Proof.node q74 q113
                                                                                  let q122 := Cash.Proof.node q118 q119
                                                                                  have q123 := Cash.Proof.both _ _ _ _ _ _ _ q114 q120 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q121 q122)
                                                                                  let q124 := Cash.Proof.node q121 q122
                                                                                  let q125 := Cash.Proof.leaf ⟨4, 0, 0⟩ q37
                                                                                  have q126 := Cash.Proof.right0 _ _ _ _ _ q123 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q124 q125)
                                                                                  have q127 := Cash.Proof.normSub _ _ _ _ _ q78 (Cash.Proof.normNeg _ _ _ q59 q111) q126
                                                                                  have q128 := fun (q104 : Cash.Proof.cmp Cash.Proof.Kind.gt q13 q11) => Cash.Proof.certify _ _ _ _ q127 q104
                                                                                  let q131 := Cash.Proof.leaf ⟨1, 0, 0⟩ q17
                                                                                  let q132 := Cash.Proof.leaf ⟨0, 1, 0⟩ q20
                                                                                  let q134 := Cash.Proof.pre q6 1 Cash.Proof.eps
                                                                                  let q135 := Cash.Proof.leaf ⟨1, 0, 0⟩ q134
                                                                                  let q137 := Cash.Proof.pre q10 1 Cash.Proof.eps
                                                                                  let q138 := Cash.Proof.leaf ⟨1, 0, 0⟩ q137
                                                                                  let q140 := max q9 0
                                                                                  let q141 := Cash.Proof.pre (Scale.R.val r) 1 Cash.Proof.eps
                                                                                  have q142 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q141 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q143 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q141 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q144 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q41 q142) q143
                                                                                  let q145 := Cash.Proof.leaf ⟨1, 0, 0⟩ q141
                                                                                  have q146 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q16 qi2) q144 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q131 q145)
                                                                                  have q147 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q148 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q16 qi1) q147
                                                                                  have q149 := Cash.Proof.normSub _ _ _ _ _ q146 q148 (@Cash.Proof.left1 _ _ q131 q145 q132 _ _ (@Cash.Proof.aj _ _ q145 q132) (@Cash.Proof.aj _ _ q131 _))
                                                                                  have q150 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q137 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q151 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q16 q10) q150
                                                                                  let q152 := Cash.Proof.leaf ⟨0, 1, 0⟩ q137
                                                                                  let q153 := Cash.Proof.node q152 q132
                                                                                  have q154 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q132 q152) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q145 q153)
                                                                                  have q155 := @Cash.Proof.aj (NSA.Obj.El q2) q16 q131 (Cash.Proof.node q145 q153)
                                                                                  have q156 := Cash.Proof.normSub _ _ _ _ _ q149 q151 (Cash.Proof.left1 _ _ _ _ _ q154 q155)
                                                                                  have q158 := fun (q139 : q140 = q9) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q156 q139
                                                                                  have q160 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (NSA.Obj.El q2) q16) q151 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q152)
                                                                                  have q162 := fun (q159 : q140 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q160 q159
                                                                                  have q163 := And.right (@Cash.Rules.max_rule (NSA.Obj.El q2) q16 q9 0)
                                                                                  have q165 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q137 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q169 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB qi2 _ _ _ 1 1 q24) rfl
                                                                                  have q170 := Cash.Proof.preL qi2 _ _ _ 1 (@Cash.Proof.epsL (NSA.Obj.El q2) q16 q141)
                                                                                  have q171 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q170 rfl
                                                                                  have q172 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q26 rfl
                                                                                  have q173 := Cash.Proof.mulR _ _ _ _ _ _ q171 q172 (@Cash.Proof.ajs _ _ _ _)
                                                                                  have q174 := Cash.Proof.mulR _ _ _ _ _ _ q169 q173 (@Cash.Proof.aj _ _ q34 _)
                                                                                  have q175 := Cash.Proof.preR qi2 _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q141)
                                                                                  have q176 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q175 rfl
                                                                                  have q177 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q29 rfl
                                                                                  have q178 := Cash.Proof.preL q10 _ _ _ 1 (@Cash.Proof.epsL (NSA.Obj.El q2) q16 q17)
                                                                                  have q179 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q178 rfl
                                                                                  let q180 := Cash.Proof.pre q10 1 q17
                                                                                  let q181 := Cash.Proof.leaf ⟨0, 1, 0⟩ q180
                                                                                  let q182 := Cash.Proof.leaf ⟨0, 1, 0⟩ q37
                                                                                  have q183 := Cash.Proof.mulL _ _ _ _ _ _ q179 q177 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q181 q182)
                                                                                  let q184 := Cash.Proof.pre qi2 1 q141
                                                                                  let q185 := Cash.Proof.leaf ⟨1, 0, 0⟩ q184
                                                                                  let q186 := Cash.Proof.node q181 q182
                                                                                  have q187 := Cash.Proof.mulL _ _ _ _ _ _ q176 q183 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q185 q186)
                                                                                  have q188 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB qi1 _ _ _ 1 1 q24) rfl
                                                                                  have q189 := Cash.Proof.preL q10 _ _ _ 1 (@Cash.Proof.epsL (NSA.Obj.El q2) q16 q20)
                                                                                  have q190 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q189 rfl
                                                                                  let q191 := Cash.Proof.pre q10 1 q20
                                                                                  let q192 := Cash.Proof.leaf ⟨1, 0, 0⟩ q191
                                                                                  have q193 := Cash.Proof.mulL _ _ _ _ _ _ q190 q188 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q192 q36)
                                                                                  have q194 := Cash.Proof.preL qi1 _ _ _ 1 (@Cash.Proof.epsL (NSA.Obj.El q2) q16 q141)
                                                                                  have q195 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q194 rfl
                                                                                  have q196 := Cash.Proof.preL q10 _ _ _ 1 (@Cash.Proof.epsL (NSA.Obj.El q2) q16 q141)
                                                                                  have q197 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q196 rfl
                                                                                  let q198 := Cash.Proof.pre q10 1 q141
                                                                                  let q199 := Cash.Proof.leaf ⟨1, 0, 0⟩ q198
                                                                                  let q200 := Cash.Proof.pre qi1 1 q141
                                                                                  let q201 := Cash.Proof.leaf ⟨1, 0, 0⟩ q200
                                                                                  have q202 := Cash.Proof.mulL _ _ _ _ _ _ q197 q195 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q199 q201)
                                                                                  let q203 := Cash.Proof.node q199 q201
                                                                                  let q204 := Cash.Proof.node q192 q36
                                                                                  have q205 := Cash.Proof.mulR _ _ _ _ _ _ q202 q193 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q203 q204)
                                                                                  have q206 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preB (Scale.R.val r) _ _ _ 1 1 q24) rfl
                                                                                  have q207 := Cash.Proof.preR qi1 _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q141)
                                                                                  have q208 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q207 rfl
                                                                                  have q209 := Cash.Proof.mulR _ _ _ _ _ _ q206 q208 (@Cash.Proof.ajs _ _ _ _)
                                                                                  let q210 := Cash.Proof.leaf ⟨0, 1, 0⟩ q44
                                                                                  have q211 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q200 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  let q212 := Cash.Proof.leaf ⟨0, 1, 0⟩ q200
                                                                                  have q213 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q199 q201 q212 Cash.Proof.z q199 q211 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q199)
                                                                                  let q214 := Cash.Proof.node q210 q204
                                                                                  have q215 := Cash.Proof.both _ _ _ _ _ _ _ q213 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q210 q204) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q199 q214)
                                                                                  have q216 := Cash.Proof.mulR _ _ _ _ _ _ q187 (Cash.Proof.mulL _ _ _ _ _ _ q209 q205 q215) (@Cash.Proof.ajs _ _ _ _)
                                                                                  let q217 := Cash.Proof.node q199 q214
                                                                                  have q218 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q184 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  let q219 := Cash.Proof.leaf ⟨0, 2, 0⟩ q37
                                                                                  have q220 := Cash.Proof.right1 _ _ _ _ _ q38 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q181 q219)
                                                                                  let q221 := Cash.Proof.node q181 q219
                                                                                  have q222 := Cash.Proof.both _ _ _ _ _ _ _ q220 q218 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q221)
                                                                                  have q223 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q34 q217) q221
                                                                                  have q224 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q34 q217) q222 q223
                                                                                  let q227 := max q5 0
                                                                                  have q228 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ _ qi2 _ q131 _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q16 qi2)
                                                                                    (Cash.Proof.normNeg _ _ _ q41 q142) (@Cash.Proof.aj _ _ q131 _)) q148 (@Cash.Proof.left1 _ _ q131 _ q132 _ _ (@Cash.Proof.aj _ _ _ q132)
                                                                                    (@Cash.Proof.aj _ _ q131 _))
                                                                                  have q229 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q134 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q230 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q16 q6) q229
                                                                                  let q231 := Cash.Proof.leaf ⟨0, 1, 0⟩ q134
                                                                                  let q232 := Cash.Proof.node q131 q231
                                                                                  let q233 := Cash.Proof.leaf ⟨0, 1, 0⟩ q141
                                                                                  let q234 := Cash.Proof.node q233 q132
                                                                                  have q235 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q131 q231) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q232 q234)
                                                                                  have q237 := fun (q226 : q227 = q5) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q228 q230 q235) q226
                                                                                  have q239 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (NSA.Obj.El q2) q16) q230 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q231)
                                                                                  have q241 := fun (q238 : q227 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q239 q238
                                                                                  have q242 := And.right (@Cash.Rules.max_rule (NSA.Obj.El q2) q16 q5 0)
                                                                                  have q244 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q134 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q248 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL (NSA.Obj.El q2) q16 q141)
                                                                                  have q249 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q248 rfl
                                                                                  have q250 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL (NSA.Obj.El q2) q16 q20)
                                                                                  have q251 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q250 rfl
                                                                                  let q252 := Cash.Proof.pre q6 1 q141
                                                                                  let q253 := Cash.Proof.leaf ⟨1, 0, 0⟩ q252
                                                                                  let q254 := Cash.Proof.pre q6 1 q20
                                                                                  let q255 := Cash.Proof.leaf ⟨1, 0, 0⟩ q254
                                                                                  have q256 := Cash.Proof.mulR _ _ _ _ _ _ q249 q251 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q253 q255)
                                                                                  let q257 := Cash.Proof.leaf ⟨0, 1, 0⟩ q184
                                                                                  let q258 := Cash.Proof.node q253 q182
                                                                                  let q259 := Cash.Proof.node q257 q255
                                                                                  have q260 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q182 q253) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q257 q255) (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q258 q259)
                                                                                  have q261 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL (NSA.Obj.El q2) q16 q17)
                                                                                  have q262 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q261 rfl
                                                                                  let q263 := Cash.Proof.pre q6 1 q17
                                                                                  let q264 := Cash.Proof.leaf ⟨0, 1, 0⟩ q263
                                                                                  have q265 := Cash.Proof.mulL _ _ _ _ _ _ q169 q262 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q34 q264)
                                                                                  let q266 := Cash.Proof.node q264 q34
                                                                                  let q267 := Cash.Proof.node q258 q259
                                                                                  have q268 := Cash.Proof.mulR _ _ _ _ _ _ q265 (Cash.Proof.mulL _ _ _ _ _ _ q173 q256 q260) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q266 q267)
                                                                                  have q269 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q175 rfl
                                                                                  have q270 := Cash.Proof.mulL _ _ _ _ _ _ q269 q177 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q257 q182)
                                                                                  have q271 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB (Scale.R.val r) _ _ _ 1 1 q24) rfl
                                                                                  have q272 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q207 rfl
                                                                                  let q273 := Cash.Proof.leaf ⟨1, 0, 0⟩ q44
                                                                                  have q274 := Cash.Proof.mulR _ _ _ _ _ _ q271 q272 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q273 q201)
                                                                                  have q275 := Cash.Proof.mulR _ _ _ _ _ _ q195 q188 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q201 q36)
                                                                                  have q276 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q200 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                  have q277 := Cash.Proof.both _ _ _ _ _ _ _ q276 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q273 q36) (@Cash.Proof.aj _ _ _ _)
                                                                                  let q278 := Cash.Proof.node q182 q257
                                                                                  let q279 := Cash.Proof.leaf ⟨2, 0, 0⟩ q200
                                                                                  let q280 := Cash.Proof.node q273 q36
                                                                                  let q281 := Cash.Proof.node q279 q280
                                                                                  have q282 := Cash.Proof.mulR _ _ _ _ _ _ q270 (Cash.Proof.mulL _ _ _ _ _ _ q274 q275 q277) (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q278 q281)
                                                                                  let q283 := Cash.Proof.node q253 q219
                                                                                  have q284 := @Cash.Proof.left1 (NSA.Obj.El q2) _ q253 q182 q182 q219 q283 q38 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q253 q219)
                                                                                  have q285 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q184 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  let q286 := Cash.Proof.leaf ⟨0, 2, 0⟩ q184
                                                                                  have q287 := Cash.Proof.left0 _ _ _ _ _ q285 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q286 q255)
                                                                                  let q288 := Cash.Proof.node q286 q255
                                                                                  have q289 := Cash.Proof.both _ _ _ _ _ _ _ q284 q287 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q283 q288)
                                                                                  have q290 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q266 q281) (Cash.Proof.node q283 q288)
                                                                                  have q291 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q266 q281) q289 q290
                                                                                  have q293 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q200) rfl
                                                                                  have q294 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q44) rfl
                                                                                  have q295 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q35) rfl
                                                                                  let q296 := Cash.Proof.leaf ⟨0, 1, 0⟩ q35
                                                                                  have q297 := Cash.Proof.mulL _ _ _ _ _ _ q294 q295 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q210 q296)
                                                                                  let q298 := Cash.Proof.leaf ⟨0, 2, 0⟩ q200
                                                                                  let q299 := Cash.Proof.node q210 q296
                                                                                  have q300 := Cash.Proof.mulL _ _ _ _ _ _ q293 q297 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q298 q299)
                                                                                  have q301 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q263) (@Eq.refl Bool true)
                                                                                  have q302 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q33) rfl
                                                                                  let q303 := Cash.Proof.leaf ⟨1, 0, 0⟩ q263
                                                                                  let q304 := Cash.Proof.leaf ⟨0, 1, 0⟩ q33
                                                                                  have q305 := Cash.Proof.mulL _ _ _ _ _ _ q301 q302 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q303 q304)
                                                                                  let q306 := Cash.Proof.node q303 q304
                                                                                  let q307 := Cash.Proof.node q298 q299
                                                                                  have q308 := Cash.Proof.mulL _ _ _ _ _ _ q305 q300 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q306 q307)
                                                                                  have q309 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q252) (@Eq.refl Bool true)
                                                                                  have q310 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q37) rfl
                                                                                  let q311 := Cash.Proof.leaf ⟨0, 1, 0⟩ q252
                                                                                  let q312 := Cash.Proof.leaf ⟨2, 0, 0⟩ q37
                                                                                  have q313 := Cash.Proof.mulL _ _ _ _ _ _ q309 q310 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q311 q312)
                                                                                  have q314 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q184) rfl
                                                                                  have q315 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q254) (@Eq.refl Bool true)
                                                                                  let q316 := Cash.Proof.leaf ⟨2, 0, 0⟩ q184
                                                                                  let q317 := Cash.Proof.leaf ⟨0, 1, 0⟩ q254
                                                                                  have q318 := Cash.Proof.mulL _ _ _ _ _ _ q314 q315 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q316 q317)
                                                                                  let q319 := Cash.Proof.node q311 q312
                                                                                  let q320 := Cash.Proof.node q316 q317
                                                                                  have q321 := Cash.Proof.mulL _ _ _ _ _ _ q313 q318 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q319 q320)
                                                                                  have q322 := Cash.Proof.mulL _ _ _ _ _ _ q308 q321 (@Cash.Proof.aj _ _ _ _)
                                                                                  have q323 := Cash.Proof.normNeg _ _ _ q149 (@Cash.Proof.both _ _ q131 _ q22 _ _ _ _ q18 (@Cash.Proof.both _ _ q145 q132 q233 q21 _ _ _ q142
                                                                                    (@Cash.Proof.cLeaf _ _ q20 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)) (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z))
                                                                                  have q324 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q16 q10) q323 (@Cash.Proof.right1 _ _ q22 _ q138 _ _
                                                                                    (@Cash.Proof.right1 _ _ q233 q21 q138 _ _ (@Cash.Proof.aj _ _ q138 q21) (@Cash.Proof.aj _ _ q233 _)) (@Cash.Proof.aj _ _ q22 _))
                                                                                  have q325 := And.left (@Cash.Rules.max_rule (NSA.Obj.El q2) q16 q9 0)
                                                                                  have q326 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q324 q325
                                                                                  have q327 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preB qi2 _ _ _ 1 1 q24) rfl
                                                                                  have q328 := Cash.Proof.preR q10 _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q17)
                                                                                  have q329 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q328 rfl
                                                                                  have q330 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 rfl
                                                                                  let q331 := Cash.Proof.leaf ⟨1, 0, 0⟩ q180
                                                                                  let q332 := Cash.Proof.leaf ⟨1, 0, 0⟩ q37
                                                                                  have q333 := Cash.Proof.mulR _ _ _ _ _ _ q329 q330 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q331 q332)
                                                                                  let q334 := Cash.Proof.node q331 q332
                                                                                  have q335 := Cash.Proof.mulR _ _ _ _ _ _ q171 q333 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q257 q334)
                                                                                  have q336 := Cash.Proof.mulR _ _ _ _ _ _ q327 q335 (@Cash.Proof.aj _ _ q304 _)
                                                                                  have q337 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q29 rfl
                                                                                  have q338 := Cash.Proof.preR q10 _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q20)
                                                                                  have q339 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q338 rfl
                                                                                  have q340 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preB qi1 _ _ _ 1 1 q24) rfl
                                                                                  let q341 := Cash.Proof.leaf ⟨0, 1, 0⟩ q191
                                                                                  have q342 := Cash.Proof.mulR _ _ _ _ _ _ q339 q340 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q341 q296)
                                                                                  have q343 := Cash.Proof.mulR _ _ _ _ _ _ q195 q342 (@Cash.Proof.aj _ _ q201 _)
                                                                                  have q344 := Cash.Proof.mulR _ _ _ _ _ _ q337 q343 (@Cash.Proof.ajs _ _ q332 _)
                                                                                  let q345 := Cash.Proof.node q341 q296
                                                                                  let q346 := Cash.Proof.node q201 q345
                                                                                  have q347 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q37 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                  let q348 := Cash.Proof.node q331 q312
                                                                                  have q349 := @Cash.Proof.left1 (NSA.Obj.El q2) _ q331 q332 q332 q312 q348 q347 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q331 q312)
                                                                                  have q350 := Cash.Proof.left0 _ _ _ _ _ q349 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q348 q257)
                                                                                  have q351 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q304 q346) (Cash.Proof.node q348 q257)
                                                                                  have q352 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q304 q346) q350 q351
                                                                                  have q354 := @Cash.Proof.hpos (NSA.Obj.El q2) q16 (⟨2, 0, 0⟩) rfl
                                                                                  have q355 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q33) rfl
                                                                                  have q356 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q200) rfl
                                                                                  have q357 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q191) (@Eq.refl Bool true)
                                                                                  have q358 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q35) rfl
                                                                                  let q359 := Cash.Proof.leaf ⟨0, 2, 0⟩ q191
                                                                                  have q360 := Cash.Proof.mulL _ _ _ _ _ _ q357 q358 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q359 q115)
                                                                                  let q361 := Cash.Proof.node q359 q115
                                                                                  have q362 := Cash.Proof.mulL _ _ _ _ _ _ q356 q360 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q279 q361)
                                                                                  have q363 := Cash.Proof.mulL _ _ _ _ _ _ q355 q362 (@Cash.Proof.aj _ _ q112 _)
                                                                                  have q364 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q184) rfl
                                                                                  have q365 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q180) (@Eq.refl Bool true)
                                                                                  have q366 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q37) rfl
                                                                                  let q367 := Cash.Proof.leaf ⟨2, 0, 0⟩ q180
                                                                                  have q368 := Cash.Proof.mulL _ _ _ _ _ _ q365 q366 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q367 q125)
                                                                                  let q369 := Cash.Proof.node q367 q125
                                                                                  have q370 := Cash.Proof.mulL _ _ _ _ _ _ q368 q364 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q369 q286)
                                                                                  have q371 := Cash.Proof.mulL _ _ _ _ _ _ q363 q370 (@Cash.Proof.aj _ _ _ _)
                                                                                  have q374 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q200 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                  have q375 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q35 (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨0, 3, 0⟩) rfl
                                                                                  let q376 := Cash.Proof.leaf ⟨0, 3, 0⟩ q35
                                                                                  let q377 := Cash.Proof.node q359 q376
                                                                                  have q378 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q359 q115 q296 q376 q377 q375 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q359 q376)
                                                                                  have q379 := Cash.Proof.left1 _ _ _ _ _ q378 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q210 q377)
                                                                                  let q380 := Cash.Proof.node q210 q377
                                                                                  have q381 := Cash.Proof.both _ _ _ _ _ _ _ q374 q379 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q380)
                                                                                  have q382 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q33 (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨0, 3, 0⟩) rfl
                                                                                  let q383 := Cash.Proof.node q303 q74
                                                                                  let q384 := Cash.Proof.leaf ⟨0, 3, 0⟩ q33
                                                                                  have q385 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q303 q74) q382 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q383 q384)
                                                                                  let q386 := Cash.Proof.node q383 q384
                                                                                  have q387 := Cash.Proof.both _ _ _ _ _ _ _ q385 q381 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q386 q380)
                                                                                  have q388 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q184 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  have q389 := @Cash.Proof.left0 (NSA.Obj.El q2) _ q316 q317 q286 Cash.Proof.z q317 q388 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q317)
                                                                                  have q390 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q37 (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                                                                  let q391 := Cash.Proof.leaf ⟨6, 0, 0⟩ q37
                                                                                  have q392 := Cash.Proof.right1 _ _ _ _ _ q390 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q367 q391)
                                                                                  let q393 := Cash.Proof.node q367 q391
                                                                                  have q394 := Cash.Proof.left1 _ _ _ _ _ q392 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q311 q393)
                                                                                  let q395 := Cash.Proof.node q311 q393
                                                                                  have q396 := Cash.Proof.both _ _ _ _ _ _ _ q394 q389 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q395 q317)
                                                                                  have q397 := Cash.Proof.both _ _ _ _ _ _ _ q387 q396 (@Cash.Proof.aj _ _ _ _)
                                                                                  let q399 := Cash.Proof.node q65 q377
                                                                                  have q400 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q65 q377) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q210 q399)
                                                                                  let q401 := Cash.Proof.node q210 q399
                                                                                  have q402 := Cash.Proof.right1 _ _ _ _ _ q400 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q386 q401)
                                                                                  have q403 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q386 q401) (Cash.Proof.node q395 q317)
                                                                                  have q405 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (NSA.Obj.El q2) q16) (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q406 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q16 q10) q405 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q138)
                                                                                  have q407 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q406 (And.left q163)
                                                                                  have q408 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q178 rfl
                                                                                  have q409 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q196 rfl
                                                                                  have q410 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q189 rfl
                                                                                  let q411 := Cash.Proof.node q192 q76
                                                                                  have q412 := @Cash.Proof.mulR (NSA.Obj.El q2) _ q138 q21 q138 q76 q192 q411 q72 q410 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q76 q192)
                                                                                  let q413 := Cash.Proof.leaf ⟨0, 1, 0⟩ q198
                                                                                  have q414 := Cash.Proof.mulR _ _ _ _ _ _ q409 q412 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q413 q411)
                                                                                  have q415 := @Cash.Proof.ajs (NSA.Obj.El q2) q16 q181 (Cash.Proof.node q413 q411)
                                                                                  have q416 := Cash.Proof.hmul _ _ _ _ _ q407 q326 (Cash.Proof.mulR _ _ _ _ _ _ q408 q414 q415)
                                                                                  have q417 := Cash.Proof.right0 _ _ _ _ _ q83 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q52)
                                                                                  let q418 := Cash.Proof.node q192 q52
                                                                                  have q419 := @Cash.Proof.left1 (NSA.Obj.El q2) _ q192 q76 q92 q52 q418 q417 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q192 q52)
                                                                                  have q420 := Cash.Proof.right1 _ _ _ _ _ q419 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q91 q418)
                                                                                  let q421 := Cash.Proof.node q91 q418
                                                                                  have q422 := Cash.Proof.right1 _ _ _ _ _ q420 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q51 q421)
                                                                                  let q423 := Cash.Proof.node q51 q421
                                                                                  have q424 := Cash.Proof.left1 _ _ _ _ _ q422 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q413 q423)
                                                                                  let q425 := Cash.Proof.node q413 q423
                                                                                  have q426 := Cash.Proof.right1 _ _ _ _ _ q424 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q96 q425)
                                                                                  let q427 := Cash.Proof.node q181 q100
                                                                                  have q428 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q96 q425) q427
                                                                                  have q429 := Cash.Proof.both _ _ _ _ _ _ _ q426 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q181 q100) q428
                                                                                  have q431 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q16 q6) q405 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q135)
                                                                                  have q432 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q431 (And.left q242)
                                                                                  have q433 := Cash.Proof.normNeg _ _ _ q228 (@Cash.Proof.both _ _ q131 q234 q22 _ _ _ _ q18 (@Cash.Proof.both _ _ q233 q132 q145 q21 _ _ _ q143
                                                                                    (@Cash.Proof.cLeaf _ _ q20 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)) (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z))
                                                                                  have q434 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q16 q6) q433 (@Cash.Proof.right0 _ _ q22 _ q135 _ _
                                                                                    (@Cash.Proof.ajs _ _ q135 q22) (@Cash.Proof.aj _ _ _ _))
                                                                                  have q435 := And.left (@Cash.Rules.max_rule (NSA.Obj.El q2) q16 q5 0)
                                                                                  have q436 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q434 q435
                                                                                  have q437 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q261 rfl
                                                                                  have q438 := @Cash.Proof.mulR (NSA.Obj.El q2) _ q22 q135 q135 q264 q67 (Cash.Proof.node q264 q67) q437 q63 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q264 q67)
                                                                                  have q439 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q248 rfl
                                                                                  have q440 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q250 rfl
                                                                                  let q441 := Cash.Proof.node q253 q255
                                                                                  have q442 := @Cash.Proof.mulR (NSA.Obj.El q2) _ q145 q21 q135 q253 q255 q441 q439 q440 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q253 q255)
                                                                                  have q443 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q264 q67) q441
                                                                                  have q444 := Cash.Proof.hmul _ _ _ _ _ q432 q436 (Cash.Proof.mulR _ _ _ _ _ _ q438 q442 q443)
                                                                                  have q445 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q66 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q446 := Cash.Proof.left1 _ _ _ _ _ q445 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q54)
                                                                                  let q447 := Cash.Proof.node q264 q87
                                                                                  have q448 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q87 q264) q446 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q447 q54)
                                                                                  let q449 := Cash.Proof.node q447 q54
                                                                                  have q450 := Cash.Proof.left0 _ _ _ _ _ q448 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q449 q425)
                                                                                  let q451 := Cash.Proof.node q253 q427
                                                                                  have q452 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q427 q253) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q451 q255)
                                                                                  have q453 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q449 q425) (Cash.Proof.node q451 q255)
                                                                                  have q455 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q263 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q456 := @Cash.Proof.both (NSA.Obj.El q2) _ q303 q74 q264 q87 Cash.Proof.z Cash.Proof.z Cash.Proof.z q455 q79 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q457 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q33 (⟨0, 3, 0⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q458 := @Cash.Proof.both (NSA.Obj.El q2) _ q383 q384 q447 q54 Cash.Proof.z q304 q304 q456 q457 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q304)
                                                                                  have q459 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q44 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q460 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q191 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q461 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q35 (⟨0, 3, 0⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q462 := @Cash.Proof.both (NSA.Obj.El q2) _ q359 q376 q192 q52 q341 q296 q345 q460 q461 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q341 q296)
                                                                                  have q463 := @Cash.Proof.both (NSA.Obj.El q2) _ q65 q377 q91 q418 Cash.Proof.z q345 q345 q82 q462 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q345)
                                                                                  let q464 := Cash.Proof.node q273 q345
                                                                                  have q465 := @Cash.Proof.both (NSA.Obj.El q2) _ q210 q399 q51 q421 q273 q345 q464 q459 q463 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q273 q345)
                                                                                  have q466 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q413 q423 q401 q464 (Cash.Proof.node q413 q464) q465 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q413 q464)
                                                                                  have q467 := @Cash.Proof.aj (NSA.Obj.El q2) q16 q304 (Cash.Proof.node q413 q464)
                                                                                  have q468 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q252 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q469 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q180 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q470 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q37 (⟨6, 0, 0⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                  have q471 := @Cash.Proof.both (NSA.Obj.El q2) _ q367 q391 q181 q100 q331 q312 q348 q469 q470 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q331 q312)
                                                                                  have q472 := @Cash.Proof.both (NSA.Obj.El q2) _ q311 q393 q253 q427 Cash.Proof.z q348 q348 q468 q471 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q348)
                                                                                  have q473 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q254 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q474 := @Cash.Proof.both (NSA.Obj.El q2) _ q395 q317 q451 q255 q348 Cash.Proof.z q348 q472 q473 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q348)
                                                                                  have q475 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q458 q466 q467) q474 (@Cash.Proof.aj _ _ _ q348)
                                                                                  have q477 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q478 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q198 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q479 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q480 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q191 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q481 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q482 := @Cash.Proof.both (NSA.Obj.El q2) _ q192 q36 q341 q296 Cash.Proof.z Cash.Proof.z Cash.Proof.z q480 q481 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q483 := @Cash.Proof.both (NSA.Obj.El q2) _ q210 q204 q273 q345 Cash.Proof.z Cash.Proof.z Cash.Proof.z q479 q482 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q484 := @Cash.Proof.both (NSA.Obj.El q2) _ q199 q214 q413 q464 Cash.Proof.z Cash.Proof.z Cash.Proof.z q478 q483 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q485 := Cash.Proof.both _ _ _ _ _ _ _ q477 q484 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q486 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q180 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q487 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q37 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                  have q488 := @Cash.Proof.both (NSA.Obj.El q2) _ q181 q219 q331 q312 Cash.Proof.z Cash.Proof.z Cash.Proof.z q486 q487 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q489 := @Cash.Proof.both (NSA.Obj.El q2) _ (Cash.Proof.node q34 q217) q221 (Cash.Proof.node q304
                                                                                    (Cash.Proof.node q413 q464)) q348 Cash.Proof.z Cash.Proof.z Cash.Proof.z q485 q488 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q493 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q170 rfl
                                                                                  have q494 := Cash.Proof.preR q4 _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q17)
                                                                                  have q495 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q494 rfl
                                                                                  let q496 := Cash.Proof.pre q4 1 q17
                                                                                  let q497 := Cash.Proof.leaf ⟨1, 0, 0⟩ q496
                                                                                  have q498 := Cash.Proof.mulR _ _ _ _ _ _ q495 q172 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q497 q182)
                                                                                  let q499 := Cash.Proof.node q182 q497
                                                                                  have q500 := Cash.Proof.mulR _ _ _ _ _ _ q493 q498 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q185 q499)
                                                                                  have q501 := Cash.Proof.mulR _ _ _ _ _ _ q169 q500 (@Cash.Proof.aj _ _ q34 _)
                                                                                  have q502 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL (NSA.Obj.El q2) q16 q17)
                                                                                  have q503 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q502 rfl
                                                                                  have q504 := Cash.Proof.mulL _ _ _ _ _ _ q503 q177 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q497 q182)
                                                                                  have q505 := Cash.Proof.mulL _ _ _ _ _ _ q176 q504 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q185 q499)
                                                                                  have q506 := Cash.Proof.preR q4 _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q141)
                                                                                  have q507 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q506 rfl
                                                                                  let q508 := Cash.Proof.pre q4 1 q141
                                                                                  let q509 := Cash.Proof.leaf ⟨1, 0, 0⟩ q508
                                                                                  have q510 := Cash.Proof.mulR _ _ _ _ _ _ q507 q208 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q509 q212)
                                                                                  let q511 := Cash.Proof.node q212 q509
                                                                                  have q512 := Cash.Proof.mulR _ _ _ _ _ _ q42 q510 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q273 q511)
                                                                                  have q513 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL (NSA.Obj.El q2) q16 q20)
                                                                                  have q514 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q513 rfl
                                                                                  let q515 := Cash.Proof.pre q4 1 q20
                                                                                  let q516 := Cash.Proof.leaf ⟨0, 1, 0⟩ q515
                                                                                  have q517 := Cash.Proof.mulR _ _ _ _ _ _ q61 q514 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q65 q516)
                                                                                  have q518 := Cash.Proof.preR q4 _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q20)
                                                                                  have q519 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q518 rfl
                                                                                  have q520 := Cash.Proof.mulR _ _ _ _ _ _ q519 q188 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q516 q36)
                                                                                  have q521 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q515 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  let q522 := Cash.Proof.node q65 q36
                                                                                  let q523 := Cash.Proof.leaf ⟨0, 2, 0⟩ q515
                                                                                  have q524 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q65 q36) q521 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q522 q523)
                                                                                  have q525 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q194 rfl
                                                                                  have q526 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL (NSA.Obj.El q2) q16 q141)
                                                                                  have q527 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q526 rfl
                                                                                  have q528 := Cash.Proof.mulL _ _ _ _ _ _ q527 q525 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q509 q212)
                                                                                  let q529 := Cash.Proof.node q522 q523
                                                                                  have q530 := Cash.Proof.mulR _ _ _ _ _ _ q528 (Cash.Proof.mulL _ _ _ _ _ _ q517 q520 q524) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q511 q529)
                                                                                  have q531 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q200 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  have q532 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q508 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                  let q533 := Cash.Proof.leaf ⟨2, 0, 0⟩ q508
                                                                                  have q534 := Cash.Proof.both _ _ _ _ _ _ _ q531 q532 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q298 q533)
                                                                                  let q535 := Cash.Proof.node q298 q533
                                                                                  let q536 := Cash.Proof.node q273 q529
                                                                                  have q537 := Cash.Proof.both _ _ _ _ _ _ _ q534 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q273 q529) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q535 q536)
                                                                                  have q538 := Cash.Proof.mulR _ _ _ _ _ _ q505 (Cash.Proof.mulL _ _ _ _ _ _ q512 q530 q537) (@Cash.Proof.ajs _ _ _ _)
                                                                                  let q539 := Cash.Proof.node q535 q536
                                                                                  have q540 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q184 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                  have q541 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q496 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                  let q542 := Cash.Proof.leaf ⟨2, 0, 0⟩ q496
                                                                                  have q543 := Cash.Proof.both _ _ _ _ _ _ _ q38 q541 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q219 q542)
                                                                                  let q544 := Cash.Proof.node q219 q542
                                                                                  have q545 := Cash.Proof.both _ _ _ _ _ _ _ q543 q540 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q544 q316)
                                                                                  let q546 := Cash.Proof.node q544 q316
                                                                                  have q547 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q34 q539) q546
                                                                                  have q548 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q34 q539) q545 q547
                                                                                  have q549 := Cash.Proof.hsq _ _ (Cash.Proof.mulL _ _ _ _ _ _ q501 q538 q548)
                                                                                  have q550 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q178 rfl
                                                                                  have q551 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q196 rfl
                                                                                  have q552 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q189 rfl
                                                                                  have q553 := Cash.Proof.preR q4 _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q137)
                                                                                  have q554 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q553 rfl
                                                                                  let q555 := Cash.Proof.pre q4 1 q137
                                                                                  let q556 := Cash.Proof.leaf ⟨1, 0, 0⟩ q555
                                                                                  have q557 := Cash.Proof.mulR _ _ _ _ _ _ q554 q552 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q556 q341)
                                                                                  let q558 := Cash.Proof.node q341 q556
                                                                                  have q559 := Cash.Proof.mulR _ _ _ _ _ _ q551 q557 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q199 q558)
                                                                                  have q560 := @Cash.Proof.ajs (NSA.Obj.El q2) q16 q331 (Cash.Proof.node q199 q558)
                                                                                  have q562 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q198) (@Eq.refl Bool true)
                                                                                  have q563 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q191) rfl
                                                                                  have q564 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q555) (@Eq.refl Bool true)
                                                                                  let q565 := Cash.Proof.leaf ⟨2, 0, 0⟩ q191
                                                                                  let q566 := Cash.Proof.leaf ⟨0, 2, 0⟩ q555
                                                                                  have q567 := Cash.Proof.mulL _ _ _ _ _ _ q563 q564 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q565 q566)
                                                                                  let q568 := Cash.Proof.leaf ⟨0, 2, 0⟩ q198
                                                                                  let q569 := Cash.Proof.node q565 q566
                                                                                  have q570 := Cash.Proof.mulL _ _ _ _ _ _ q562 q567 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q568 q569)
                                                                                  have q571 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q180) rfl
                                                                                  let q572 := Cash.Proof.leaf ⟨0, 2, 0⟩ q180
                                                                                  have q573 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q568 q569) q572
                                                                                  have q575 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub _ _ _ qi2 _ q22 _ (@Cash.Proof.normAdd _ _ qi1 _ q21 q233 _ (@Cash.Proof.normAtom
                                                                                    (NSA.Obj.El q2) q16 qi1) (Cash.Proof.normNeg _ _ _ q41 q142) (@Cash.Proof.ajs _ _ q21 q233)) q19 (@Cash.Proof.ajs _ _ _ q22))
                                                                                    (@Cash.Proof.both _ _ q22 _ q131 _ _ _ _ (@Cash.Proof.cLeaf _ _ q17 _ _ (@Eq.refl Bool true)) (@Cash.Proof.both _ _ q233 q21 q145 q132 _ _ _ q143 q147
                                                                                    (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)) (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z))
                                                                                  have q576 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q16 q4) q575 (@Cash.Proof.right1 _ _ q131 _ _ _ _
                                                                                    (@Cash.Proof.right1 _ _ q145 q132 _ _ _ (@Cash.Proof.aj _ _ _ q132) (@Cash.Proof.aj _ _ q145 _)) (@Cash.Proof.aj _ _ q131 _))
                                                                                  have q577 := And.left (@Cash.Rules.max_rule (NSA.Obj.El q2) q16 q3 0)
                                                                                  have q578 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q576 q577
                                                                                  have q579 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preB qi2 _ _ _ 1 1 q24) rfl
                                                                                  have q580 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q170 rfl
                                                                                  have q581 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q26 rfl
                                                                                  have q582 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q494 rfl
                                                                                  let q583 := Cash.Proof.leaf ⟨0, 1, 0⟩ q496
                                                                                  have q584 := Cash.Proof.mulR _ _ _ _ _ _ q582 q581 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q583 q332)
                                                                                  let q585 := Cash.Proof.node q332 q583
                                                                                  have q586 := Cash.Proof.mulR _ _ _ _ _ _ q580 q584 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q257 q585)
                                                                                  let q587 := Cash.Proof.node q585 q257
                                                                                  have q588 := Cash.Proof.mulR _ _ _ _ _ _ q579 q586 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q304 q587)
                                                                                  have q589 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q194 rfl
                                                                                  have q590 := Cash.Proof.mulL _ _ _ _ _ _ q551 q589 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q199 q201)
                                                                                  have q591 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preB qi1 _ _ _ 1 1 q24) rfl
                                                                                  have q592 := Cash.Proof.mulL _ _ _ _ _ _ q552 q591 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q341 q296)
                                                                                  have q593 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q518 rfl
                                                                                  let q594 := Cash.Proof.leaf ⟨1, 0, 0⟩ q515
                                                                                  have q595 := Cash.Proof.mulL _ _ _ _ _ _ q554 q593 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q556 q594)
                                                                                  let q596 := Cash.Proof.node q556 q594
                                                                                  have q597 := Cash.Proof.mulR _ _ _ _ _ _ q595 q592 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q596 q345)
                                                                                  let q598 := Cash.Proof.node q345 q596
                                                                                  have q599 := Cash.Proof.mulR _ _ _ _ _ _ q590 q597 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q203 q598)
                                                                                  let q600 := Cash.Proof.node q199 q279
                                                                                  have q601 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q199 q201 q201 q279 q600 q276 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q199 q279)
                                                                                  let q602 := Cash.Proof.leaf ⟨0, 1, 0⟩ q508
                                                                                  have q603 := Cash.Proof.left0 _ _ _ _ _ q601 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q600 q602)
                                                                                  let q604 := Cash.Proof.node q600 q602
                                                                                  let q605 := Cash.Proof.node q210 q598
                                                                                  have q606 := Cash.Proof.both _ _ _ _ _ _ _ q603 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q210 q598) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q604 q605)
                                                                                  have q607 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preB (Scale.R.val r) _ _ _ 1 1 q24) rfl
                                                                                  have q608 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q506 rfl
                                                                                  have q609 := Cash.Proof.mulR _ _ _ _ _ _ q608 q272 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q602 q201)
                                                                                  let q610 := Cash.Proof.node q201 q602
                                                                                  have q611 := Cash.Proof.mulR _ _ _ _ _ _ q607 q609 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q210 q610)
                                                                                  have q612 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 rfl
                                                                                  have q613 := Cash.Proof.mulL _ _ _ _ _ _ q550 q612 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q331 q332)
                                                                                  have q614 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q233 (Cash.Proof.node q138 q21) q131 q257 q334 (Cash.Proof.node q334 q257) q269 q613 (@Cash.Proof.ajs
                                                                                    (NSA.Obj.El q2) q16 q257 q334)
                                                                                  let q615 := Cash.Proof.node q604 q605
                                                                                  have q616 := @Cash.Proof.ajs (NSA.Obj.El q2) q16 (Cash.Proof.node q334 q257) q615
                                                                                  have q617 := Cash.Proof.mulR _ _ _ _ _ _ q614 (Cash.Proof.mulL _ _ _ _ _ _ q611 q599 q606) q616
                                                                                  have q618 := Cash.Proof.right1 _ _ _ _ _ q347 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q331 q312)
                                                                                  let q619 := Cash.Proof.node q348 q583
                                                                                  have q620 := @Cash.Proof.left0 (NSA.Obj.El q2) _ q332 q583 q334 q348 q619 q618 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q348 q583)
                                                                                  have q621 := Cash.Proof.both _ _ _ _ _ _ _ q620 q285 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q619 q286)
                                                                                  have q622 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q304 q615) (Cash.Proof.node q619 q286)
                                                                                  have q623 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q304 q615) q621 q622
                                                                                  have q624 := Cash.Proof.hmul _ _ _ _ _ q326 q578 (Cash.Proof.mulL _ _ _ _ _ _ q588 q617 q623)
                                                                                  have q625 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q44) rfl
                                                                                  have q626 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q555) rfl
                                                                                  have q627 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q515) (@Eq.refl Bool true)
                                                                                  let q628 := Cash.Proof.leaf ⟨2, 0, 0⟩ q555
                                                                                  let q629 := Cash.Proof.leaf ⟨2, 0, 0⟩ q515
                                                                                  have q630 := Cash.Proof.mulL _ _ _ _ _ _ q626 q627 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q628 q629)
                                                                                  let q631 := Cash.Proof.node q628 q629
                                                                                  have q632 := Cash.Proof.mulL _ _ _ _ _ _ q360 q630 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q361 q631)
                                                                                  have q633 := Cash.Proof.mulL _ _ _ _ _ _ q625 q632 (@Cash.Proof.aj _ _ q118 _)
                                                                                  have q634 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q508) (@Eq.refl Bool true)
                                                                                  have q635 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q198) rfl
                                                                                  have q636 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q200) rfl
                                                                                  let q637 := Cash.Proof.leaf ⟨2, 0, 0⟩ q198
                                                                                  let q638 := Cash.Proof.leaf ⟨4, 0, 0⟩ q200
                                                                                  have q639 := Cash.Proof.mulL _ _ _ _ _ _ q635 q636 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q637 q638)
                                                                                  let q640 := Cash.Proof.node q637 q638
                                                                                  let q641 := Cash.Proof.leaf ⟨0, 2, 0⟩ q508
                                                                                  have q642 := Cash.Proof.mulL _ _ _ _ _ _ q639 q634 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q640 q641)
                                                                                  have q643 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q640 q641) (Cash.Proof.node q118 (Cash.Proof.node q361 q631))
                                                                                  have q644 := Cash.Proof.mulL _ _ _ _ _ _ q355 (Cash.Proof.mulL _ _ _ _ _ _ q642 q633 q643) (@Cash.Proof.aj _ _ q112 _)
                                                                                  have q645 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q184) rfl
                                                                                  have q646 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q496) (@Eq.refl Bool true)
                                                                                  let q647 := Cash.Proof.leaf ⟨0, 2, 0⟩ q496
                                                                                  have q648 := Cash.Proof.mulL _ _ _ _ _ _ q368 q646 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q369 q647)
                                                                                  let q649 := Cash.Proof.leaf ⟨0, 4, 0⟩ q184
                                                                                  have q650 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q369 q647) q649
                                                                                  have q651 := Cash.Proof.mulL _ _ _ _ _ _ q644 (Cash.Proof.mulL _ _ _ _ _ _ q648 q645 q650) (@Cash.Proof.aj _ _ _ _)
                                                                                  have q652 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q624 q354 q651
                                                                                  have q653 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q191 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  have q654 := @Cash.Proof.right0 (NSA.Obj.El q2) _ q359 q115 q565 Cash.Proof.z q115 q653 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q115)
                                                                                  have q655 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q555 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                  have q656 := @Cash.Proof.right0 (NSA.Obj.El q2) _ q628 q629 q566 Cash.Proof.z q629 q655 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q629)
                                                                                  let q657 := Cash.Proof.node q115 q629
                                                                                  have q658 := @Cash.Proof.both (NSA.Obj.El q2) _ q565 q566 q361 q631 q115 q629 q657 q654 q656 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q115 q629)
                                                                                  have q659 := Cash.Proof.right1 _ _ _ _ _ q658 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q118 q657)
                                                                                  have q660 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q198 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                  have q661 := @Cash.Proof.right0 (NSA.Obj.El q2) _ q637 q638 q568 Cash.Proof.z q638 q660 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q638)
                                                                                  let q662 := Cash.Proof.node q638 q641
                                                                                  have q663 := @Cash.Proof.right0 (NSA.Obj.El q2) _ q640 q641 q568 q638 q662 q661 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q638 q641)
                                                                                  let q664 := Cash.Proof.node q118 q657
                                                                                  have q665 := Cash.Proof.both _ _ _ _ _ _ _ q663 q659 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q662 q664)
                                                                                  have q666 := @Cash.Proof.aj (NSA.Obj.El q2) q16 q112 (Cash.Proof.node q662 q664)
                                                                                  have q667 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q180 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                  have q668 := @Cash.Proof.right0 (NSA.Obj.El q2) _ q367 q125 q572 Cash.Proof.z q125 q667 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q125)
                                                                                  let q669 := Cash.Proof.node q125 q647
                                                                                  have q670 := @Cash.Proof.right0 (NSA.Obj.El q2) _ q369 q647 q572 q125 q669 q668 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q125 q647)
                                                                                  have q671 := Cash.Proof.right0 _ _ _ _ _ q670 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q669 q649)
                                                                                  have q672 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q665 q666) q671 (@Cash.Proof.aj _ _ _ _)
                                                                                  let q674 := Cash.Proof.node q383 q304
                                                                                  have q675 := @Cash.Proof.left0 (NSA.Obj.El q2) _ q303 q304 q74 q383 q674 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q303 q74) (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q383 q304)
                                                                                  have q676 := Cash.Proof.left0 _ _ _ _ _ q675 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q674 q307)
                                                                                  let q677 := Cash.Proof.node q319 q320
                                                                                  have q678 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q674 q307) q677
                                                                                  have q680 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q33 (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨0, 3, 0⟩) rfl
                                                                                  have q681 := Cash.Proof.right1 _ _ _ _ _ q680 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q383 q384)
                                                                                  have q682 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q200 (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                  let q683 := Cash.Proof.node q279 q641
                                                                                  have q684 := @Cash.Proof.left0 (NSA.Obj.El q2) _ q638 q641 q298 q279 q683 q682 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q279 q641)
                                                                                  have q685 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q44 (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨0, 3, 0⟩) rfl
                                                                                  have q686 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q35 (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨0, 3, 0⟩) rfl
                                                                                  let q687 := Cash.Proof.node q376 q629
                                                                                  have q688 := @Cash.Proof.left0 (NSA.Obj.El q2) _ q115 q629 q296 q376 q687 q686 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q376 q629)
                                                                                  let q689 := Cash.Proof.leaf ⟨0, 3, 0⟩ q44
                                                                                  have q690 := Cash.Proof.both _ _ _ _ _ _ _ q685 q688 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q689 q687)
                                                                                  let q691 := Cash.Proof.node q689 q687
                                                                                  have q692 := Cash.Proof.both _ _ _ _ _ _ _ q684 q690 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q683 q691)
                                                                                  have q693 := @Cash.Proof.aj (NSA.Obj.El q2) q16 q386 (Cash.Proof.node q683 q691)
                                                                                  have q694 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q37 (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                                                                  let q695 := Cash.Proof.node q391 q647
                                                                                  have q696 := @Cash.Proof.left0 (NSA.Obj.El q2) _ q125 q647 q312 q391 q695 q694 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q391 q647)
                                                                                  have q697 := Cash.Proof.right1 _ _ _ _ _ q696 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q311 q695)
                                                                                  have q698 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q184 (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  have q699 := @Cash.Proof.right0 (NSA.Obj.El q2) _ q316 q317 q649 q286 (Cash.Proof.node q286 q317) q698 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q286 q317)
                                                                                  have q700 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q311 q695) (Cash.Proof.node q286 q317)
                                                                                  have q701 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q681 q692 q693) (Cash.Proof.both _ _ _ _ _ _ _ q697 q699 q700)
                                                                                    (@Cash.Proof.aj _ _ _ _)
                                                                                  have q703 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q75 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q704 := Cash.Proof.left0 _ _ _ _ _ q703 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q52)
                                                                                  let q705 := Cash.Proof.node q91 q52
                                                                                  have q706 := @Cash.Proof.left1 (NSA.Obj.El q2) _ q91 q92 q76 q52 q705 q704 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q91 q52)
                                                                                  have q707 := Cash.Proof.left1 _ _ _ _ _ q706 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q51 q705)
                                                                                  let q708 := Cash.Proof.node q51 q705
                                                                                  have q709 := Cash.Proof.left1 _ _ _ _ _ q707 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q96 q708)
                                                                                  have q710 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q96 q708) q100
                                                                                  have q713 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q44 (⟨0, 3, 0⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  let q714 := Cash.Proof.node q91 q296
                                                                                  have q715 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q91 q52 q376 q296 q714 q461 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q91 q296)
                                                                                  have q716 := Cash.Proof.left0 _ _ _ _ _ q715 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q714 q629)
                                                                                  let q717 := Cash.Proof.node q714 q629
                                                                                  have q718 := Cash.Proof.both _ _ _ _ _ _ _ q713 q716 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q210 q717)
                                                                                  have q719 := @Cash.Proof.aj (NSA.Obj.El q2) q16 q683 (Cash.Proof.node q210 q717)
                                                                                  have q720 := Cash.Proof.both _ _ _ _ _ _ _ q458 (Cash.Proof.left1 _ _ _ _ _ q718 q719) (@Cash.Proof.aj _ _ q304 _)
                                                                                  have q721 := @Cash.Proof.left1 (NSA.Obj.El q2) _ q286 q317 q255 Cash.Proof.z q286 q473 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q286)
                                                                                  let q722 := Cash.Proof.node q312 q647
                                                                                  have q723 := @Cash.Proof.left0 (NSA.Obj.El q2) _ q391 q647 q100 q312 q722 q470 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q312 q647)
                                                                                  have q724 := Cash.Proof.both _ _ _ _ _ _ _ q468 q723 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q722)
                                                                                  have q725 := Cash.Proof.both _ _ _ _ _ _ _ q724 q721 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q722 q286)
                                                                                  have q726 := Cash.Proof.both _ _ _ _ _ _ _ q720 q725 (@Cash.Proof.aj _ _ _ _)
                                                                                  have q728 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q508 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  have q729 := @Cash.Proof.both (NSA.Obj.El q2) _ q298 q533 q279 q641 Cash.Proof.z Cash.Proof.z Cash.Proof.z q374 q728 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q730 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q731 := Cash.Proof.both _ _ _ _ _ _ _ q82 q481 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q732 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q515 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                  have q733 := @Cash.Proof.both (NSA.Obj.El q2) _ q522 q523 q714 q629 Cash.Proof.z Cash.Proof.z Cash.Proof.z q731 q732 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q734 := @Cash.Proof.both (NSA.Obj.El q2) _ q273 q529 q210 q717 Cash.Proof.z Cash.Proof.z Cash.Proof.z q730 q733 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q735 := @Cash.Proof.both (NSA.Obj.El q2) _ q535 q536 q683 (Cash.Proof.node q210 q717) Cash.Proof.z Cash.Proof.z Cash.Proof.z q729 q734 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q736 := Cash.Proof.both _ _ _ _ _ _ _ q477 q735 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q737 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q496 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  have q738 := @Cash.Proof.both (NSA.Obj.El q2) _ q219 q542 q312 q647 Cash.Proof.z Cash.Proof.z Cash.Proof.z q487 q737 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q739 := @Cash.Proof.both (NSA.Obj.El q2) _ q544 q316 q722 q286 Cash.Proof.z Cash.Proof.z Cash.Proof.z q738 q388 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q740 := @Cash.Proof.both (NSA.Obj.El q2) _ (Cash.Proof.node q34 q539) q546 (Cash.Proof.node q304 (Cash.Proof.node q683 (Cash.Proof.node q210 q717)))
                                                                                    (Cash.Proof.node q722 q286) Cash.Proof.z Cash.Proof.z Cash.Proof.z q736 q739 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q746 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q261 rfl
                                                                                  let q747 := Cash.Proof.pre q8 1 Cash.Proof.eps
                                                                                  have q748 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL (NSA.Obj.El q2) q16 q747)
                                                                                  have q749 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q748 (@Eq.refl Bool true)
                                                                                  let q750 := Cash.Proof.pre q6 1 q747
                                                                                  let q751 := Cash.Proof.leaf ⟨1, 0, 0⟩ q750
                                                                                  have q752 := Cash.Proof.mulR _ _ _ _ _ _ q749 q746 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q751 q303)
                                                                                  have q753 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q248 rfl
                                                                                  have q754 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q250 rfl
                                                                                  let q755 := Cash.Proof.node q311 q317
                                                                                  have q756 := @Cash.Proof.mulR (NSA.Obj.El q2) _ q233 q132 q135 q311 q317 q755 q753 q754 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q311 q317)
                                                                                  have q757 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q303 q751) q755
                                                                                  have q759 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q252) rfl
                                                                                  have q760 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q254) rfl
                                                                                  have q761 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q311 q317 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q253 q255 q441 q759 q760 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q253 q255)
                                                                                  have q762 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q263) rfl
                                                                                  have q763 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q750) (@Eq.refl Bool true)
                                                                                  let q764 := Cash.Proof.leaf ⟨0, 1, 0⟩ q750
                                                                                  have q765 := Cash.Proof.mulL _ _ _ _ _ _ q762 q763 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q264 q764)
                                                                                  have q766 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q264 q764) q441
                                                                                  have q769 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub _ _ _ qi2 _ q22 _ (@Cash.Proof.normAdd _ _ qi1 _ q21 q145 _ (@Cash.Proof.normAtom
                                                                                    (NSA.Obj.El q2) q16 qi1) q144 (@Cash.Proof.ajs _ _ q21 q145)) q19 (@Cash.Proof.ajs _ _ _ q22)) (@Cash.Proof.both _ _ q22 _ q131 q234 _ _ _
                                                                                    (@Cash.Proof.cLeaf _ _ q17 _ _ (@Eq.refl Bool true)) (@Cash.Proof.both _ _ q145 q21 q233 q132 _ _ _ q142 q147 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)) (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z))
                                                                                  have q770 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q16 q8) q769 (@Cash.Proof.right0 _ _ q131 q234 _ _ _
                                                                                    (@Cash.Proof.aj _ _ _ q131) (@Cash.Proof.aj _ _ _ q234))
                                                                                  have q771 := And.left (@Cash.Rules.max_rule (NSA.Obj.El q2) q16 q7 0)
                                                                                  have q772 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q770 q771
                                                                                  have q773 := Cash.Proof.preR q6 _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q747)
                                                                                  have q774 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q773 rfl
                                                                                  have q775 := Cash.Proof.preL q8 _ _ _ 1 (@Cash.Proof.epsL (NSA.Obj.El q2) q16 q17)
                                                                                  have q776 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q775 rfl
                                                                                  let q777 := Cash.Proof.pre q8 1 q17
                                                                                  let q778 := Cash.Proof.leaf ⟨0, 1, 0⟩ q777
                                                                                  have q779 := Cash.Proof.mulR _ _ _ _ _ _ q776 q774 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q778 q751)
                                                                                  have q780 := Cash.Proof.preR q6 _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q17)
                                                                                  have q781 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q780 rfl
                                                                                  have q782 := @Cash.Proof.mulR (NSA.Obj.El q2) _ q22 q135 q131 q304 q303 q306 q327 q781 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q304 q303)
                                                                                  let q783 := Cash.Proof.node q751 q778
                                                                                  have q784 := Cash.Proof.mulL _ _ _ _ _ _ q779 q782 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q783 q306)
                                                                                  have q785 := Cash.Proof.preL q8 _ _ _ 1 (@Cash.Proof.epsL (NSA.Obj.El q2) q16 q141)
                                                                                  have q786 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q785 rfl
                                                                                  have q787 := Cash.Proof.preL q8 _ _ _ 1 (@Cash.Proof.epsL (NSA.Obj.El q2) q16 q20)
                                                                                  have q788 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q787 rfl
                                                                                  let q789 := Cash.Proof.pre q8 1 q141
                                                                                  let q790 := Cash.Proof.leaf ⟨1, 0, 0⟩ q789
                                                                                  let q791 := Cash.Proof.pre q8 1 q20
                                                                                  let q792 := Cash.Proof.leaf ⟨1, 0, 0⟩ q791
                                                                                  have q793 := Cash.Proof.mulR _ _ _ _ _ _ q786 q788 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q790 q792)
                                                                                  have q794 := Cash.Proof.mulR _ _ _ _ _ _ q493 q330 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q185 q332)
                                                                                  let q795 := Cash.Proof.node q792 q790
                                                                                  let q796 := Cash.Proof.node q332 q185
                                                                                  have q797 := Cash.Proof.mulL _ _ _ _ _ _ q793 q794 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q795 q796)
                                                                                  have q798 := Cash.Proof.mulR _ _ _ _ _ _ q784 q797 (@Cash.Proof.aj _ _ _ _)
                                                                                  have q799 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q175 rfl
                                                                                  have q800 := Cash.Proof.preR q6 _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q141)
                                                                                  have q801 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q800 rfl
                                                                                  have q802 := @Cash.Proof.mulR (NSA.Obj.El q2) _ q22 q135 q233 q185 q311 (Cash.Proof.node q311 q185) q799 q801 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q185 q311)
                                                                                  have q803 := Cash.Proof.preR q6 _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q20)
                                                                                  have q804 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q803 rfl
                                                                                  have q805 := @Cash.Proof.mulR (NSA.Obj.El q2) _ q22 q135 q132 q332 q317 (Cash.Proof.node q332 q317) q337 q804 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q332 q317)
                                                                                  let q806 := Cash.Proof.node q311 q332
                                                                                  let q807 := Cash.Proof.node q185 q317
                                                                                  have q808 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q311 q332) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q185 q317) (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q806 q807)
                                                                                  have q809 := Cash.Proof.both _ _ _ _ _ _ _ q531 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q210 q296) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q298 q299)
                                                                                  have q810 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q207 rfl
                                                                                  have q811 := Cash.Proof.mulR _ _ _ _ _ _ q607 q810 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q210 q212)
                                                                                  have q812 := Cash.Proof.mulR _ _ _ _ _ _ q525 q340 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q212 q296)
                                                                                  let q813 := Cash.Proof.node q806 q807
                                                                                  have q814 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q802 q805 q808) (Cash.Proof.mulL _ _ _ _ _ _ q811 q812 q809) (@Cash.Proof.ajs
                                                                                    (NSA.Obj.El q2) q16 q813 q307)
                                                                                  let q815 := Cash.Proof.node q778 q296
                                                                                  have q816 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q778 q296) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q210 q815)
                                                                                  let q817 := Cash.Proof.node q751 q298
                                                                                  let q818 := Cash.Proof.node q210 q815
                                                                                  have q819 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q751 q298) q816 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q817 q818)
                                                                                  let q820 := Cash.Proof.node q817 q818
                                                                                  have q821 := Cash.Proof.left1 _ _ _ _ _ q819 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q306 q820)
                                                                                  have q822 := Cash.Proof.right1 _ _ _ _ _ q347 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q311 q312)
                                                                                  have q823 := Cash.Proof.right0 _ _ _ _ _ q540 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q316 q317)
                                                                                  have q824 := Cash.Proof.both _ _ _ _ _ _ _ q822 q823 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q319 q320)
                                                                                  have q825 := @Cash.Proof.left0 (NSA.Obj.El q2) _ q796 q795 q813 q677 (Cash.Proof.node q677 q795) q824 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q677 q795)
                                                                                  have q826 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q306 q820) (Cash.Proof.node q677 q795)
                                                                                  have q827 := Cash.Proof.mulL _ _ _ _ _ _ q798 q814 (Cash.Proof.both _ _ _ _ _ _ _ q821 q825 q826)
                                                                                  have q828 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL (NSA.Obj.El q2) q16 q137)
                                                                                  have q829 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q828 rfl
                                                                                  let q830 := Cash.Proof.pre q6 1 q137
                                                                                  let q831 := Cash.Proof.leaf ⟨0, 1, 0⟩ q830
                                                                                  have q832 := Cash.Proof.mulR _ _ _ _ _ _ q829 q754 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q831 q317)
                                                                                  have q833 := Cash.Proof.mulR _ _ _ _ _ _ q439 q832 (@Cash.Proof.aj _ _ q253 _)
                                                                                  have q834 := Cash.Proof.mulR _ _ _ _ _ _ q746 q833 (@Cash.Proof.aj _ _ q303 _)
                                                                                  let q836 := Cash.Proof.node q65 q361
                                                                                  have q837 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q65 q361) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q279 q836)
                                                                                  let q838 := Cash.Proof.node q279 q836
                                                                                  have q839 := Cash.Proof.right1 _ _ _ _ _ q837 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q112 q838)
                                                                                  have q840 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q112 q838) (Cash.Proof.node q369 q286)
                                                                                  have q843 := @Cash.Proof.left1 (NSA.Obj.El q2) _ q751 q298 q279 Cash.Proof.z q751 q374 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q751)
                                                                                  let q844 := Cash.Proof.node q65 q778
                                                                                  have q845 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q778 q65) q378 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q844 q377)
                                                                                  let q846 := Cash.Proof.node q844 q377
                                                                                  have q847 := Cash.Proof.left1 _ _ _ _ _ q845 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q210 q846)
                                                                                  let q848 := Cash.Proof.node q210 q846
                                                                                  have q849 := Cash.Proof.both _ _ _ _ _ _ _ q843 q847 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q751 q848)
                                                                                  have q850 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q263 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                  let q851 := Cash.Proof.leaf ⟨2, 0, 0⟩ q263
                                                                                  have q852 := Cash.Proof.both _ _ _ _ _ _ _ q850 q382 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q851 q384)
                                                                                  let q853 := Cash.Proof.node q751 q848
                                                                                  have q854 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q851 q384) q853
                                                                                  have q855 := Cash.Proof.both _ _ _ _ _ _ _ q468 q392 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q393)
                                                                                  have q856 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q254 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  let q857 := Cash.Proof.leaf ⟨0, 2, 0⟩ q254
                                                                                  have q858 := Cash.Proof.right0 _ _ _ _ _ q856 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q857 q831)
                                                                                  let q859 := Cash.Proof.node q857 q831
                                                                                  have q860 := Cash.Proof.both _ _ _ _ _ _ _ q388 q858 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q859)
                                                                                  have q861 := Cash.Proof.both _ _ _ _ _ _ _ q855 q860 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q393 q859)
                                                                                  let q862 := Cash.Proof.node q393 q859
                                                                                  have q863 := Cash.Proof.left0 _ _ _ _ _ q861 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q862 q795)
                                                                                  have q864 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q852 q849 q854) q863 (@Cash.Proof.aj _ _ _ _)
                                                                                  let q866 := Cash.Proof.node q384 q67
                                                                                  have q867 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q67 q384) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q851 q866)
                                                                                  let q868 := Cash.Proof.node q851 q866
                                                                                  have q869 := Cash.Proof.right0 _ _ _ _ _ q867 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q868 q853)
                                                                                  have q870 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q868 q853) (Cash.Proof.node q862 q795)
                                                                                  have q872 := Cash.Proof.mulL _ _ _ _ _ _ q408 q30 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q181 q182)
                                                                                  have q873 := Cash.Proof.preR q6 _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q137)
                                                                                  have q874 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q873 rfl
                                                                                  have q875 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q803 rfl
                                                                                  let q876 := Cash.Proof.leaf ⟨1, 0, 0⟩ q830
                                                                                  have q877 := Cash.Proof.mulL _ _ _ _ _ _ q874 q875 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q876 q255)
                                                                                  let q878 := Cash.Proof.node q255 q876
                                                                                  have q879 := Cash.Proof.mulR _ _ _ _ _ _ q872 q877 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q186 q878)
                                                                                  have q880 := Cash.Proof.mulL _ _ _ _ _ _ q802 q879 (@Cash.Proof.both _ _ q311 q185 q186 q878 _ _ _ (@Cash.Proof.aj _ _ q311 q186)
                                                                                    (@Cash.Proof.aj _ _ q185 q878) (@Cash.Proof.aj _ _ _ _))
                                                                                  have q881 := Cash.Proof.mulR _ _ _ _ _ _ q880 (@Cash.Proof.mulL _ _ q233 _ _ _ _ q217 q811 (@Cash.Proof.mulR _ _ q145 q21 _ q203 q204 _ q590
                                                                                    (@Cash.Proof.mulL _ _ q138 q21 q21 q192 q36 q204 q410 q31 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q192 q36)) (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q203 q204)) q215) (@Cash.Proof.ajs _ _ _ q217)
                                                                                  have q882 := @Cash.Proof.right0 (NSA.Obj.El q2) _ q185 q878 q257 Cash.Proof.z q878 q218 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q878)
                                                                                  let q883 := Cash.Proof.node q311 q221
                                                                                  have q884 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q311 q186 q182 q221 q883 q220 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q311 q221)
                                                                                  have q885 := Cash.Proof.both _ _ _ _ _ _ _ q884 q882 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q883 q878)
                                                                                  have q886 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q266 q217) (Cash.Proof.node q883 q878)
                                                                                  have q887 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q266 q217) q885 q886
                                                                                  have q888 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q780 rfl
                                                                                  have q889 := @Cash.Proof.mulR (NSA.Obj.El q2) _ q22 q135 q22 q34 q264 q266 q25 q888 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q34 q264)
                                                                                  have q890 := Cash.Proof.mulR _ _ _ _ _ _ q580 q27 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q257 q182)
                                                                                  have q891 := @Cash.Proof.mulR (NSA.Obj.El q2) _ (Cash.Proof.node q22 q135) (Cash.Proof.node q145 q21) q22 q266 q278 (Cash.Proof.node q266 q278) q889 q890
                                                                                    (@Cash.Proof.aj (NSA.Obj.El q2) q16 q266 q278)
                                                                                  have q892 := Cash.Proof.hmul _ _ _ _ _ q326 q436 (Cash.Proof.mulL _ _ _ _ _ _ q891 q881 q887)
                                                                                  have q893 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q198 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q894 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q44 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q895 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q191 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                  have q896 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q35 (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                                                                  let q897 := Cash.Proof.leaf ⟨3, 0, 0⟩ q35
                                                                                  let q898 := Cash.Proof.node q565 q897
                                                                                  have q899 := @Cash.Proof.both (NSA.Obj.El q2) _ q192 q52 q192 q36 q565 q897 q898 q895 q896 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q565 q897)
                                                                                  have q900 := Cash.Proof.left1 _ _ _ _ _ q899 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q91 q898)
                                                                                  let q901 := Cash.Proof.node q91 q898
                                                                                  have q902 := Cash.Proof.both _ _ _ _ _ _ _ q894 q900 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q273 q901)
                                                                                  let q903 := Cash.Proof.node q273 q901
                                                                                  have q904 := Cash.Proof.both _ _ _ _ _ _ _ q893 q902 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q903)
                                                                                  have q905 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q33 (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                                                                  let q906 := Cash.Proof.leaf ⟨3, 0, 0⟩ q33
                                                                                  let q907 := Cash.Proof.node q906 q86
                                                                                  have q908 := @Cash.Proof.left0 (NSA.Obj.El q2) _ q54 q86 q34 q906 q907 q905 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q906 q86)
                                                                                  have q909 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q87 q264) q908 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q447 q907)
                                                                                  have q910 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q447 q907) q903
                                                                                  have q911 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q180 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  have q912 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q37 (⟨0, 4, 0⟩) (⟨0, 2, 0⟩) (⟨0, 6, 0⟩) rfl
                                                                                  let q913 := Cash.Proof.leaf ⟨0, 6, 0⟩ q37
                                                                                  have q914 := Cash.Proof.both _ _ _ _ _ _ _ q911 q912 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q572 q913)
                                                                                  let q915 := Cash.Proof.node q572 q913
                                                                                  have q916 := Cash.Proof.right1 _ _ _ _ _ q914 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q311 q915)
                                                                                  let q917 := Cash.Proof.node q311 q915
                                                                                  have q918 := Cash.Proof.right0 _ _ _ _ _ q916 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q917 q878)
                                                                                  have q919 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q909 q904 q910) q918 (@Cash.Proof.aj _ _ _ _)
                                                                                  have q921 := And.right (@Cash.Rules.max_rule (NSA.Obj.El q2) q16 q7 0)
                                                                                  have q922 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q8 _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q16 q8) q405
                                                                                    (@Cash.Proof.azr _ _ _)) (And.left q921)
                                                                                  have q923 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q775 rfl
                                                                                  let q924 := Cash.Proof.leaf ⟨1, 0, 0⟩ q777
                                                                                  have q925 := Cash.Proof.mulR _ _ _ _ _ _ q70 q923 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q74 q924)
                                                                                  have q926 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q785 rfl
                                                                                  have q927 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q787 rfl
                                                                                  let q928 := Cash.Proof.leaf ⟨0, 1, 0⟩ q789
                                                                                  let q929 := Cash.Proof.leaf ⟨0, 1, 0⟩ q791
                                                                                  have q930 := Cash.Proof.mulR _ _ _ _ _ _ q926 q927 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q928 q929)
                                                                                  let q931 := Cash.Proof.node q929 q928
                                                                                  have q932 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q74 q924) q931
                                                                                  have q933 := Cash.Proof.hmul _ _ _ _ _ q922 q772 (Cash.Proof.mulR _ _ _ _ _ _ q925 q930 q932)
                                                                                  have q934 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q73 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q935 := @Cash.Proof.left1 (NSA.Obj.El q2) _ q264 q87 q74 Cash.Proof.z q264 q934 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q264)
                                                                                  let q936 := Cash.Proof.node q264 q907
                                                                                  have q937 := @Cash.Proof.left0 (NSA.Obj.El q2) _ q447 q907 q74 q264 q936 q935 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q264 q907)
                                                                                  let q938 := Cash.Proof.node q91 q924
                                                                                  have q939 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q91 q924) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q938 q898)
                                                                                  let q940 := Cash.Proof.node q938 q898
                                                                                  have q941 := Cash.Proof.left1 _ _ _ _ _ q939 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q273 q940)
                                                                                  let q942 := Cash.Proof.node q273 q940
                                                                                  have q943 := Cash.Proof.both _ _ _ _ _ _ _ q937 q941 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q936 q942)
                                                                                  let q944 := Cash.Proof.node q917 q878
                                                                                  have q945 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q936 q942) (Cash.Proof.node q944 q931)
                                                                                  have q946 := Cash.Proof.both _ _ _ _ _ _ _ q943 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q944 q931) q945
                                                                                  have q948 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q263 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q949 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q33 (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                                                                  have q950 := Cash.Proof.both _ _ _ _ _ _ _ q949 q80 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q951 := @Cash.Proof.both (NSA.Obj.El q2) _ q851 q866 q264 q907 q303 Cash.Proof.z q303 q948 q950 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q303)
                                                                                  have q952 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q777 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q953 := @Cash.Proof.both (NSA.Obj.El q2) _ q65 q778 q91 q924 Cash.Proof.z Cash.Proof.z Cash.Proof.z q82 q952 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q954 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q191 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                  have q955 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q35 (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                                                                  have q956 := @Cash.Proof.both (NSA.Obj.El q2) _ q359 q376 q565 q897 Cash.Proof.z Cash.Proof.z Cash.Proof.z q954 q955 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q957 := @Cash.Proof.both (NSA.Obj.El q2) _ q844 q377 q938 q898 Cash.Proof.z Cash.Proof.z Cash.Proof.z q953 q956 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q958 := @Cash.Proof.both (NSA.Obj.El q2) _ q210 q846 q273 q940 Cash.Proof.z Cash.Proof.z Cash.Proof.z q479 q957 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q959 := Cash.Proof.left1 _ _ _ _ _ q958 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q751)
                                                                                  have q960 := @Cash.Proof.both (NSA.Obj.El q2) _ q868 q853 q936 q942 q303 q751 (Cash.Proof.node q303 q751) q951 q959 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q303 q751)
                                                                                  have q961 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q180 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  have q962 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q37 (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                                                                  have q963 := @Cash.Proof.both (NSA.Obj.El q2) _ q367 q391 q572 q913 Cash.Proof.z Cash.Proof.z Cash.Proof.z q961 q962 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q964 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q311 q915 q393 Cash.Proof.z q311 q963 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q311)
                                                                                  have q965 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q254 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q966 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q830 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q967 := @Cash.Proof.both (NSA.Obj.El q2) _ q857 q831 q255 q876 q317 Cash.Proof.z q317 q965 q966 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q317)
                                                                                  have q968 := @Cash.Proof.both (NSA.Obj.El q2) _ q393 q859 q917 q878 q311 q317 q755 q964 q967 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q311 q317)
                                                                                  have q969 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q791 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q970 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q789 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q971 := @Cash.Proof.both (NSA.Obj.El q2) _ q792 q790 q929 q928 Cash.Proof.z Cash.Proof.z Cash.Proof.z q969 q970 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q972 := @Cash.Proof.both (NSA.Obj.El q2) _ q862 q795 q944 q931 q755 Cash.Proof.z q755 q968 q971 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q755)
                                                                                  let q980 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                                                                  let q981 := Cash.Proof.leaf ⟨1, 0, 0⟩ q980
                                                                                  let q983 := Cash.Proof.leaf ⟨0, 1, 0⟩ q747
                                                                                  have q984 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q747 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q985 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q773 rfl
                                                                                  let q986 := Cash.Proof.leaf ⟨1, 0, 0⟩ q747
                                                                                  have q987 := @Cash.Proof.mulR (NSA.Obj.El q2) _ q131 q231 q986 q924 q764 (Cash.Proof.node q764 q924) q923 q985 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q924 q764)
                                                                                  have q988 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q764 q924) q931
                                                                                  let q991 := max q3 0
                                                                                  have q992 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ _ qi1 _ q21 q233 _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q16 qi1)
                                                                                    (Cash.Proof.normNeg _ _ _ q41 q142) (@Cash.Proof.ajs _ _ q21 q233)) q19 (@Cash.Proof.ajs _ _ _ q22)
                                                                                  have q993 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q980 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q994 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q16 q4) q993
                                                                                  let q995 := Cash.Proof.leaf ⟨0, 1, 0⟩ q980
                                                                                  let q996 := Cash.Proof.node q995 q21
                                                                                  have q997 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q21 q995) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q233 q996)
                                                                                  let q998 := Cash.Proof.node q233 q996
                                                                                  have q999 := Cash.Proof.left1 _ _ _ _ _ q997 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q22 q998)
                                                                                  have q1001 := fun (q990 : q991 = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q992 q994 q999) q990
                                                                                  have q1003 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (NSA.Obj.El q2) q16) q994 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q995)
                                                                                  have q1005 := fun (q1002 : q991 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q1003 q1002
                                                                                  have q1006 := And.right (@Cash.Rules.max_rule (NSA.Obj.El q2) q16 q3 0)
                                                                                  have q1008 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q980 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q1012 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q17) rfl
                                                                                  have q1013 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q141) rfl
                                                                                  have q1014 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q980) rfl
                                                                                  have q1015 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q20) rfl
                                                                                  have q1016 := Cash.Proof.mulL _ _ _ _ _ _ q1014 q1015 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q981 q132)
                                                                                  have q1017 := @Cash.Proof.aj (NSA.Obj.El q2) q16 q145 (Cash.Proof.node q981 q132)
                                                                                  have q1018 := Cash.Proof.mulL _ _ _ _ _ _ q1012 (Cash.Proof.mulL _ _ _ _ _ _ q1013 q1016 q1017) (@Cash.Proof.aj _ _ q131 _)
                                                                                  let q1020 := Cash.Proof.node q36 q516
                                                                                  let q1021 := Cash.Proof.node q212 q1020
                                                                                  let q1022 := Cash.Proof.node q219 q497
                                                                                  have q1023 := @Cash.Proof.right0 (NSA.Obj.El q2) _ q182 q497 q182 q219 q1022 q38 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q219 q497)
                                                                                  have q1024 := Cash.Proof.right0 _ _ _ _ _ q1023 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1022 q185)
                                                                                  have q1025 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q34 q1021) (Cash.Proof.node q1022 q185)
                                                                                  have q1026 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q34 q1021) q1024 q1025
                                                                                  have q1027 := Cash.Proof.mulL _ _ _ _ _ _ (@Cash.Proof.mulR _ _ q131 q132 q131 q34 q182 _ q169 q172 (@Cash.Proof.aj _ _ q34 q182))
                                                                                    (@Cash.Proof.mulR _ _ q131 q132 _ _ _ _ q505 (@Cash.Proof.mulL _ _ q145 _ q132 q212 _ _ q208 (@Cash.Proof.mulL _ _ q981 q132 q132 q516 q36 _ q514 q188
                                                                                    (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q516 q36)) (@Cash.Proof.aj _ _ q212 _)) (@Cash.Proof.ajs _ _ _ _)) q1026
                                                                                  have q1029 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q33) rfl
                                                                                  have q1030 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q200) rfl
                                                                                  have q1031 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q35) rfl
                                                                                  have q1032 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q515) rfl
                                                                                  let q1033 := Cash.Proof.leaf ⟨0, 4, 0⟩ q35
                                                                                  let q1034 := Cash.Proof.leaf ⟨4, 0, 0⟩ q515
                                                                                  have q1035 := Cash.Proof.mulL _ _ _ _ _ _ q1031 q1032 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1033 q1034)
                                                                                  let q1036 := Cash.Proof.node q1033 q1034
                                                                                  have q1037 := Cash.Proof.mulL _ _ _ _ _ _ q1030 q1035 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q638 q1036)
                                                                                  let q1038 := Cash.Proof.leaf ⟨0, 4, 0⟩ q33
                                                                                  let q1039 := Cash.Proof.node q638 q1036
                                                                                  have q1040 := Cash.Proof.mulL _ _ _ _ _ _ q1029 q1037 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1038 q1039)
                                                                                  have q1041 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q184) rfl
                                                                                  have q1042 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q37) rfl
                                                                                  have q1043 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q496) rfl
                                                                                  let q1044 := Cash.Proof.leaf ⟨8, 0, 0⟩ q37
                                                                                  let q1045 := Cash.Proof.leaf ⟨0, 4, 0⟩ q496
                                                                                  have q1046 := Cash.Proof.mulL _ _ _ _ _ _ q1042 q1043 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1044 q1045)
                                                                                  let q1047 := Cash.Proof.node q1044 q1045
                                                                                  have q1048 := Cash.Proof.mulL _ _ _ _ _ _ q1046 q1041 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1047 q649)
                                                                                  let q1049 := Cash.Proof.node q1047 q649
                                                                                  have q1050 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q1038 q1039) q1049
                                                                                  have q1052 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q33 (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 3, 0⟩) rfl
                                                                                  have q1053 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q515 (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                  have q1054 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q35 (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 3, 0⟩) rfl
                                                                                  let q1055 := Cash.Proof.node q65 q376
                                                                                  have q1056 := @Cash.Proof.left1 (NSA.Obj.El q2) _ q65 q36 q1033 q376 q1055 q1054 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q65 q376)
                                                                                  have q1057 := Cash.Proof.both _ _ _ _ _ _ _ q1056 q1053 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1055 q629)
                                                                                  let q1058 := Cash.Proof.node q1055 q629
                                                                                  have q1059 := Cash.Proof.left1 _ _ _ _ _ q1057 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q273 q1058)
                                                                                  have q1060 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q200 (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                  let q1061 := Cash.Proof.node q279 q533
                                                                                  have q1062 := @Cash.Proof.left0 (NSA.Obj.El q2) _ q298 q533 q638 q279 q1061 q1060 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q279 q533)
                                                                                  let q1063 := Cash.Proof.node q273 q1058
                                                                                  have q1064 := Cash.Proof.both _ _ _ _ _ _ _ q1062 q1059 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1061 q1063)
                                                                                  have q1065 := Cash.Proof.both _ _ _ _ _ _ _ q1052 q1064 (@Cash.Proof.aj _ _ q384 _)
                                                                                  have q1066 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q37 (⟨0, 2, 0⟩) (⟨8, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                                                                  have q1067 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q496 (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  have q1068 := @Cash.Proof.both (NSA.Obj.El q2) _ q219 q542 q1044 q1045 q391 q647 q695 q1066 q1067 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q391 q647)
                                                                                  have q1069 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q184 (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  have q1070 := @Cash.Proof.both (NSA.Obj.El q2) _ q544 q316 q1047 q649 q695 q286 (Cash.Proof.node q695 q286) q1068 q1069 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q695 q286)
                                                                                  have q1071 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q384 (Cash.Proof.node q1061 q1063)) (Cash.Proof.node q695 q286)
                                                                                  have q1073 := @Cash.Proof.left0 (NSA.Obj.El q2) _ q311 q312 q253 Cash.Proof.z q312 q468 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q312)
                                                                                  have q1074 := @Cash.Proof.left1 (NSA.Obj.El q2) _ q316 q317 q255 Cash.Proof.z q316 q473 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q316)
                                                                                  let q1075 := Cash.Proof.node q312 q316
                                                                                  have q1076 := @Cash.Proof.both (NSA.Obj.El q2) _ q319 q320 q253 q255 q312 q316 q1075 q1073 q1074 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q312 q316)
                                                                                  have q1077 := Cash.Proof.left0 _ _ _ _ _ q1076 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1075 q795)
                                                                                  let q1078 := Cash.Proof.node q304 q67
                                                                                  have q1079 := Cash.Proof.both _ _ _ _ _ _ _ q455 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q304 q67) (@Cash.Proof.azl (NSA.Obj.El q2) q16 q1078)
                                                                                  have q1080 := Cash.Proof.left0 _ _ _ _ _ q1079 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1078 q820)
                                                                                  have q1081 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q1078 q820) (Cash.Proof.node q1075 q795)
                                                                                  have q1082 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q772 q436 q827) q444
                                                                                    (Cash.Proof.both _ _ _ _ _ _ _ q1080 q1077 q1081)
                                                                                  have q1083 := @Cash.Proof.left0 (NSA.Obj.El q2) _ q87 q88 q74 Cash.Proof.z q88 q934 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q88)
                                                                                  have q1084 := @Cash.Proof.both (NSA.Obj.El q2) _ q96 q97 q74 q76 q88 q708 (Cash.Proof.node q88 q708) q1083 q707 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q88 q708)
                                                                                  have q1085 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q88 q708) q100
                                                                                  have q1087 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q33 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q1088 := Cash.Proof.both _ _ _ _ _ _ _ q1087 q80 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q34)
                                                                                  have q1089 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q35 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  let q1090 := Cash.Proof.node q91 q778
                                                                                  have q1091 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q778 q91) q1089 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1090 q36)
                                                                                  let q1092 := Cash.Proof.node q1090 q36
                                                                                  have q1093 := Cash.Proof.both _ _ _ _ _ _ _ q459 q1091 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q273 q1092)
                                                                                  let q1094 := Cash.Proof.node q273 q1092
                                                                                  have q1095 := Cash.Proof.left1 _ _ _ _ _ q1093 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q817 q1094)
                                                                                  let q1096 := Cash.Proof.node q817 q1094
                                                                                  have q1097 := Cash.Proof.both _ _ _ _ _ _ _ q1088 q1095 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q34 q1096)
                                                                                  have q1098 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q37 (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  let q1099 := Cash.Proof.node q219 q316
                                                                                  have q1100 := @Cash.Proof.left0 (NSA.Obj.El q2) _ q312 q316 q100 q219 q1099 q1098 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q219 q316)
                                                                                  have q1101 := Cash.Proof.left0 _ _ _ _ _ q1100 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1099 q795)
                                                                                  have q1102 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q34 q1096) (Cash.Proof.node q1099 q795)
                                                                                  have q1104 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q33 (⟨0, 3, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  have q1105 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q44 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                  have q1106 := @Cash.Proof.right0 (NSA.Obj.El q2) _ q91 q778 q65 Cash.Proof.z q778 q82 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q778)
                                                                                  have q1107 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q35 (⟨0, 3, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  let q1108 := Cash.Proof.node q778 q115
                                                                                  have q1109 := @Cash.Proof.both (NSA.Obj.El q2) _ q65 q376 q1090 q36 q778 q115 q1108 q1106 q1107 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q778 q115)
                                                                                  have q1110 := Cash.Proof.left0 _ _ _ _ _ q1109 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1108 q629)
                                                                                  have q1111 := Cash.Proof.both _ _ _ _ _ _ _ q1105 q1110 (@Cash.Proof.aj _ _ q51 _)
                                                                                  have q1112 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q200 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  have q1113 := @Cash.Proof.left0 (NSA.Obj.El q2) _ q279 q533 q298 Cash.Proof.z q533 q1112 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q533)
                                                                                  have q1114 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q751 q298 q1061 q533 (Cash.Proof.node q751 q533) q1113 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q751 q533)
                                                                                  have q1115 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q751 q533) (Cash.Proof.node q51 (Cash.Proof.node q1108 q629))
                                                                                  have q1116 := Cash.Proof.both _ _ _ _ _ _ _ q1104 (Cash.Proof.both _ _ _ _ _ _ _ q1114 q1111 q1115) (@Cash.Proof.aj _ _ q112 _)
                                                                                  have q1117 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q37 (⟨6, 0, 0⟩) (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) rfl
                                                                                  have q1118 := Cash.Proof.left0 _ _ _ _ _ q1117 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q125 q647)
                                                                                  have q1119 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q184 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                  have q1120 := @Cash.Proof.both (NSA.Obj.El q2) _ q695 q286 q219 q316 q669 Cash.Proof.z q669 q1118 q1119 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q669)
                                                                                  have q1121 := @Cash.Proof.right0 (NSA.Obj.El q2) _ q1099 q795 (Cash.Proof.node q695 q286) q669 (Cash.Proof.node q669 q795) q1120 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q669 q795)
                                                                                  have q1122 := Cash.Proof.both _ _ _ _ _ _ _ q1116 q1121 (@Cash.Proof.aj _ _ _ _)
                                                                                  have q1124 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q526 rfl
                                                                                  have q1125 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q981 q132 q233 q602 q201 q610 q1124 q195 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q602 q201)
                                                                                  have q1126 := Cash.Proof.mulL _ _ _ _ _ _ q514 q188 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q516 q36)
                                                                                  have q1127 := @Cash.Proof.mulR (NSA.Obj.El q2) _ q233 q132 (Cash.Proof.node q981 q132) q610 q1020 (Cash.Proof.node q610 q1020) q1125 q1126 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q610 q1020)
                                                                                  have q1128 := @Cash.Proof.right0 (NSA.Obj.El q2) _ q201 q602 q212 Cash.Proof.z q602 q211 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q602)
                                                                                  let q1129 := Cash.Proof.node q210 q1020
                                                                                  have q1130 := Cash.Proof.both _ _ _ _ _ _ _ q1128 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q210 q1020) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q602 q1129)
                                                                                  have q1131 := Cash.Proof.mulR _ _ _ _ _ _ q505 (Cash.Proof.mulL _ _ _ _ _ _ q209 q1127 q1130) (@Cash.Proof.ajs _ _ _ _)
                                                                                  have q1132 := Cash.Proof.mulL _ _ _ _ _ _ q174 q1131 (@Cash.Proof.both _ _ q34 q278 _ _ _ q1022 _ (@Cash.Proof.aj _ _ q34 _)
                                                                                    (@Cash.Proof.both _ _ q182 q257 q499 q185 q1022 _ q1022 q1023 q218 (@Cash.Proof.azr _ _ q1022)) (@Cash.Proof.aj _ _ _ q1022))
                                                                                  have q1134 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q33) rfl
                                                                                  have q1135 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q35) rfl
                                                                                  have q1136 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q515) rfl
                                                                                  let q1137 := Cash.Proof.node q52 q523
                                                                                  have q1138 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q36 q516 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q52 q523 q1137 q1135 q1136 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q52 q523)
                                                                                  have q1139 := Cash.Proof.mulL _ _ _ _ _ _ q625 q1138 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q118 q1137)
                                                                                  let q1140 := Cash.Proof.node q118 q1137
                                                                                  have q1141 := Cash.Proof.mulL _ _ _ _ _ _ q634 q1139 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q641 q1140)
                                                                                  have q1142 := Cash.Proof.mulL _ _ _ _ _ _ q1134 q1141 (@Cash.Proof.aj _ _ q54 _)
                                                                                  have q1143 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q37) rfl
                                                                                  have q1144 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q496) rfl
                                                                                  have q1145 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q219 q497 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q100 q542 (Cash.Proof.node q100 q542) q1143 q1144
                                                                                    (@Cash.Proof.aj (NSA.Obj.El q2) q16 q100 q542)
                                                                                  have q1146 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q54 (Cash.Proof.node q641 q1140)) (Cash.Proof.node q100 q542)
                                                                                  have q1148 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q33 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                  have q1149 := Cash.Proof.left1 _ _ _ _ _ q728 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q751)
                                                                                  have q1150 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q35 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                  have q1151 := @Cash.Proof.left1 (NSA.Obj.El q2) _ q778 q115 q52 Cash.Proof.z q778 q1150 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q778)
                                                                                  have q1152 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q515 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  have q1153 := @Cash.Proof.both (NSA.Obj.El q2) _ q1108 q629 q52 q523 q778 Cash.Proof.z q778 q1151 q1152 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q778)
                                                                                  have q1154 := @Cash.Proof.both (NSA.Obj.El q2) _ q51 (Cash.Proof.node q1108 q629) q118 q1137 Cash.Proof.z q778 q778 q107 q1153 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 q778)
                                                                                  have q1155 := Cash.Proof.both _ _ _ _ _ _ _ q1149 q1154 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q751 q778)
                                                                                  have q1156 := Cash.Proof.both _ _ _ _ _ _ _ q1148 q1155 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q783)
                                                                                  have q1157 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q37 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                                                  have q1158 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q496 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                  have q1159 := @Cash.Proof.both (NSA.Obj.El q2) _ q125 q647 q100 q542 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1157 q1158 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q1160 := @Cash.Proof.left0 (NSA.Obj.El q2) _ q669 q795 (Cash.Proof.node q100 q542) Cash.Proof.z q795 q1159 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q795)
                                                                                  have q1161 := Cash.Proof.both _ _ _ _ _ _ _ q1156 q1160 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q783 q795)
                                                                                  let q1167 := max q7 0
                                                                                  have q1168 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q16 q8) q984
                                                                                  have q1169 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normSub _ _ _ qi2 _ q22 _ (@Cash.Proof.normAdd _ _ qi1 _ q21 q145 _ (@Cash.Proof.normAtom
                                                                                    (NSA.Obj.El q2) q16 qi1) q144 (@Cash.Proof.ajs _ _ q21 q145)) q19 (@Cash.Proof.ajs _ _ _ q22)) q1168 (@Cash.Proof.left0 _ _ q22 _ q983 _ _
                                                                                    (@Cash.Proof.ajs _ _ q22 q983) (@Cash.Proof.aj _ _ _ _))
                                                                                  have q1171 := fun (q1166 : q1167 = q7) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q1169 q1166
                                                                                  have q1173 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (NSA.Obj.El q2) q16) q1168 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q983)
                                                                                  have q1175 := fun (q1172 : q1167 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q1173 q1172
                                                                                  have q1177 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q747 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q1181 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q141) rfl
                                                                                  have q1182 := Cash.Proof.mulL _ _ _ _ _ _ q1181 q1015 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q233 q132)
                                                                                  have q1183 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q747) rfl
                                                                                  have q1184 := Cash.Proof.mulL _ _ _ _ _ _ q1183 q1012 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q986 q131)
                                                                                  have q1185 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q986 q131) q234
                                                                                  let q1187 := Cash.Proof.node q924 q36
                                                                                  have q1188 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q924 q36) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q273 q1187)
                                                                                  let q1189 := Cash.Proof.node q273 q1187
                                                                                  have q1190 := Cash.Proof.right1 _ _ _ _ _ q1188 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q279 q1189)
                                                                                  let q1191 := Cash.Proof.node q279 q1189
                                                                                  have q1192 := Cash.Proof.left1 _ _ _ _ _ q1190 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q34 q1191)
                                                                                  have q1193 := Cash.Proof.both _ _ _ _ _ _ _ q38 q285 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q219 q286)
                                                                                  let q1194 := Cash.Proof.node q219 q286
                                                                                  have q1195 := Cash.Proof.left0 _ _ _ _ _ q1193 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1194 q931)
                                                                                  have q1196 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q34 q1191) (Cash.Proof.node q1194 q931)
                                                                                  have q1197 := Cash.Proof.mulL _ _ _ _ _ _ (@Cash.Proof.mulR _ _ q131 q234 _ _ _ _ (@Cash.Proof.mulL _ _ q986 q131 q131 q924 q34 _ q923 q169
                                                                                    (@Cash.Proof.ajs _ _ q924 q34)) (@Cash.Proof.mulL _ _ q986 q131 q234 q931 q278 _ q930 q173 (@Cash.Proof.ajs _ _ q931 q278)) (@Cash.Proof.aj _ _ _ _)) q282
                                                                                    (Cash.Proof.both _ _ _ _ _ _ _ q1192 q1195 q1196)
                                                                                  have q1198 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q777) (@Eq.refl Bool true)
                                                                                  have q1199 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q924 q36 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q778 q296 q815 q1198 q295 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q778 q296)
                                                                                  have q1200 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q273 q1187 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q210 q815 q818 q294 q1199 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q210 q815)
                                                                                  have q1201 := Cash.Proof.mulL _ _ _ _ _ _ q293 q1200 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q298 q818)
                                                                                  have q1202 := Cash.Proof.mulL _ _ _ _ _ _ q302 q1201 (@Cash.Proof.aj _ _ q304 _)
                                                                                  have q1203 := Cash.Proof.mulL _ _ _ _ _ _ q310 q314 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q312 q316)
                                                                                  have q1204 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q791) (@Eq.refl Bool true)
                                                                                  have q1205 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q789) (@Eq.refl Bool true)
                                                                                  have q1206 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q929 q928 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q792 q790 q795 q1204 q1205 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q792 q790)
                                                                                  have q1207 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q1194 q931 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q1075 q795 (Cash.Proof.node q1075 q795) q1203 q1206
                                                                                    (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1075 q795)
                                                                                  have q1208 := Cash.Proof.mulL _ _ _ _ _ _ q1202 q1207 (@Cash.Proof.aj _ _ _ _)
                                                                                  have q1210 := Cash.Proof.mulR _ _ _ _ _ _ q612 (@Cash.Proof.mulR _ _ q145 _ q21 q201 _ _ q589 (@Cash.Proof.mulR _ _ q981 q132 q21 q594 q296 _ q593 q591
                                                                                    (@Cash.Proof.ajs _ _ q594 q296)) (@Cash.Proof.aj _ _ q201 _)) (@Cash.Proof.ajs _ _ q332 _)
                                                                                  let q1211 := Cash.Proof.node q296 q594
                                                                                  let q1212 := Cash.Proof.node q201 q1211
                                                                                  let q1213 := Cash.Proof.node q312 q583
                                                                                  have q1214 := @Cash.Proof.left0 (NSA.Obj.El q2) _ q332 q583 q332 q312 q1213 q347 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q312 q583)
                                                                                  have q1215 := Cash.Proof.left0 _ _ _ _ _ q1214 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1213 q257)
                                                                                  have q1216 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q304 q1212) (Cash.Proof.node q1213 q257)
                                                                                  have q1217 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q304 q1212) q1215 q1216
                                                                                  have q1219 := @Cash.Proof.hpos (NSA.Obj.El q2) q16 (⟨4, 0, 0⟩) rfl
                                                                                  have q1220 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q33) rfl
                                                                                  have q1221 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q200) rfl
                                                                                  have q1222 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q35) rfl
                                                                                  have q1223 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q515) rfl
                                                                                  have q1224 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q296 q594 (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) q1033 q1034 q1036 q1222 q1223 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q1033 q1034)
                                                                                  have q1225 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q201 q1211 (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) q638 q1036 q1039 q1221 q1224 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q638 q1036)
                                                                                  have q1226 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q304 q1212 (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) q1038 q1039 (Cash.Proof.node q1038 q1039) q1220 q1225
                                                                                    (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1038 q1039)
                                                                                  have q1227 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q37) rfl
                                                                                  have q1228 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q496) rfl
                                                                                  have q1229 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q312 q583 (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) q1044 q1045 q1047 q1227 q1228 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q1044 q1045)
                                                                                  have q1230 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q184) rfl
                                                                                  have q1231 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q1213 q257 (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) q1047 q649 q1049 q1229 q1230 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q1047 q649)
                                                                                  have q1232 := @Cash.Proof.mulL (NSA.Obj.El q2) _ (Cash.Proof.node q304 q1212) (Cash.Proof.node q1213 q257) (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps)
                                                                                    (Cash.Proof.node q1038 q1039) q1049 (Cash.Proof.node (Cash.Proof.node q1038 q1039) q1049) q1226 q1231 q1050
                                                                                  have q1234 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hsq _ _ q72) q933 (@Cash.Proof.right0 _ _ _ q931 q76 _ _
                                                                                    (@Cash.Proof.right1 _ _ q74 q924 q76 _ _ (@Cash.Proof.ajs _ _ q76 q924) (@Cash.Proof.aj _ _ q74 _)) (@Cash.Proof.aj _ _ _ q931))
                                                                                  let q1235 := Cash.Proof.node q76 q1033
                                                                                  have q1236 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q1033 q76) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q924 q1235)
                                                                                  let q1237 := Cash.Proof.node q924 q1235
                                                                                  have q1238 := Cash.Proof.left0 _ _ _ _ _ q1236 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1237 q1034)
                                                                                  let q1239 := Cash.Proof.node q1237 q1034
                                                                                  have q1240 := Cash.Proof.left1 _ _ _ _ _ q1238 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q638 q1239)
                                                                                  let q1241 := Cash.Proof.node q74 q1038
                                                                                  let q1242 := Cash.Proof.node q638 q1239
                                                                                  have q1243 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q1038 q74) q1240 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1241 q1242)
                                                                                  have q1244 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q1241 q1242) (Cash.Proof.node q1049 q931)
                                                                                  have q1245 := Cash.Proof.both _ _ _ _ _ _ _ q1243 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1049 q931) q1244
                                                                                  have q1247 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q35 (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  have q1248 := Cash.Proof.both _ _ _ _ _ _ _ q703 q1247 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q115)
                                                                                  let q1249 := Cash.Proof.node q938 q115
                                                                                  have q1250 := @Cash.Proof.both (NSA.Obj.El q2) _ q91 q92 q924 q1235 q938 q115 q1249 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q91 q924) q1248 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q938 q115)
                                                                                  have q1251 := Cash.Proof.right0 _ _ _ _ _ q1250 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1249 q1034)
                                                                                  let q1252 := Cash.Proof.node q1249 q1034
                                                                                  have q1253 := Cash.Proof.left1 _ _ _ _ _ q1251 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q51 q1252)
                                                                                  let q1254 := Cash.Proof.node q51 q1252
                                                                                  have q1255 := Cash.Proof.right1 _ _ _ _ _ q1253 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q638 q1254)
                                                                                  have q1256 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q33 (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  let q1257 := Cash.Proof.node q112 q86
                                                                                  have q1258 := @Cash.Proof.left0 (NSA.Obj.El q2) _ q54 q86 q1038 q112 q1257 q1256 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q112 q86)
                                                                                  have q1259 := Cash.Proof.both _ _ _ _ _ _ _ q934 q1258 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q1257)
                                                                                  have q1260 := @Cash.Proof.aj (NSA.Obj.El q2) q16 q1257 (Cash.Proof.node q638 q1254)
                                                                                  have q1261 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q37 (⟨0, 4, 0⟩) (⟨8, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                                                                  let q1262 := Cash.Proof.node q125 q1045
                                                                                  have q1263 := @Cash.Proof.right0 (NSA.Obj.El q2) _ q1044 q1045 q100 q125 q1262 q1261 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q125 q1045)
                                                                                  have q1264 := Cash.Proof.right0 _ _ _ _ _ q1263 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1262 q649)
                                                                                  have q1265 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q1262 q649) q931
                                                                                  have q1266 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q1259 q1255 q1260) (Cash.Proof.right0 _ _ _ _ _ q1264 q1265)
                                                                                    (@Cash.Proof.aj _ _ _ _)
                                                                                  have q1268 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q44 (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                                                                  have q1269 := @Cash.Proof.right0 (NSA.Obj.El q2) _ q91 q924 q65 Cash.Proof.z q924 q82 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q924)
                                                                                  have q1270 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q35 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  let q1271 := Cash.Proof.node q924 q296
                                                                                  have q1272 := @Cash.Proof.both (NSA.Obj.El q2) _ q65 q36 q938 q115 q924 q296 q1271 q1269 q1270 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q924 q296)
                                                                                  have q1273 := Cash.Proof.both _ _ _ _ _ _ _ q1272 q1053 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1271 q629)
                                                                                  have q1274 := Cash.Proof.both _ _ _ _ _ _ _ q1268 q1273 (@Cash.Proof.aj _ _ _ _)
                                                                                  have q1275 := Cash.Proof.both _ _ _ _ _ _ _ q1062 q1274 (@Cash.Proof.aj _ _ q1061 _)
                                                                                  have q1276 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q33 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  let q1277 := Cash.Proof.node q304 q86
                                                                                  have q1278 := @Cash.Proof.right0 (NSA.Obj.El q2) _ q112 q86 q34 q304 q1277 q1276 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q304 q86)
                                                                                  let q1279 := Cash.Proof.leaf ⟨3, 0, 0⟩ q44
                                                                                  have q1280 := @Cash.Proof.aj (NSA.Obj.El q2) q16 q1277 (Cash.Proof.node q1061 (Cash.Proof.node q1279 (Cash.Proof.node q1271 q629)))
                                                                                  have q1281 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q37 (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                  have q1282 := Cash.Proof.both _ _ _ _ _ _ _ q1281 q1067 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q312 q647)
                                                                                  have q1283 := @Cash.Proof.both (NSA.Obj.El q2) _ q544 q316 q1262 q649 q722 q286 (Cash.Proof.node q722 q286) q1282 q1069 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q722 q286)
                                                                                  have q1284 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q722 q286) q931
                                                                                  have q1285 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q1278 q1275 q1280) (Cash.Proof.right0 _ _ _ _ _ q1283 q1284)
                                                                                    (@Cash.Proof.aj _ _ _ _)
                                                                                  have q1288 := Cash.Proof.both _ _ _ _ _ _ _ q1087 q445 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q34)
                                                                                  have q1289 := @Cash.Proof.left1 (NSA.Obj.El q2) _ q279 q533 q641 Cash.Proof.z q279 q728 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q279)
                                                                                  have q1290 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q44 (⟨3, 0, 0⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q1291 := Cash.Proof.left1 _ _ _ _ _ q1089 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q924 q36)
                                                                                  have q1292 := Cash.Proof.both _ _ _ _ _ _ _ q1291 q1152 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q1187)
                                                                                  have q1293 := Cash.Proof.both _ _ _ _ _ _ _ q1290 q1292 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q273 q1187)
                                                                                  have q1294 := Cash.Proof.both _ _ _ _ _ _ _ q1289 q1293 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q279 q1189)
                                                                                  have q1295 := Cash.Proof.both _ _ _ _ _ _ _ q1288 q1294 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q34 q1191)
                                                                                  have q1296 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.left0 _ _ q722 q286 _ q219 q1194 (@Cash.Proof.both _ _ q312 q647 q100 q542 q219 _ q219 q1098 q1158
                                                                                    (@Cash.Proof.azr _ _ q219)) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q219 q286)) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1194 q931)
                                                                                  have q1298 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q1299 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q1300 := Cash.Proof.both _ _ _ _ _ _ _ q952 q1299 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q1301 := @Cash.Proof.both (NSA.Obj.El q2) _ q210 q815 q273 q1187 Cash.Proof.z Cash.Proof.z Cash.Proof.z q479 q1300 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q1302 := @Cash.Proof.both (NSA.Obj.El q2) _ q298 q818 q279 q1189 Cash.Proof.z Cash.Proof.z Cash.Proof.z q374 q1301 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q1303 := Cash.Proof.both _ _ _ _ _ _ _ q1298 q1302 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q1304 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q37 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  have q1305 := Cash.Proof.both _ _ _ _ _ _ _ q1304 q388 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q1306 := @Cash.Proof.both (NSA.Obj.El q2) _ q1075 q795 q1194 q931 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1305 q971 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q1307 := @Cash.Proof.both (NSA.Obj.El q2) _ (Cash.Proof.node q304 (Cash.Proof.node q298 q818)) (Cash.Proof.node q1075 q795) (Cash.Proof.node q34 q1191)
                                                                                    (Cash.Proof.node q1194 q931) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1303 q1306 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q1313 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q16 q4) q405 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q981)
                                                                                  have q1314 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q1313 (And.left q1006)
                                                                                  have q1315 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL (NSA.Obj.El q2) q16 q747)
                                                                                  have q1316 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1315 rfl
                                                                                  let q1317 := Cash.Proof.pre q4 1 q747
                                                                                  let q1318 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1317
                                                                                  have q1319 := Cash.Proof.mulR _ _ _ _ _ _ q1316 q503 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q1318 q497)
                                                                                  have q1320 := Cash.Proof.mulR _ _ _ _ _ _ q1124 q514 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q602 q516)
                                                                                  have q1321 := @Cash.Proof.ajs (NSA.Obj.El q2) q16 (Cash.Proof.node q497 q1318) (Cash.Proof.node q602 q516)
                                                                                  have q1323 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q508) rfl
                                                                                  have q1324 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q515) rfl
                                                                                  have q1325 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q602 q516 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q509 q594 (Cash.Proof.node q509 q594) q1323 q1324
                                                                                    (@Cash.Proof.aj (NSA.Obj.El q2) q16 q509 q594)
                                                                                  have q1326 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q496) rfl
                                                                                  have q1327 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q1317) (@Eq.refl Bool true)
                                                                                  let q1328 := Cash.Proof.leaf ⟨0, 1, 0⟩ q1317
                                                                                  have q1329 := Cash.Proof.mulL _ _ _ _ _ _ q1326 q1327 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q583 q1328)
                                                                                  have q1330 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q509 q594) (Cash.Proof.node q583 q1328)
                                                                                  have q1332 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q170 rfl
                                                                                  have q1333 := Cash.Proof.mulR _ _ _ _ _ _ q1332 q581 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q185 q332)
                                                                                  have q1334 := Cash.Proof.preR q8 _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q17)
                                                                                  have q1335 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q1334 rfl
                                                                                  have q1336 := @Cash.Proof.mulR (NSA.Obj.El q2) _ q986 q131 q22 q778 q304 (Cash.Proof.node q304 q778) q1335 q579 (@Cash.Proof.ajs
                                                                                    (NSA.Obj.El q2) q16 q778 q304)
                                                                                  have q1337 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q304 q778) q796
                                                                                  have q1338 := Cash.Proof.preR q8 _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q20)
                                                                                  have q1339 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1338 rfl
                                                                                  have q1340 := @Cash.Proof.mulR (NSA.Obj.El q2) _ q986 q131 q21 q792 q332 (Cash.Proof.node q332 q792) q1339 q612 (@Cash.Proof.ajs
                                                                                    (NSA.Obj.El q2) q16 q792 q332)
                                                                                  have q1341 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q194 rfl
                                                                                  have q1342 := Cash.Proof.mulR _ _ _ _ _ _ q1341 q591 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q212 q296)
                                                                                  have q1343 := @Cash.Proof.ajs (NSA.Obj.El q2) q16 (Cash.Proof.node q332 q792) (Cash.Proof.node q212 q296)
                                                                                  let q1344 := Cash.Proof.node q212 q815
                                                                                  have q1345 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q212 q296 q778 q815 q1344 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q778 q296) (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q212 q815)
                                                                                  have q1346 := Cash.Proof.left1 _ _ _ _ _ q1345 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q304 q1344)
                                                                                  let q1347 := Cash.Proof.node q312 q185
                                                                                  have q1348 := @Cash.Proof.left0 (NSA.Obj.El q2) _ q332 q185 q332 q312 q1347 q347 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q312 q185)
                                                                                  have q1349 := Cash.Proof.right0 _ _ _ _ _ q1348 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1347 q792)
                                                                                  have q1350 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q304 q1344) (Cash.Proof.node q1347 q792)
                                                                                  have q1351 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q1336 q1333 q1337) (Cash.Proof.mulR _ _ _ _ _ _ q1340 q1342 q1343)
                                                                                    (Cash.Proof.both _ _ _ _ _ _ _ q1346 q1349 q1350)
                                                                                  have q1352 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q200) rfl
                                                                                  have q1353 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q777) rfl
                                                                                  let q1354 := Cash.Proof.leaf ⟨0, 2, 0⟩ q777
                                                                                  have q1355 := Cash.Proof.mulL _ _ _ _ _ _ q1353 q358 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1354 q115)
                                                                                  let q1356 := Cash.Proof.node q1354 q115
                                                                                  have q1357 := Cash.Proof.mulL _ _ _ _ _ _ q1352 q1355 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q298 q1356)
                                                                                  let q1358 := Cash.Proof.node q298 q1356
                                                                                  have q1359 := Cash.Proof.mulL _ _ _ _ _ _ q355 q1357 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q112 q1358)
                                                                                  have q1360 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q791) rfl
                                                                                  have q1361 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q184) rfl
                                                                                  have q1362 := Cash.Proof.mulL _ _ _ _ _ _ q366 q1361 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q125 q316)
                                                                                  let q1363 := Cash.Proof.node q125 q316
                                                                                  let q1364 := Cash.Proof.leaf ⟨2, 0, 0⟩ q791
                                                                                  have q1365 := Cash.Proof.mulL _ _ _ _ _ _ q1362 q1360 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1363 q1364)
                                                                                  have q1366 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q112 q1358) (Cash.Proof.node q1363 q1364)
                                                                                  have q1368 := Cash.Proof.preR q4 _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q747)
                                                                                  have q1369 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1368 rfl
                                                                                  let q1370 := Cash.Proof.node q929 q1318
                                                                                  have q1371 := @Cash.Proof.mulR (NSA.Obj.El q2) _ q981 q132 q986 q1318 q929 q1370 q1369 q927 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q1318 q929)
                                                                                  have q1372 := Cash.Proof.mulR _ _ _ _ _ _ q786 q1371 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q790 q1370)
                                                                                  have q1373 := Cash.Proof.mulL _ _ _ _ _ _ q1372 q500 (@Cash.Proof.ajs _ _ _ _)
                                                                                  have q1374 := Cash.Proof.mulR _ _ _ _ _ _ (@Cash.Proof.mulL _ _ q986 q131 q131 q924 q34 _ q923 q169 (@Cash.Proof.ajs _ _ q924 q34)) q1373
                                                                                    (@Cash.Proof.aj _ _ _ _)
                                                                                  have q1375 := Cash.Proof.mulL _ _ _ _ _ _ q611 (@Cash.Proof.mulR _ _ q145 _ q132 q212 q1020 q1021 q525 q520 (@Cash.Proof.aj _ _ q212 q1020))
                                                                                    (@Cash.Proof.both _ _ q610 q210 q212 q1020 q602 q1129 _ (@Cash.Proof.left0 _ _ q201 q602 q212 _ q602 (@Cash.Proof.cLeaf _ _ q200 _ _ (@Eq.refl Bool true))
                                                                                    (@Cash.Proof.azl (NSA.Obj.El q2) q16 q602)) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q210 q1020) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q602 q1129))
                                                                                  have q1376 := Cash.Proof.mulR _ _ _ _ _ _ q270 q1375 (@Cash.Proof.ajs _ _ q278 _)
                                                                                  let q1377 := Cash.Proof.node q1187 q516
                                                                                  have q1378 := @Cash.Proof.right0 (NSA.Obj.El q2) _ q36 q516 q924 q1187 q1377 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q924 q36) (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q1187 q516)
                                                                                  have q1379 := Cash.Proof.right1 _ _ _ _ _ q1378 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q210 q1377)
                                                                                  let q1380 := Cash.Proof.node q210 q1377
                                                                                  have q1381 := Cash.Proof.right1 _ _ _ _ _ q1379 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q602 q1380)
                                                                                  let q1382 := Cash.Proof.node q602 q1380
                                                                                  have q1383 := Cash.Proof.left1 _ _ _ _ _ q1381 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q34 q1382)
                                                                                  have q1384 := Cash.Proof.left0 _ _ _ _ _ q38 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q219 q497)
                                                                                  have q1385 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q184 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q1386 := Cash.Proof.both _ _ _ _ _ _ _ q1384 q1385 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q1022)
                                                                                  let q1387 := Cash.Proof.node q1370 q790
                                                                                  have q1388 := Cash.Proof.left0 _ _ _ _ _ q1386 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1022 q1387)
                                                                                  have q1389 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q34 q1382) (Cash.Proof.node q1022 q1387)
                                                                                  have q1390 := Cash.Proof.mulL _ _ _ _ _ _ q1374 q1376 (Cash.Proof.both _ _ _ _ _ _ _ q1383 q1388 q1389)
                                                                                  have q1391 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL (NSA.Obj.El q2) q16 q137)
                                                                                  have q1392 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q1391 rfl
                                                                                  let q1393 := Cash.Proof.leaf ⟨0, 1, 0⟩ q555
                                                                                  have q1394 := Cash.Proof.mulR _ _ _ _ _ _ q1392 q514 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1393 q516)
                                                                                  have q1395 := @Cash.Proof.aj (NSA.Obj.El q2) q16 q509 (Cash.Proof.node q1393 q516)
                                                                                  have q1396 := Cash.Proof.mulR _ _ _ _ _ _ q503 (Cash.Proof.mulR _ _ _ _ _ _ q527 q1394 q1395) (@Cash.Proof.ajs _ _ q497 _)
                                                                                  have q1398 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q508 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  let q1399 := Cash.Proof.node q1393 q523
                                                                                  have q1400 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q1393 q516 q516 q523 q1399 q521 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1393 q523)
                                                                                  have q1401 := Cash.Proof.left1 _ _ _ _ _ q1400 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1187 q1399)
                                                                                  let q1402 := Cash.Proof.node q1187 q1399
                                                                                  have q1403 := Cash.Proof.left1 _ _ _ _ _ q1401 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q210 q1402)
                                                                                  let q1404 := Cash.Proof.node q210 q1402
                                                                                  have q1405 := Cash.Proof.both _ _ _ _ _ _ _ q1398 q1403 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q1404)
                                                                                  have q1406 := @Cash.Proof.left1 (NSA.Obj.El q2) _ q34 q1382 (Cash.Proof.node q509 (Cash.Proof.node q1393 q516)) q1404 (Cash.Proof.node q34 q1404) q1405
                                                                                    (@Cash.Proof.aj (NSA.Obj.El q2) q16 q34 q1404)
                                                                                  have q1407 := Cash.Proof.left1 _ _ _ _ _ q541 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q219 q542)
                                                                                  have q1408 := @Cash.Proof.left0 (NSA.Obj.El q2) _ q1022 q1387 q497 q544 (Cash.Proof.node q544 q1387) q1407 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q544 q1387)
                                                                                  have q1409 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q34 q1404) (Cash.Proof.node q544 q1387)
                                                                                  have q1411 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q35 (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                                                                  let q1412 := Cash.Proof.node q90 q897
                                                                                  have q1413 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q90 q52 q36 q897 q1412 q1411 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q90 q897)
                                                                                  have q1414 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q924 q91) q1413 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q938 q1412)
                                                                                  let q1415 := Cash.Proof.node q938 q1412
                                                                                  have q1416 := Cash.Proof.left0 _ _ _ _ _ q1414 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1415 q1399)
                                                                                  have q1417 := Cash.Proof.both _ _ _ _ _ _ _ q459 q1416 (@Cash.Proof.aj _ _ q273 _)
                                                                                  have q1418 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q33 (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                                                                  have q1419 := Cash.Proof.right0 _ _ _ _ _ q1418 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q906 q86)
                                                                                  let q1420 := Cash.Proof.node q87 q907
                                                                                  have q1421 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q87 q88 q34 q907 q1420 q1419 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q87 q907)
                                                                                  let q1422 := Cash.Proof.node q273 (Cash.Proof.node q1415 q1399)
                                                                                  have q1423 := Cash.Proof.both _ _ _ _ _ _ _ q1421 q1417 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1420 q1422)
                                                                                  have q1424 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q37 (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) (⟨0, 6, 0⟩) rfl
                                                                                  let q1425 := Cash.Proof.node q913 q542
                                                                                  have q1426 := @Cash.Proof.left0 (NSA.Obj.El q2) _ q219 q542 q100 q913 q1425 q1424 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q913 q542)
                                                                                  have q1427 := Cash.Proof.left0 _ _ _ _ _ q1426 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1425 q1387)
                                                                                  let q1428 := Cash.Proof.node q1425 q1387
                                                                                  have q1429 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q1420 q1422) q1428
                                                                                  have q1431 := Cash.Proof.right1 _ _ _ _ _ q80 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q906)
                                                                                  let q1432 := Cash.Proof.node q87 q906
                                                                                  have q1433 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q87 q907 q67 q906 q1432 q1431 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q87 q906)
                                                                                  have q1434 := Cash.Proof.right0 _ _ _ _ _ q1433 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1432 q1422)
                                                                                  have q1435 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q1432 q1422) q1428
                                                                                  have q1437 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q777 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q1438 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q91 q924 q1354 q778 q1090 q1437 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q91 q778)
                                                                                  have q1439 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q35 (⟨0, 2, 0⟩) (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  let q1440 := Cash.Proof.node q90 q36
                                                                                  have q1441 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q90 q897 q115 q36 q1440 q1439 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q90 q36)
                                                                                  have q1442 := Cash.Proof.both _ _ _ _ _ _ _ q1438 q1441 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1090 q1440)
                                                                                  let q1443 := Cash.Proof.node q1090 q1440
                                                                                  have q1444 := Cash.Proof.right0 _ _ _ _ _ q1442 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1443 q1399)
                                                                                  let q1445 := Cash.Proof.node q1443 q1399
                                                                                  have q1446 := Cash.Proof.right1 _ _ _ _ _ q1444 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q273 q1445)
                                                                                  let q1447 := Cash.Proof.node q273 q1445
                                                                                  have q1448 := Cash.Proof.left1 _ _ _ _ _ q1446 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q298 q1447)
                                                                                  have q1449 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q33 (⟨0, 2, 0⟩) (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q1450 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q87 q906 q112 q34 (Cash.Proof.node q87 q34) q1449 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q87 q34)
                                                                                  have q1451 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q87 q34) (Cash.Proof.node q298 q1447)
                                                                                  have q1452 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q37 (⟨4, 0, 0⟩) (⟨0, 6, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  have q1453 := Cash.Proof.right0 _ _ _ _ _ q1452 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q219 q542)
                                                                                  have q1454 := @Cash.Proof.left0 (NSA.Obj.El q2) _ q125 q316 q1425 q544 q546 q1453 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q544 q316)
                                                                                  have q1455 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q791 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  let q1456 := Cash.Proof.node q792 q1318
                                                                                  have q1457 := @Cash.Proof.right0 (NSA.Obj.El q2) _ q929 q1318 q1364 q792 q1456 q1455 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q792 q1318)
                                                                                  have q1458 := Cash.Proof.right0 _ _ _ _ _ q1457 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1456 q790)
                                                                                  let q1459 := Cash.Proof.node q1456 q790
                                                                                  have q1460 := Cash.Proof.both _ _ _ _ _ _ _ q1454 q1458 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q546 q1459)
                                                                                  have q1461 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q1450 q1448 q1451) q1460 (@Cash.Proof.aj _ _ _ _)
                                                                                  have q1463 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q87 q34 q304 Cash.Proof.z q87 q1298 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q87)
                                                                                  have q1464 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q90 q36 q296 Cash.Proof.z q90 q1299 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q90)
                                                                                  let q1465 := Cash.Proof.node q341 q90
                                                                                  have q1466 := @Cash.Proof.left1 (NSA.Obj.El q2) _ q341 q296 q1440 q90 q1465 q1464 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q341 q90)
                                                                                  have q1467 := Cash.Proof.right1 _ _ _ _ _ q1466 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1090 q1465)
                                                                                  have q1468 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q555 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q1469 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q515 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q1470 := @Cash.Proof.both (NSA.Obj.El q2) _ q556 q594 q1393 q523 Cash.Proof.z q516 q516 q1468 q1469 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q516)
                                                                                  let q1471 := Cash.Proof.node q1090 q1465
                                                                                  have q1472 := Cash.Proof.both _ _ _ _ _ _ _ q1467 q1470 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1471 q516)
                                                                                  have q1473 := Cash.Proof.both _ _ _ _ _ _ _ q479 q1472 (@Cash.Proof.azl _ _ _)
                                                                                  have q1474 := Cash.Proof.left1 _ _ _ _ _ q1112 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q199)
                                                                                  let q1475 := Cash.Proof.node q199 q602
                                                                                  have q1476 := @Cash.Proof.left0 (NSA.Obj.El q2) _ q600 q602 q298 q199 q1475 q1474 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q199 q602)
                                                                                  let q1477 := Cash.Proof.node q1471 q516
                                                                                  have q1478 := Cash.Proof.both _ _ _ _ _ _ _ q1476 q1473 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1475 q1477)
                                                                                  have q1479 := @Cash.Proof.aj (NSA.Obj.El q2) q16 q87 (Cash.Proof.node q1475 q1477)
                                                                                  have q1480 := @Cash.Proof.left1 (NSA.Obj.El q2) _ q331 q312 q219 Cash.Proof.z q331 q1304 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q331)
                                                                                  have q1481 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q496 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  let q1482 := Cash.Proof.node q331 q497
                                                                                  have q1483 := @Cash.Proof.both (NSA.Obj.El q2) _ q348 q583 q219 q542 q331 q497 q1482 q1480 q1481 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q331 q497)
                                                                                  have q1484 := Cash.Proof.both _ _ _ _ _ _ _ q1483 q1119 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q1482)
                                                                                  have q1485 := @Cash.Proof.right0 (NSA.Obj.El q2) _ q546 q1459 (Cash.Proof.node q619 q286) q1482 (Cash.Proof.node q1482 q1459) q1484 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q1482 q1459)
                                                                                  have q1486 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q1463 q1478 q1479) q1485 (@Cash.Proof.aj _ _ _ _)
                                                                                  let q1488 := Cash.Proof.node q924 q411
                                                                                  have q1489 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q924 q411) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q413 q1488)
                                                                                  let q1490 := Cash.Proof.node q413 q1488
                                                                                  have q1491 := Cash.Proof.left1 _ _ _ _ _ q1489 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q74 q1490)
                                                                                  let q1492 := Cash.Proof.node q181 q931
                                                                                  have q1493 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q74 q1490) q1492
                                                                                  have q1494 := Cash.Proof.both _ _ _ _ _ _ _ q1491 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q931 q181) q1493
                                                                                  have q1495 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q933 q416 q1494
                                                                                  let q1497 := Cash.Proof.node q65 q924
                                                                                  have q1498 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q924 q65) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1497 q411)
                                                                                  let q1499 := Cash.Proof.node q1497 q411
                                                                                  have q1500 := Cash.Proof.left1 _ _ _ _ _ q1498 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q413 q1499)
                                                                                  let q1501 := Cash.Proof.node q413 q1499
                                                                                  have q1502 := Cash.Proof.left1 _ _ _ _ _ q1500 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q74 q1501)
                                                                                  have q1503 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q74 q1501) q1492
                                                                                  have q1505 := Cash.Proof.left0 _ _ _ _ _ q478 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q602)
                                                                                  have q1506 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q64 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q1507 := Cash.Proof.both _ _ _ _ _ _ _ q1506 q952 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q1508 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q191 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q1509 := @Cash.Proof.both (NSA.Obj.El q2) _ q341 q90 q192 q76 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1508 q703 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q1510 := @Cash.Proof.both (NSA.Obj.El q2) _ q1090 q1465 q1497 q411 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1507 q1509 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q1511 := @Cash.Proof.left0 (NSA.Obj.El q2) _ q1471 q516 q1499 Cash.Proof.z q516 q1510 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q516)
                                                                                  have q1512 := Cash.Proof.both _ _ _ _ _ _ _ q1505 q1511 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q602 q516)
                                                                                  have q1513 := Cash.Proof.both _ _ _ _ _ _ _ q934 q1512 (@Cash.Proof.azl _ _ _)
                                                                                  have q1514 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q180 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q1515 := @Cash.Proof.left0 (NSA.Obj.El q2) _ q331 q497 q181 Cash.Proof.z q497 q1514 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q497)
                                                                                  have q1516 := @Cash.Proof.left0 (NSA.Obj.El q2) _ q792 q1318 q929 Cash.Proof.z q1318 q969 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q1318)
                                                                                  have q1517 := @Cash.Proof.both (NSA.Obj.El q2) _ q1456 q790 q929 q928 q1318 Cash.Proof.z q1318 q1516 q970 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q1318)
                                                                                  have q1518 := @Cash.Proof.both (NSA.Obj.El q2) _ q1482 q1459 q181 q931 q497 q1318 (Cash.Proof.node q497 q1318) q1515 q1517 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q497 q1318)
                                                                                  have q1519 := Cash.Proof.both _ _ _ _ _ _ _ q1513 q1518 (@Cash.Proof.aj _ _ _ _)
                                                                                  have q1526 := fun (q129 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q99 q100)) =>
                                                                                    have q430 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q416 q129 q429 :);
                                                                                    have q454 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q430 q444 (Cash.Proof.both _ _ _ _ _ _ _ q450 q452 q453) :);
                                                                                    have q711 := (Cash.Proof.hadd _ _ _ _ _ q129 (Cash.Proof.hsq _ _ q72) (Cash.Proof.left0 _ _ _ _ _ q709 q710) :);
                                                                                    have q712 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q711 q444 (@Cash.Proof.both _ _ _ q100 _ q441 _ _ _
                                                                                    (@Cash.Proof.left0 _ _ q96 q708 _ q449 _ q448 (@Cash.Proof.aj _ _ q449 q708)) (@Cash.Proof.right0 _ _ q253 q255 q100 _ _ (@Cash.Proof.ajs _ _ q100 q253)
                                                                                    (@Cash.Proof.aj _ _ _ q255)) (@Cash.Proof.aj _ _ _ _)) :); have q920 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q430 q892 q919 :);
                                                                                    have q947 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q920 q933 q946 :); have q977 := (fun (q130 : Cash.Proof.Holds Cash.Proof.Kind.ge
                                                                                    (Cash.Proof.node q131 q132)) => have q353 := (Cash.Proof.hmul _ _ _ _ _ q130 q326 (Cash.Proof.mulL _ _ _ _ _ _ q336 q344 q352) :);
                                                                                    have q372 := (Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q353 q354 q371 :); have q373 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _
                                                                                    (@Cash.Proof.hsq _ _ _ q74 q70) q372 (@Cash.Proof.right0 _ _ _ _ q74 _ _ (@Cash.Proof.right0 _ _ q112 _ q74 _ _ (@Cash.Proof.aj _ _ q74 q112)
                                                                                    (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ _)) :); have q744 := (fun (q133 : Cash.Proof.Holds Cash.Proof.Kind.gt q135) => have q246 := (fun
                                                                                    (q243 : Cash.Proof.Holds Cash.Proof.Kind.eq q231) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q243 q133 q244) :); have q247 := (Or.resolve_right
                                                                                    (Or.imp q237 q241 (And.right q242)) q246 :); have q292 := (Cash.Proof.heqMul _ _ _ q247 (Cash.Proof.mulL _ _ _ _ _ _ q268 q282 q291) :);
                                                                                    have q398 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ q292 q322) q373 q397 :);
                                                                                    have q404 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.hsq _ _ _ q65 q61) q398 (Cash.Proof.right0 _ _ _ _ _ q402 q403) :);
                                                                                    have q476 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q404 q454 q475 :); have q491 := (fun
                                                                                    (q136 : Cash.Proof.Holds Cash.Proof.Kind.gt q138) => have q167 := (fun (q164 : Cash.Proof.Holds Cash.Proof.Kind.eq q152) => Cash.Proof.hfalse
                                                                                    (Cash.Proof.hadd _ _ _ _ _ q164 q136 q165) :); have q168 := (Or.resolve_right (Or.imp q158 q162 (And.right q163)) q167 :);
                                                                                    have q225 := (Cash.Proof.heqMul _ _ _ q168 (Cash.Proof.mulL _ _ _ _ _ _ q174 q216 q224) :);
                                                                                    have q490 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q225 q476 q489 :); (Cash.Proof.hfalse q490 :) :); have q679 := (Cash.Proof.hadd _ _ _ _ _
                                                                                    (Cash.Proof.heqMul _ _ _ q292 q322) (@Cash.Proof.hsq _ _ _ q74 q70) (Cash.Proof.left0 _ _ _ _ _ q676 q678) :); have q742 := (fun
                                                                                    (q492 : Cash.Proof.Holds Cash.Proof.Kind.ge q152) => have q561 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q407 q492 q150)
                                                                                    (Cash.Proof.mulR _ _ _ _ _ _ q550 q559 q560) :); have q574 := (Cash.Proof.heqMul _ _ _ q561 (Cash.Proof.mulL _ _ _ _ _ _ q570 q571 q573) :);
                                                                                    have q673 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q574 q652 q672 :);
                                                                                    have q702 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q673 q679 q701 :);
                                                                                    have q727 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q702 q712 q726 :);
                                                                                    have q741 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q549 q727 q740 :); (Cash.Proof.hfalse q741 :) :); (Or.elim (@Cash.Proof.branchStrong _ _ _ _
                                                                                    (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) q491 q742 :) :); have q841 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.hsq _ _ _ q65 q61) q372
                                                                                    (Cash.Proof.right0 _ _ _ _ _ q839 q840) :); have q975 := (fun (q745 : Cash.Proof.Holds Cash.Proof.Kind.ge q231) => have q758 := (Cash.Proof.heqMul _ _ _
                                                                                    (Cash.Proof.heq _ _ q432 q745 q229) (Cash.Proof.mulR _ _ _ _ _ _ q752 q756 q757) :); have q767 := (Cash.Proof.heqMul _ _ _ q758
                                                                                    (Cash.Proof.mulL _ _ _ _ _ _ q765 q761 q766) :); have q768 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q432 q745 q229) q63 :);
                                                                                    have q835 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q432 q745 q229) q834 :); have q842 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q835 q841
                                                                                    (@Cash.Proof.both _ _ q303 _ _ _ _ _ _ (@Cash.Proof.right0 _ _ q112 q838 q303 _ _ (@Cash.Proof.aj _ _ q303 q112) (@Cash.Proof.aj _ _ _ q838))
                                                                                    (@Cash.Proof.both _ _ q253 _ q369 q286 _ _ _ (@Cash.Proof.aj _ _ q253 q369) (@Cash.Proof.ajs _ _ _ q286) (@Cash.Proof.aj _ _ _ _))
                                                                                    (@Cash.Proof.aj _ _ _ _)) :); have q865 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _
                                                                                    (Cash.Proof.hmul _ _ _ _ _ q772 q436 q827) q842 q864 :); have q871 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q768 q865
                                                                                    (Cash.Proof.right0 _ _ _ _ _ q869 q870) :); have q973 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q871 q947
                                                                                    (Cash.Proof.both _ _ _ _ _ _ _ q960 q972 q757) :); have q974 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q767 q973
                                                                                    (@Cash.Proof.both _ _ _ q441 _ q755 _ _ _ (@Cash.Proof.both _ _ q264 q764 q303 q751 _ _ _ (@Cash.Proof.cLeaf _ _ q263 _ _ (@Eq.refl Bool true))
                                                                                    (@Cash.Proof.cLeaf _ _ q750 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)) (@Cash.Proof.both _ _ q253 q255 q311 q317 _ _ _
                                                                                    (@Cash.Proof.cLeaf _ _ q252 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf _ _ q254 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)) (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)) :); (Cash.Proof.hfalse q974 :) :); (Or.elim
                                                                                    (@Cash.Proof.branchStrong _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) q744 q975 :) :); have q1524 := (fun (q978 : Cash.Proof.Holds Cash.Proof.Kind.gt
                                                                                    (Cash.Proof.node q22 q21)) => have q1218 := (Cash.Proof.hmul _ _ _ _ _ q978 q578 (Cash.Proof.mulL _ _ _ _ _ _ q588 q1210 q1217) :);
                                                                                    have q1233 := (Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q1218 q1219 q1232 :);
                                                                                    have q1246 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q1233 q1234 q1245 :);
                                                                                    have q1267 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q129 q1246 q1266 :); have q1311 := (fun (q979 : Cash.Proof.Holds Cash.Proof.Kind.gt q981) =>
                                                                                    have q1010 := (fun (q1007 : Cash.Proof.Holds Cash.Proof.Kind.eq q995) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q1007 q979 q1008) :);
                                                                                    have q1011 := (Or.resolve_right (Or.imp q1001 q1005 (And.right q1006)) q1010 :); have q1019 := (Cash.Proof.heqMul _ _ _
                                                                                    (Cash.Proof.heqMul _ _ _ q1011 q1018) (Cash.Proof.mulL _ _ _ _ _ _ q501 q538 q548) :); have q1028 := (Cash.Proof.heqMul _ _ _
                                                                                    (Cash.Proof.heqMul _ _ _ q1011 q1018) q1027 :); have q1051 := (Cash.Proof.heqMul _ _ _ q1028 (Cash.Proof.mulL _ _ _ _ _ _ q1040 q1048 q1050) :);
                                                                                    have q1072 := (Cash.Proof.hadd _ _ _ _ _ q1019 q1051 (Cash.Proof.both _ _ _ _ _ _ _ q1065 q1070 q1071) :); have q1133 := (Cash.Proof.heqMul _ _ _
                                                                                    (Cash.Proof.heqMul _ _ _ q1011 q1018) q1132 :); have q1147 := (Cash.Proof.heqMul _ _ _ q1133 (Cash.Proof.mulL _ _ _ _ _ _ q1142 q1145 q1146) :);
                                                                                    have q1164 := (fun (q982 : Cash.Proof.Holds Cash.Proof.Kind.ge q983) => have q989 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q922 q982 q984)
                                                                                    (Cash.Proof.mulR _ _ _ _ _ _ q987 q930 q988) :); have q1086 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q129 (@Cash.Proof.hadd _ _ _ _ q74 q76 _
                                                                                    (@Cash.Proof.heqMul _ _ q986 q986 q74 (Cash.Proof.heq _ _ q922 q982 q984) q70) (Cash.Proof.hsq _ _ q72) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q74 q76))
                                                                                    (Cash.Proof.left0 _ _ _ _ _ q1084 q1085) :); have q1103 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q1082 q1086
                                                                                    (Cash.Proof.both _ _ _ _ _ _ _ q1097 q1101 q1102) :); have q1123 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q1072 q1103 q1122 :);
                                                                                    have q1162 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q1123 q1147 q1161 :); have q1163 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q989 q1162
                                                                                    (@Cash.Proof.both _ _ _ q931 q783 q795 _ _ _ (@Cash.Proof.both _ _ q764 q924 q751 q778 _ _ _ (@Cash.Proof.cLeaf _ _ q750 _ _ (@Eq.refl Bool true))
                                                                                    (@Cash.Proof.cLeaf _ _ q777 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)) (@Cash.Proof.both _ _ q929 q928 q792 q790 _ _ _
                                                                                    (@Cash.Proof.cLeaf _ _ q791 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf _ _ q789 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)) (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)) :); (Cash.Proof.hfalse q1163 :) :);
                                                                                    have q1286 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q1019 q1267 q1285 :); have q1287 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.hsq _ _ q63) q1147
                                                                                    (@Cash.Proof.right0 _ _ _ _ q67 _ _ (@Cash.Proof.right0 _ _ q54 _ q67 _ _ (@Cash.Proof.ajs _ _ q67 q54) (@Cash.Proof.aj _ _ _ _))
                                                                                    (@Cash.Proof.aj _ _ _ _)) :); have q1297 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q1286 q1287
                                                                                    (Cash.Proof.both _ _ _ _ _ _ _ q1295 q1296 q1196) :); have q1309 := (fun (q1165 : Cash.Proof.Holds Cash.Proof.Kind.gt q986) => have q1179 := (fun
                                                                                    (q1176 : Cash.Proof.Holds Cash.Proof.Kind.eq q983) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q1176 q1165 q1177) :); have q1180 := (Or.resolve_right
                                                                                    (Or.imp q1171 q1175 (And.right q921)) q1179 :); have q1186 := (Cash.Proof.heqMul _ _ _ q1180 (Cash.Proof.mulL _ _ _ _ _ _ q1184 q1182 q1185) :);
                                                                                    have q1209 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q1186 q1197) q1208 :);
                                                                                    have q1308 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q1209 q1297 q1307 :); (Cash.Proof.hfalse q1308 :) :); (Or.elim
                                                                                    (Cash.Proof.branchWeak _ _ q1177) q1164 q1309 :) :); have q1367 := (Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _
                                                                                    (Cash.Proof.hmul _ _ _ _ _ q978 q772 q1351) q354 (Cash.Proof.mulL _ _ _ _ _ _ q1359 q1365 q1366) :); have q1522 := (fun
                                                                                    (q1312 : Cash.Proof.Holds Cash.Proof.Kind.ge q995) => have q1322 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q1314 q1312 q993)
                                                                                    (Cash.Proof.mulR _ _ _ _ _ _ q1319 q1320 q1321) :); have q1331 := (Cash.Proof.heqMul _ _ _ q1322 (Cash.Proof.mulL _ _ _ _ _ _ q1325 q1329 q1330) :);
                                                                                    have q1397 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q1314 q1312 q993) q1396 :); have q1410 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _
                                                                                    (Cash.Proof.hmul _ _ _ _ _ q772 q578 q1390) q1397 (Cash.Proof.both _ _ _ _ _ _ _ q1406 q1408 q1409) :);
                                                                                    have q1430 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q1410 q129 (Cash.Proof.both _ _ _ _ _ _ _ q1423 q1427 q1429) :);
                                                                                    have q1436 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hsq _ _ q63) q1430 (Cash.Proof.right0 _ _ _ _ _ q1434 q1435) :);
                                                                                    have q1462 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q1367 q1436 q1461 :);
                                                                                    have q1487 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q624 q1462 q1486 :); have q1496 := (Cash.Proof.heqMul _ _ _
                                                                                    (Cash.Proof.heq _ _ q1314 q1312 q993) q61 :); have q1504 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q1495 q1496
                                                                                    (Cash.Proof.left0 _ _ _ _ _ q1502 q1503) :); have q1520 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q1487 q1504 q1519 :);
                                                                                    have q1521 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q1331 q1520 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.both _ _ q509 q594 q602 q516 _ _ _
                                                                                    (@Cash.Proof.cLeaf _ _ q508 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf _ _ q515 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)) (@Cash.Proof.both _ _ q583 q1328 q497 q1318 _ _ _ (@Cash.Proof.cLeaf _ _ q496 _ _ (@Eq.refl Bool true))
                                                                                    (@Cash.Proof.cLeaf _ _ q1317 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)) (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)) :); (Cash.Proof.hfalse q1521 :) :); (Or.elim (Cash.Proof.branchStrong _ _ q993) q1311 q1522 :) :);
                                                                                    (Or.elim (@Cash.Proof.branchWeak _ _ _ _ (@Cash.Proof.both _ _ _ _ q22 q21 _ _ _ q18 (@Cash.Proof.cLeaf _ _ q20 _ _ rfl) (@Cash.Proof.azl
                                                                                       (NSA.Obj.El q2) q16 Cash.Proof.z))) q977 q1524 :)
                                                                                  have q1532 := Cash.Proof.hsq _ _ (@Cash.Proof.mulL _ _ q131 q132 _ _ _ _ (@Cash.Proof.mulR _ _ q131 q132 q131 q34 q182 _ q169 q172
                                                                                    (@Cash.Proof.aj _ _ q34 q182)) (@Cash.Proof.mulR _ _ q131 q132 q132 q182 q36 _ q177 q188 (@Cash.Proof.ajs _ _ q182 q36)) q39)
                                                                                  have q1534 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q73) rfl
                                                                                  have q1536 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q66) rfl
                                                                                  let q1537 := Cash.Proof.leaf ⟨0, 1, 1⟩ q73
                                                                                  let q1538 := Cash.Proof.leaf ⟨0, 1, 1⟩ q66
                                                                                  have q1541 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q75) rfl
                                                                                  let q1542 := Cash.Proof.leaf ⟨0, 1, 1⟩ q75
                                                                                  have q1543 := @Cash.Proof.ajs (NSA.Obj.El q2) q16 q1542 (Cash.Proof.node q1537 q1538)
                                                                                  have q1546 := @Cash.Proof.hpos (NSA.Obj.El q2) q16 (⟨1, 0, 1⟩) rfl
                                                                                  have q1547 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q44) rfl
                                                                                  have q1548 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q64) rfl
                                                                                  have q1549 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q75) rfl
                                                                                  have q1550 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q35) rfl
                                                                                  have q1551 := Cash.Proof.mulL _ _ _ _ _ _ q1549 q1550 (@Cash.Proof.aj _ _ _ q296)
                                                                                  let q1552 := Cash.Proof.leaf ⟨1, 0, 1⟩ q64
                                                                                  let q1553 := Cash.Proof.leaf ⟨1, 0, 1⟩ q75
                                                                                  let q1554 := Cash.Proof.node q1553 q296
                                                                                  have q1555 := Cash.Proof.mulL _ _ _ _ _ _ q1548 q1551 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1552 q1554)
                                                                                  let q1556 := Cash.Proof.node q1552 q1554
                                                                                  have q1557 := Cash.Proof.mulL _ _ _ _ _ _ q1547 q1555 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q210 q1556)
                                                                                  have q1558 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q73) rfl
                                                                                  have q1559 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q33) rfl
                                                                                  have q1560 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q66) rfl
                                                                                  have q1561 := Cash.Proof.mulL _ _ _ _ _ _ q1559 q1560 (@Cash.Proof.aj _ _ q304 _)
                                                                                  let q1562 := Cash.Proof.leaf ⟨1, 0, 1⟩ q73
                                                                                  let q1563 := Cash.Proof.leaf ⟨1, 0, 1⟩ q66
                                                                                  let q1564 := Cash.Proof.node q304 q1563
                                                                                  have q1565 := Cash.Proof.mulL _ _ _ _ _ _ q1558 q1561 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1562 q1564)
                                                                                  let q1566 := Cash.Proof.node q1562 q1564
                                                                                  have q1567 := @Cash.Proof.aj (NSA.Obj.El q2) q16 q1566 (Cash.Proof.node q210 q1556)
                                                                                  have q1568 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q37) rfl
                                                                                  have q1569 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q1565 q1557 q1567) q1568 (@Cash.Proof.aj _ _ _ q312)
                                                                                  have q1570 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q64 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                                                  let q1571 := Cash.Proof.leaf ⟨0, 1, 1⟩ q64
                                                                                  have q1572 := @Cash.Proof.right0 (NSA.Obj.El q2) _ q1552 q1554 q1571 Cash.Proof.z q1554 q1570 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q1554)
                                                                                  have q1573 := Cash.Proof.right1 _ _ _ _ _ q1572 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q210 q1554)
                                                                                  let q1574 := Cash.Proof.node q210 q1554
                                                                                  have q1575 := Cash.Proof.right1 _ _ _ _ _ q1573 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1566 q1574)
                                                                                  have q1576 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q1566 q1574) q312
                                                                                  have q1578 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q64) rfl
                                                                                  have q1580 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q73 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                                                  have q1581 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q66 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                                                  have q1582 := Cash.Proof.right1 _ _ _ _ _ q1581 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q304)
                                                                                  have q1583 := @Cash.Proof.both (NSA.Obj.El q2) _ q1537 q1538 q1562 q1564 Cash.Proof.z q304 q304 q1580 q1582 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q304)
                                                                                  have q1584 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q75 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                                                  have q1585 := Cash.Proof.right0 _ _ _ _ _ q1584 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q296)
                                                                                  have q1586 := @Cash.Proof.both (NSA.Obj.El q2) _ q273 q1542 q210 q1554 Cash.Proof.z q296 q296 q730 q1585 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q296)
                                                                                  have q1587 := @Cash.Proof.both (NSA.Obj.El q2) _ (Cash.Proof.node q1537 q1538) (Cash.Proof.node q273 q1542) q1566 q1574 q304 q296
                                                                                    (Cash.Proof.node q304 q296) q1583 q1586 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q304 q296)
                                                                                  have q1588 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q304 q296) q312
                                                                                  have q1593 := Cash.Proof.preR q4 _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q134)
                                                                                  have q1594 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1593 rfl
                                                                                  let q1595 := Cash.Proof.pre q4 1 q134
                                                                                  let q1596 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1595
                                                                                  have q1597 := Cash.Proof.mulR _ _ _ _ _ _ q1594 q754 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q1596 q317)
                                                                                  have q1598 := Cash.Proof.mulR _ _ _ _ _ _ q439 q1597 (@Cash.Proof.aj _ _ q253 _)
                                                                                  have q1599 := Cash.Proof.mulR _ _ _ _ _ _ q746 q1598 (@Cash.Proof.aj _ _ q303 _)
                                                                                  have q1601 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q1595) (@Eq.refl Bool true)
                                                                                  let q1602 := Cash.Proof.leaf ⟨0, 1, 0⟩ q1595
                                                                                  have q1603 := Cash.Proof.mulL _ _ _ _ _ _ q760 q1601 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q255 q1602)
                                                                                  have q1604 := @Cash.Proof.aj (NSA.Obj.El q2) q16 q311 (Cash.Proof.node q255 q1602)
                                                                                  have q1605 := Cash.Proof.mulL _ _ _ _ _ _ q762 (Cash.Proof.mulL _ _ _ _ _ _ q309 q1603 q1604) (@Cash.Proof.aj _ _ q264 _)
                                                                                  have q1611 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q33) rfl
                                                                                  have q1612 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q200) rfl
                                                                                  have q1613 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q508) rfl
                                                                                  have q1614 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q298 q533 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q201 q602 q610 q1612 q1613 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q201 q602)
                                                                                  have q1615 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q44) rfl
                                                                                  have q1616 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q515) rfl
                                                                                  have q1617 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q35) rfl
                                                                                  let q1618 := Cash.Proof.leaf ⟨0, 1, 1⟩ q35
                                                                                  have q1619 := Cash.Proof.mulL _ _ _ _ _ _ q1578 q1617 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1571 q1618)
                                                                                  let q1620 := Cash.Proof.node q1571 q1618
                                                                                  have q1621 := Cash.Proof.mulL _ _ _ _ _ _ q1619 q1616 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1620 q594)
                                                                                  let q1622 := Cash.Proof.leaf ⟨0, 1, 1⟩ q44
                                                                                  let q1623 := Cash.Proof.node q1620 q594
                                                                                  have q1624 := Cash.Proof.mulL _ _ _ _ _ _ q1615 q1621 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1622 q1623)
                                                                                  let q1625 := Cash.Proof.node q1622 q1623
                                                                                  have q1626 := Cash.Proof.mulL _ _ _ _ _ _ q1614 q1624 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q610 q1625)
                                                                                  have q1627 := Cash.Proof.mulL _ _ _ _ _ _ q1611 q1626 (@Cash.Proof.aj _ _ _ _)
                                                                                  have q1628 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q37) rfl
                                                                                  have q1629 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q496) rfl
                                                                                  have q1630 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q219 q542 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q332 q583 q585 q1628 q1629 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q332 q583)
                                                                                  have q1631 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q184) rfl
                                                                                  have q1632 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q544 q316 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q585 q257 q587 q1630 q1631 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q585 q257)
                                                                                  let q1633 := Cash.Proof.leaf ⟨0, 1, 1⟩ q33
                                                                                  let q1634 := Cash.Proof.node q610 q1625
                                                                                  have q1635 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q1633 q1634) q587
                                                                                  let q1638 := Cash.Proof.node q1633 q1538
                                                                                  have q1639 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1633 q1538) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1537 q1638)
                                                                                  let q1640 := Cash.Proof.node q1537 q1638
                                                                                  have q1641 := Cash.Proof.left0 _ _ _ _ _ q1639 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1640 q1634)
                                                                                  have q1642 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q1640 q1634) q587
                                                                                  let q1644 := Cash.Proof.node q1542 q1618
                                                                                  have q1645 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1542 q1618) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1571 q1644)
                                                                                  let q1646 := Cash.Proof.node q1571 q1644
                                                                                  have q1647 := Cash.Proof.right0 _ _ _ _ _ q1645 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1646 q594)
                                                                                  let q1648 := Cash.Proof.node q1646 q594
                                                                                  have q1649 := Cash.Proof.right1 _ _ _ _ _ q1647 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1622 q1648)
                                                                                  let q1650 := Cash.Proof.node q1622 q1648
                                                                                  have q1651 := Cash.Proof.right1 _ _ _ _ _ q1649 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q610 q1650)
                                                                                  let q1652 := Cash.Proof.node q610 q1650
                                                                                  have q1653 := Cash.Proof.right1 _ _ _ _ _ q1651 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1640 q1652)
                                                                                  have q1654 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q1640 q1652) q587
                                                                                  have q1656 := Cash.Proof.mulL _ _ _ _ _ _ (@Cash.Proof.mulL _ _ q34 q1021 _ q54 _ _ q1134 (@Cash.Proof.mulL _ _ q212 q1020 _ q298 q1137 _ q1352 q1138
                                                                                    (@Cash.Proof.aj _ _ q298 q1137)) (@Cash.Proof.aj _ _ q54 _)) (@Cash.Proof.mulL _ _ q1022 q185 _ _ q316 _ q1145 q1361 (@Cash.Proof.aj _ _ _ q316))
                                                                                    (@Cash.Proof.aj _ _ _ _)
                                                                                  have q1658 := Cash.Proof.hsq _ _ (@Cash.Proof.mulL _ _ q131 q234 _ _ _ _ q174 q282 (@Cash.Proof.both _ _ q34 q278 q281 q278 _ q1194 _
                                                                                    (@Cash.Proof.aj _ _ q34 q281) q1193 (@Cash.Proof.aj _ _ _ q1194)))
                                                                                  have q1659 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q33) rfl
                                                                                  have q1660 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q200) rfl
                                                                                  have q1661 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q44) rfl
                                                                                  have q1662 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q35) rfl
                                                                                  let q1663 := Cash.Proof.leaf ⟨1, 0, 1⟩ q44
                                                                                  let q1664 := Cash.Proof.leaf ⟨1, 0, 1⟩ q35
                                                                                  have q1665 := Cash.Proof.mulL _ _ _ _ _ _ q1661 q1662 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1663 q1664)
                                                                                  let q1666 := Cash.Proof.node q1663 q1664
                                                                                  have q1667 := Cash.Proof.mulL _ _ _ _ _ _ q1660 q1665 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q201 q1666)
                                                                                  let q1668 := Cash.Proof.leaf ⟨1, 0, 1⟩ q33
                                                                                  let q1669 := Cash.Proof.node q201 q1666
                                                                                  have q1670 := Cash.Proof.mulL _ _ _ _ _ _ q1659 q1667 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1668 q1669)
                                                                                  have q1671 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q37) rfl
                                                                                  have q1672 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q184) rfl
                                                                                  have q1673 := Cash.Proof.mulL _ _ _ _ _ _ q1671 q1672 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q182 q257)
                                                                                  have q1674 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q1668 q1669) q278
                                                                                  have q1675 := Cash.Proof.hmul _ _ _ _ _ q1658 q1546 (Cash.Proof.mulL _ _ _ _ _ _ q1670 q1673 q1674)
                                                                                  have q1676 := Cash.Proof.mulL _ _ _ _ _ _ q579 q746 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q304 q303)
                                                                                  have q1677 := Cash.Proof.mulR _ _ _ _ _ _ q1676 (@Cash.Proof.mulL _ _ q22 q135 _ q587 _ _ q586 q1598 (@Cash.Proof.both _ _ q585 q257 q253 _ _ _ _
                                                                                    (@Cash.Proof.ajs _ _ q585 q253) (@Cash.Proof.aj _ _ q257 _) (@Cash.Proof.aj _ _ _ _))) (@Cash.Proof.aj _ _ q306 _)
                                                                                  have q1678 := Cash.Proof.mulL _ _ _ _ _ _ q176 q612 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q185 q332)
                                                                                  have q1679 := Cash.Proof.mulL _ _ _ _ _ _ q512 (@Cash.Proof.mulR _ _ q145 _ q21 q201 q1211 q1212 q589
                                                                                    (@Cash.Proof.mulR _ _ q981 q132 q21 q594 q296 q1211 q593 q591 (@Cash.Proof.ajs _ _ q594 q296)) (@Cash.Proof.aj _ _ q201 q1211))
                                                                                    (@Cash.Proof.both _ _ q511 q273 q201 q1211 q509 _ _ (@Cash.Proof.left0 _ _ q212 q509 q201 _ q509 q211 (@Cash.Proof.azl _ _ q509))
                                                                                    (@Cash.Proof.aj _ _ q273 q1211) (@Cash.Proof.aj _ _ q509 _))
                                                                                  have q1680 := Cash.Proof.mulR _ _ _ _ _ _ q1678 q1679 (@Cash.Proof.ajs _ _ q796 _)
                                                                                  let q1681 := Cash.Proof.node q273 q1211
                                                                                  let q1682 := Cash.Proof.node q509 q1681
                                                                                  let q1683 := Cash.Proof.node q253 q1213
                                                                                  have q1684 := @Cash.Proof.left1 (NSA.Obj.El q2) _ q253 q585 q332 q1213 q1683 q1214 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q253 q1213)
                                                                                  let q1685 := Cash.Proof.node q317 q1596
                                                                                  have q1686 := Cash.Proof.left0 _ _ _ _ _ q218 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q1685)
                                                                                  have q1687 := Cash.Proof.both _ _ _ _ _ _ _ q1684 q1686 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1683 q1685)
                                                                                  have q1688 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q306 q1682) (Cash.Proof.node q1683 q1685)
                                                                                  have q1689 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q306 q1682) q1687 q1688
                                                                                  have q1690 := Cash.Proof.hmul _ _ _ _ _ q436 q578 (Cash.Proof.mulL _ _ _ _ _ _ q1677 q1680 q1689)
                                                                                  have q1691 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q44 (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨3, 0, 1⟩) rfl
                                                                                  have q1692 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q35 (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
                                                                                  let q1693 := Cash.Proof.node q1618 q594
                                                                                  have q1694 := @Cash.Proof.right0 (NSA.Obj.El q2) _ q296 q594 q1664 q1618 q1693 q1692 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1618 q594)
                                                                                  let q1695 := Cash.Proof.leaf ⟨3, 0, 1⟩ q44
                                                                                  have q1696 := Cash.Proof.both _ _ _ _ _ _ _ q1691 q1694 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1695 q1693)
                                                                                  let q1697 := Cash.Proof.node q201 q509
                                                                                  let q1698 := Cash.Proof.node q1695 q1693
                                                                                  have q1699 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q201 q509) q1696 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1697 q1698)
                                                                                  have q1700 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q33 (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
                                                                                  have q1701 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q303 q304 q1668 q1633 (Cash.Proof.node q303 q1633) q1700 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q303 q1633)
                                                                                  have q1702 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q303 q1633) (Cash.Proof.node q1697 q1698)
                                                                                  have q1703 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q37 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q1704 := Cash.Proof.right0 _ _ _ _ _ q1703 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q332 q583)
                                                                                  have q1705 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q253 q1213 q182 q585 (Cash.Proof.node q253 q585) q1704 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q253 q585)
                                                                                  have q1706 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q253 q585) (Cash.Proof.node q257 q1685)
                                                                                  have q1707 := Cash.Proof.both _ _ _ _ _ _ _ q1705 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q257 q1685) q1706
                                                                                  have q1708 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q1701 q1699 q1702) q1707 (@Cash.Proof.aj _ _ _ _)
                                                                                  have q1709 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q1675 q1690 q1708
                                                                                  have q1710 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q200 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q1711 := @Cash.Proof.right0 (NSA.Obj.El q2) _ q201 q509 q298 q212 q511 q1710 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q212 q509)
                                                                                  have q1712 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q35 (⟨2, 0, 0⟩) (⟨0, 1, 1⟩) (⟨3, 0, 1⟩) rfl
                                                                                  have q1713 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q515 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  let q1714 := Cash.Proof.leaf ⟨3, 0, 1⟩ q35
                                                                                  let q1715 := Cash.Proof.node q1714 q516
                                                                                  have q1716 := @Cash.Proof.both (NSA.Obj.El q2) _ q52 q523 q1618 q594 q1714 q516 q1715 q1712 q1713 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1714 q516)
                                                                                  have q1717 := Cash.Proof.right1 _ _ _ _ _ q1716 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1695 q1715)
                                                                                  let q1718 := Cash.Proof.node q1695 q1715
                                                                                  have q1719 := Cash.Proof.both _ _ _ _ _ _ _ q1711 q1717 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q511 q1718)
                                                                                  have q1720 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q33 (⟨2, 0, 0⟩) (⟨0, 1, 1⟩) (⟨3, 0, 1⟩) rfl
                                                                                  let q1721 := Cash.Proof.leaf ⟨3, 0, 1⟩ q33
                                                                                  have q1722 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q303 q1633 q54 q1721 (Cash.Proof.node q303 q1721) q1720 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q303 q1721)
                                                                                  have q1723 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q303 q1721) (Cash.Proof.node q511 q1718)
                                                                                  have q1724 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q37 (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                                                                                  have q1725 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q496 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  let q1726 := Cash.Proof.leaf ⟨0, 3, 0⟩ q37
                                                                                  have q1727 := Cash.Proof.both _ _ _ _ _ _ _ q1724 q1725 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1726 q497)
                                                                                  let q1728 := Cash.Proof.node q1726 q497
                                                                                  have q1729 := Cash.Proof.right1 _ _ _ _ _ q1727 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q253 q1728)
                                                                                  have q1730 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q184 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  let q1731 := Cash.Proof.node q185 q1685
                                                                                  have q1732 := @Cash.Proof.right0 (NSA.Obj.El q2) _ q257 q1685 q316 q185 q1731 q1730 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q185 q1685)
                                                                                  have q1733 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q253 q1728) q1731
                                                                                  have q1734 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q1722 q1719 q1723) (Cash.Proof.both _ _ _ _ _ _ _ q1729 q1732 q1733)
                                                                                    (@Cash.Proof.aj _ _ _ _)
                                                                                  have q1736 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q44 (⟨3, 0, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) rfl
                                                                                  have q1737 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q35 (⟨3, 0, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) rfl
                                                                                  let q1738 := Cash.Proof.node q1553 q1664
                                                                                  have q1739 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q1553 q296 q1714 q1664 q1738 q1737 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1553 q1664)
                                                                                  have q1740 := Cash.Proof.right1 _ _ _ _ _ q1739 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1552 q1738)
                                                                                  let q1741 := Cash.Proof.node q1552 q1738
                                                                                  have q1742 := Cash.Proof.left0 _ _ _ _ _ q1740 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1741 q516)
                                                                                  have q1743 := Cash.Proof.both _ _ _ _ _ _ _ q1736 q1742 (@Cash.Proof.aj _ _ q1663 _)
                                                                                  let q1744 := Cash.Proof.node q1663 (Cash.Proof.node q1741 q516)
                                                                                  have q1745 := Cash.Proof.left1 _ _ _ _ _ q1743 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q511 q1744)
                                                                                  have q1746 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q33 (⟨3, 0, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) rfl
                                                                                  let q1747 := Cash.Proof.node q1668 q1563
                                                                                  have q1748 := @Cash.Proof.right0 (NSA.Obj.El q2) _ q304 q1563 q1721 q1668 q1747 q1746 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1668 q1563)
                                                                                  let q1749 := Cash.Proof.node q303 q1562
                                                                                  have q1750 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q303 q1562) q1748 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1749 q1747)
                                                                                  have q1751 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q1749 q1747) (Cash.Proof.node q511 q1744)
                                                                                  have q1752 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q37 (⟨0, 3, 0⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q1753 := @Cash.Proof.left0 (NSA.Obj.El q2) _ q1726 q497 q312 q182 q499 q1752 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q182 q497)
                                                                                  have q1754 := @Cash.Proof.left1 (NSA.Obj.El q2) _ q253 q1728 q312 q499 (Cash.Proof.node q253 q499) q1753 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q253 q499)
                                                                                  have q1755 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q253 q499) q1731
                                                                                  have q1756 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q1750 q1745 q1751) (Cash.Proof.left0 _ _ _ _ _ q1754 q1755)
                                                                                    (@Cash.Proof.aj _ _ _ _)
                                                                                  have q1758 := Cash.Proof.right1 _ _ _ _ _ q1580 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q303)
                                                                                  have q1759 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q33 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                                                  have q1760 := Cash.Proof.both _ _ _ _ _ _ _ q1759 q1581 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q1761 := @Cash.Proof.both (NSA.Obj.El q2) _ q1537 q1638 q1749 q1747 q303 Cash.Proof.z q303 q1758 q1760 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q303)
                                                                                  have q1762 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q200 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q1763 := Cash.Proof.both _ _ _ _ _ _ _ q1762 q1398 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q1764 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q44 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                                                  have q1765 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q35 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                                                  have q1766 := Cash.Proof.both _ _ _ _ _ _ _ q1584 q1765 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q1767 := @Cash.Proof.both (NSA.Obj.El q2) _ q1571 q1644 q1552 q1738 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1570 q1766 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q1768 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q515 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q1769 := @Cash.Proof.both (NSA.Obj.El q2) _ q1646 q594 q1741 q516 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1767 q1768 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q1770 := Cash.Proof.both _ _ _ _ _ _ _ q1764 q1769 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q1771 := @Cash.Proof.both (NSA.Obj.El q2) _ q610 q1650 q511 q1744 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1763 q1770 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q1772 := @Cash.Proof.both (NSA.Obj.El q2) _ q1640 q1652 (Cash.Proof.node q1749 q1747) (Cash.Proof.node q511 q1744) q303 Cash.Proof.z q303 q1761 q1771
                                                                                    (@Cash.Proof.azr (NSA.Obj.El q2) q16 q303)
                                                                                  have q1773 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q1774 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q496 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q1775 := @Cash.Proof.both (NSA.Obj.El q2) _ q332 q583 q182 q497 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1773 q1774 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q1776 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q253 q499 q585 Cash.Proof.z q253 q1775 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q253)
                                                                                  have q1777 := Cash.Proof.right0 _ _ _ _ _ q218 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q1685)
                                                                                  have q1778 := @Cash.Proof.both (NSA.Obj.El q2) _ q585 q257 (Cash.Proof.node q253 q499) q1731 q253 q1685 (Cash.Proof.node q253 q1685) q1776 q1777
                                                                                    (@Cash.Proof.aj (NSA.Obj.El q2) q16 q253 q1685)
                                                                                  have q1779 := Cash.Proof.both _ _ _ _ _ _ _ q1772 q1778 (@Cash.Proof.aj _ _ q303 _)
                                                                                  have q1781 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q263 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q1782 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q254 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q1783 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q1595 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q1784 := @Cash.Proof.both (NSA.Obj.El q2) _ q255 q1602 q317 q1596 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1782 q1783 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q1785 := @Cash.Proof.both (NSA.Obj.El q2) _ q311 (Cash.Proof.node q255 q1602) q253 q1685 Cash.Proof.z Cash.Proof.z Cash.Proof.z q468 q1784
                                                                                    (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q1786 := Cash.Proof.both _ _ _ _ _ _ _ q1781 q1785 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q1793 := Cash.Proof.preR q8 _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q141)
                                                                                  have q1794 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q1793 rfl
                                                                                  have q1795 := Cash.Proof.preR q8 _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q137)
                                                                                  have q1796 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1795 rfl
                                                                                  let q1797 := Cash.Proof.pre q8 1 q137
                                                                                  let q1798 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1797
                                                                                  have q1799 := Cash.Proof.mulL _ _ _ _ _ _ q1796 q1339 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1798 q792)
                                                                                  let q1800 := Cash.Proof.node q1798 q792
                                                                                  have q1801 := Cash.Proof.mulL _ _ _ _ _ _ q1794 q1799 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q928 q1800)
                                                                                  have q1802 := Cash.Proof.mulR _ _ _ _ _ _ q1801 q614 (@Cash.Proof.ajs _ _ _ _)
                                                                                  have q1803 := Cash.Proof.mulL _ _ _ _ _ _ q274 (@Cash.Proof.mulR _ _ q233 q132 _ _ q345 _ (@Cash.Proof.mulL _ _ q138 q21 q233 q413 q212 _ q409 q1341
                                                                                    (@Cash.Proof.aj _ _ q413 q212)) q592 (@Cash.Proof.aj _ _ _ q345)) (@Cash.Proof.both _ _ q201 q273 _ q345 q413 q464 _
                                                                                    (@Cash.Proof.right1 _ _ q413 q212 q201 _ q413 q1762 (@Cash.Proof.azr _ _ q413)) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q273 q345) (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q413 q464))
                                                                                  have q1804 := Cash.Proof.mulR _ _ _ _ _ _ q1802 q1803 (@Cash.Proof.ajs _ _ _ _)
                                                                                  let q1805 := Cash.Proof.node q778 q345
                                                                                  have q1806 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q778 q345) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q273 q1805)
                                                                                  let q1807 := Cash.Proof.node q273 q1805
                                                                                  have q1808 := Cash.Proof.right1 _ _ _ _ _ q1806 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q413 q1807)
                                                                                  let q1809 := Cash.Proof.node q413 q1807
                                                                                  have q1810 := Cash.Proof.left1 _ _ _ _ _ q1808 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q304 q1809)
                                                                                  have q1811 := Cash.Proof.both _ _ _ _ _ _ _ q618 q1385 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q348)
                                                                                  let q1812 := Cash.Proof.node q1800 q928
                                                                                  have q1813 := Cash.Proof.right0 _ _ _ _ _ q1811 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q348 q1812)
                                                                                  have q1814 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q304 q1809) (Cash.Proof.node q348 q1812)
                                                                                  have q1815 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q1336 q1333 q1337) q1804 (Cash.Proof.both _ _ _ _ _ _ _ q1810 q1813 q1814)
                                                                                  have q1817 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q198) rfl
                                                                                  have q1818 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q191) rfl
                                                                                  have q1819 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q413 q341 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q199 q192 (Cash.Proof.node q199 q192) q1817 q1818
                                                                                    (@Cash.Proof.aj (NSA.Obj.El q2) q16 q199 q192)
                                                                                  have q1820 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q180) rfl
                                                                                  have q1821 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q1797) (@Eq.refl Bool true)
                                                                                  let q1822 := Cash.Proof.leaf ⟨0, 1, 0⟩ q1797
                                                                                  have q1823 := Cash.Proof.mulL _ _ _ _ _ _ q1820 q1821 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q181 q1822)
                                                                                  have q1824 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q199 q192) (Cash.Proof.node q181 q1822)
                                                                                  let q1832 := Cash.Proof.node q201 q1187
                                                                                  have q1833 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q201 q36 q924 q1187 q1832 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q924 q36) (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q201 q1187)
                                                                                  have q1834 := Cash.Proof.left1 _ _ _ _ _ q1833 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q34 q1832)
                                                                                  let q1835 := Cash.Proof.node q219 q257
                                                                                  have q1836 := @Cash.Proof.right0 (NSA.Obj.El q2) _ q182 q257 q182 q219 q1835 q38 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q219 q257)
                                                                                  have q1837 := Cash.Proof.left0 _ _ _ _ _ q1836 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1835 q929)
                                                                                  have q1838 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q34 q1832) (Cash.Proof.node q1835 q929)
                                                                                  have q1839 := Cash.Proof.mulL _ _ _ _ _ _ (@Cash.Proof.mulR _ _ q131 q132 _ _ _ _ (@Cash.Proof.mulL _ _ q986 q131 q131 q924 q34 _ q923 q169
                                                                                    (@Cash.Proof.ajs _ _ q924 q34)) (@Cash.Proof.mulL _ _ q986 q131 q132 q929 q182 _ q927 q172 (@Cash.Proof.ajs _ _ q929 q182)) (@Cash.Proof.aj _ _ _ _))
                                                                                    (@Cash.Proof.mulR _ _ q131 q132 q234 q278 _ _ q270 (@Cash.Proof.mulL _ _ q233 q132 q132 q201 q36 _ q272 q188 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q201 q36))
                                                                                    (@Cash.Proof.ajs _ _ q278 _)) (Cash.Proof.both _ _ _ _ _ _ _ q1834 q1837 q1838)
                                                                                  have q1840 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q777) rfl
                                                                                  let q1841 := Cash.Proof.leaf ⟨2, 0, 0⟩ q777
                                                                                  have q1842 := Cash.Proof.mulL _ _ _ _ _ _ q1840 q1135 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1841 q52)
                                                                                  let q1843 := Cash.Proof.node q1841 q52
                                                                                  have q1844 := Cash.Proof.mulL _ _ _ _ _ _ q356 q1842 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q279 q1843)
                                                                                  let q1845 := Cash.Proof.node q279 q1843
                                                                                  have q1846 := Cash.Proof.mulL _ _ _ _ _ _ q1134 q1844 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q54 q1845)
                                                                                  have q1847 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q791) rfl
                                                                                  have q1848 := Cash.Proof.mulL _ _ _ _ _ _ q1143 q364 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q100 q286)
                                                                                  let q1849 := Cash.Proof.node q100 q286
                                                                                  let q1850 := Cash.Proof.leaf ⟨0, 2, 0⟩ q791
                                                                                  have q1851 := Cash.Proof.mulL _ _ _ _ _ _ q1848 q1847 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1849 q1850)
                                                                                  let q1852 := Cash.Proof.node q1849 q1850
                                                                                  have q1853 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q54 q1845) q1852
                                                                                  let q1856 := Cash.Proof.node q1571 q1841
                                                                                  have q1857 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q1841 q1571) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1856 q52)
                                                                                  let q1858 := Cash.Proof.node q1856 q52
                                                                                  have q1859 := Cash.Proof.left1 _ _ _ _ _ q1857 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q279 q1858)
                                                                                  let q1860 := Cash.Proof.node q279 q1858
                                                                                  have q1861 := Cash.Proof.left1 _ _ _ _ _ q1859 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q54 q1860)
                                                                                  have q1862 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q54 q1860) q1852
                                                                                  let q1865 := Cash.Proof.node q1542 q52
                                                                                  have q1866 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1542 q52) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q192 q1865)
                                                                                  let q1867 := Cash.Proof.node q192 q1865
                                                                                  have q1868 := Cash.Proof.right1 _ _ _ _ _ q1866 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1856 q1867)
                                                                                  let q1869 := Cash.Proof.node q1856 q1867
                                                                                  have q1870 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q199 q279) q1868 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q600 q1869)
                                                                                  let q1871 := Cash.Proof.node q54 q1538
                                                                                  let q1872 := Cash.Proof.node q600 q1869
                                                                                  have q1873 := Cash.Proof.right1 _ _ _ _ _ q1870 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1871 q1872)
                                                                                  let q1874 := Cash.Proof.node q427 q286
                                                                                  have q1875 := @Cash.Proof.right0 (NSA.Obj.El q2) _ q100 q286 q181 q427 q1874 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q181 q100) (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q427 q286)
                                                                                  let q1876 := Cash.Proof.node q1822 q1850
                                                                                  have q1877 := Cash.Proof.both _ _ _ _ _ _ _ q1875 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1822 q1850) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1874 q1876)
                                                                                  have q1878 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q1871 q1872) (Cash.Proof.node q1874 q1876)
                                                                                  have q1880 := Cash.Proof.mulR _ _ _ _ _ _ (@Cash.Proof.mulL _ _ q145 q132 q131 q185 q182 _ q176 q177 (@Cash.Proof.ajs _ _ q185 q182))
                                                                                    (@Cash.Proof.mulL _ _ q145 q132 _ _ _ _ (@Cash.Proof.mulR _ _ q145 q132 q145 q273 q212 _ q42 q208 (@Cash.Proof.ajs _ _ q273 q212))
                                                                                    (@Cash.Proof.mulR _ _ q145 q132 q132 q212 q36 _ q525 q188 (@Cash.Proof.aj _ _ q212 q36)) (@Cash.Proof.both _ _ q212 q273 q212 q36 q298 q280 _ q531
                                                                                    (@Cash.Proof.aj (NSA.Obj.El q2) q16 q273 q36) (@Cash.Proof.aj _ _ q298 q280))) (@Cash.Proof.ajs _ _ _ _)
                                                                                  have q1881 := Cash.Proof.mulL _ _ _ _ _ _ (@Cash.Proof.mulR _ _ q131 _ q131 q34 _ _ q169 (@Cash.Proof.mulR _ _ q145 q132 q131 q185 q182 _ q493 q172
                                                                                    (@Cash.Proof.ajs _ _ q185 q182)) (@Cash.Proof.aj _ _ q34 _)) q1880 (@Cash.Proof.both _ _ q34 _ _ _ _ q1099 _ (@Cash.Proof.aj _ _ q34 _)
                                                                                    (@Cash.Proof.both _ _ q182 q185 q182 q185 q219 q316 q1099 q38 q540 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q219 q316)) (@Cash.Proof.aj _ _ _ q1099))
                                                                                  have q1882 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q200) rfl
                                                                                  have q1883 := Cash.Proof.mulL _ _ _ _ _ _ q1882 q1665 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q212 q1666)
                                                                                  let q1884 := Cash.Proof.node q212 q1666
                                                                                  have q1885 := Cash.Proof.mulL _ _ _ _ _ _ q1659 q1883 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1668 q1884)
                                                                                  have q1886 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q184) rfl
                                                                                  have q1887 := Cash.Proof.mulL _ _ _ _ _ _ q1671 q1886 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q182 q185)
                                                                                  have q1888 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q1668 q1884) (Cash.Proof.node q182 q185)
                                                                                  have q1889 := Cash.Proof.hmul _ _ _ _ _ (Cash.Proof.hsq _ _ q1881) q1546 (Cash.Proof.mulL _ _ _ _ _ _ q1885 q1887 q1888)
                                                                                  have q1890 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1334 rfl
                                                                                  have q1891 := @Cash.Proof.mulR (NSA.Obj.El q2) _ q986 q131 q131 q924 q34 (Cash.Proof.node q34 q924) q1890 q169 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q924 q34)
                                                                                  have q1892 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q777 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                  let q1893 := Cash.Proof.node q74 q34
                                                                                  have q1894 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q74 q34) q1892 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1893 q1841)
                                                                                  have q1895 := Cash.Proof.mulL _ _ _ _ _ _ q930 q173 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q931 q278)
                                                                                  let q1896 := Cash.Proof.node q278 q931
                                                                                  have q1897 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q1893 q1841) q1896
                                                                                  have q1898 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q925 q1891 q1894) q1895 q1897
                                                                                  have q1899 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q1338 rfl
                                                                                  have q1900 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q233 q132 q986 q928 q929 q931 q1794 q1899 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q928 q929)
                                                                                  have q1901 := @Cash.Proof.mulR (NSA.Obj.El q2) _ q986 q131 q234 q931 q278 q1896 q1900 q270 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q931 q278)
                                                                                  have q1902 := @Cash.Proof.mulR (NSA.Obj.El q2) _ (Cash.Proof.node q986 q131) q234 q234 q1896 q281 (Cash.Proof.node q281 q1896) q1901
                                                                                    (Cash.Proof.mulL _ _ _ _ _ _ q274 q275 q277) (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q1896 q281)
                                                                                  let q1903 := Cash.Proof.node q1841 q36
                                                                                  have q1904 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1841 q36) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q273 q1903)
                                                                                  let q1905 := Cash.Proof.node q273 q1903
                                                                                  have q1906 := Cash.Proof.right1 _ _ _ _ _ q1904 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q279 q1905)
                                                                                  let q1907 := Cash.Proof.node q279 q1905
                                                                                  have q1908 := Cash.Proof.left1 _ _ _ _ _ q1906 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1893 q1907)
                                                                                  have q1909 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q791 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  have q1910 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q789 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  let q1911 := Cash.Proof.leaf ⟨0, 2, 0⟩ q789
                                                                                  have q1912 := Cash.Proof.both _ _ _ _ _ _ _ q1909 q1910 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1850 q1911)
                                                                                  let q1913 := Cash.Proof.node q1850 q1911
                                                                                  have q1914 := Cash.Proof.both _ _ _ _ _ _ _ q1193 q1912 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1194 q1913)
                                                                                  have q1915 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q1893 q1907) (Cash.Proof.node q1194 q1913)
                                                                                  have q1916 := Cash.Proof.mulL _ _ _ _ _ _ q1898 q1902 (Cash.Proof.both _ _ _ _ _ _ _ q1908 q1914 q1915)
                                                                                  have q1917 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q200) rfl
                                                                                  have q1918 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q777) rfl
                                                                                  let q1919 := Cash.Proof.node q778 q1618
                                                                                  have q1920 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q1841 q36 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q778 q1618 q1919 q1918 q1617 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q778 q1618)
                                                                                  have q1921 := Cash.Proof.mulL _ _ _ _ _ _ q1615 q1920 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1622 q1919)
                                                                                  let q1922 := Cash.Proof.node q1622 q1919
                                                                                  have q1923 := Cash.Proof.mulL _ _ _ _ _ _ q1917 q1921 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q212 q1922)
                                                                                  have q1924 := Cash.Proof.mulL _ _ _ _ _ _ (@Cash.Proof.mulL _ _ q74 q34 _ q1537 q1633 _ q1534 q1611 (@Cash.Proof.aj _ _ q1537 q1633)) q1923
                                                                                    (@Cash.Proof.aj _ _ _ _)
                                                                                  have q1925 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q184) rfl
                                                                                  have q1926 := Cash.Proof.mulL _ _ _ _ _ _ q1628 q1925 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q332 q185)
                                                                                  have q1927 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q791) rfl
                                                                                  have q1928 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q789) rfl
                                                                                  have q1929 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q1850 q1911 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q792 q790 q795 q1927 q1928 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q792 q790)
                                                                                  have q1930 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q1194 q1913 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q796 q795 (Cash.Proof.node q796 q795) q1926 q1929
                                                                                    (@Cash.Proof.aj (NSA.Obj.El q2) q16 q796 q795)
                                                                                  have q1931 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node (Cash.Proof.node q1537 q1633) (Cash.Proof.node q212 q1922)) (Cash.Proof.node q796 q795)
                                                                                  have q1933 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q33 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                                                  have q1934 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q1537 q1633 q1668 Cash.Proof.z q1537 q1933 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q1537)
                                                                                  have q1935 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q44 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                                                  have q1936 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q35 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                                                  have q1937 := Cash.Proof.right1 _ _ _ _ _ q1936 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q778)
                                                                                  have q1938 := @Cash.Proof.both (NSA.Obj.El q2) _ q1663 q1664 q1622 q1919 Cash.Proof.z q778 q778 q1935 q1937 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q778)
                                                                                  let q1939 := Cash.Proof.node q298 q778
                                                                                  have q1940 := @Cash.Proof.both (NSA.Obj.El q2) _ q212 q1666 q212 q1922 q298 q778 q1939 q531 q1938 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q298 q778)
                                                                                  have q1941 := @Cash.Proof.both (NSA.Obj.El q2) _ q1668 q1884 (Cash.Proof.node q1537 q1633) (Cash.Proof.node q212 q1922) q1537 q1939
                                                                                    (Cash.Proof.node q1537 q1939) q1934 q1940 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1537 q1939)
                                                                                  have q1942 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q1943 := Cash.Proof.both _ _ _ _ _ _ _ q1942 q540 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q316)
                                                                                  have q1944 := @Cash.Proof.right0 (NSA.Obj.El q2) _ q796 q795 (Cash.Proof.node q182 q185) q316 (Cash.Proof.node q316 q795) q1943 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q316 q795)
                                                                                  have q1945 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q1537 q1939) (Cash.Proof.node q316 q795)
                                                                                  have q1947 := @Cash.Proof.right0 (NSA.Obj.El q2) _ q1562 q1564 q1537 Cash.Proof.z q1564 q1580 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q1564)
                                                                                  let q1948 := Cash.Proof.node q1552 q778
                                                                                  have q1949 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q778 q1552) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1948 q1554)
                                                                                  let q1950 := Cash.Proof.node q1948 q1554
                                                                                  have q1951 := Cash.Proof.right1 _ _ _ _ _ q1949 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q210 q1950)
                                                                                  let q1952 := Cash.Proof.node q210 q1950
                                                                                  have q1953 := Cash.Proof.left1 _ _ _ _ _ q1951 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q298 q1952)
                                                                                  have q1954 := @Cash.Proof.aj (NSA.Obj.El q2) q16 q1564 (Cash.Proof.node q298 q1952)
                                                                                  have q1955 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q1947 q1953 q1954) (@Cash.Proof.left0 _ _ q316 q795 q312 q1075 _
                                                                                    (@Cash.Proof.ajs _ _ q316 q312) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1075 q795)) (@Cash.Proof.aj _ _ _ _)
                                                                                  have q1957 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q33 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q1958 := Cash.Proof.both _ _ _ _ _ _ _ q1957 q1581 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q34)
                                                                                  have q1959 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q777 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q1960 := @Cash.Proof.both (NSA.Obj.El q2) _ q1571 q1841 q1552 q778 Cash.Proof.z q924 q924 q1570 q1959 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q924)
                                                                                  have q1961 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q35 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q1962 := Cash.Proof.both _ _ _ _ _ _ _ q1584 q1961 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q36)
                                                                                  have q1963 := @Cash.Proof.left1 (NSA.Obj.El q2) _ q192 q1865 q1554 q36 q204 q1962 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q192 q36)
                                                                                  let q1964 := Cash.Proof.node q924 q204
                                                                                  have q1965 := @Cash.Proof.both (NSA.Obj.El q2) _ q1856 q1867 q1948 q1554 q924 q204 q1964 q1960 q1963 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q924 q204)
                                                                                  have q1966 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q210 q1950 q1869 q1964 (Cash.Proof.node q210 q1964) q1965 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q210 q1964)
                                                                                  have q1967 := Cash.Proof.both _ _ _ _ _ _ _ q1474 q1966 (@Cash.Proof.aj _ _ q199 _)
                                                                                  have q1968 := @Cash.Proof.aj (NSA.Obj.El q2) q16 q34 (Cash.Proof.node q199 (Cash.Proof.node q210 q1964))
                                                                                  have q1969 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q37 (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  have q1970 := Cash.Proof.left1 _ _ _ _ _ q1969 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q181 q219)
                                                                                  have q1971 := @Cash.Proof.both (NSA.Obj.El q2) _ q427 q286 q312 q316 q221 Cash.Proof.z q221 q1970 q1119 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q221)
                                                                                  have q1972 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q791 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  let q1973 := Cash.Proof.node q1822 q929
                                                                                  have q1974 := @Cash.Proof.left1 (NSA.Obj.El q2) _ q1822 q1850 q792 q929 q1973 q1972 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1822 q929)
                                                                                  have q1975 := Cash.Proof.right0 _ _ _ _ _ q1974 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1973 q790)
                                                                                  have q1976 := @Cash.Proof.aj (NSA.Obj.El q2) q16 q221 (Cash.Proof.node q1973 q790)
                                                                                  have q1977 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q1958 q1967 q1968) (Cash.Proof.both _ _ _ _ _ _ _ q1971 q1975 q1976)
                                                                                    (@Cash.Proof.aj _ _ _ _)
                                                                                  have q1979 := Cash.Proof.both _ _ _ _ _ _ _ q1508 q1299 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q1980 := Cash.Proof.both _ _ _ _ _ _ _ q952 q1979 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q1981 := Cash.Proof.both _ _ _ _ _ _ _ q730 q1980 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q1982 := Cash.Proof.both _ _ _ _ _ _ _ q893 q1981 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q1983 := Cash.Proof.both _ _ _ _ _ _ _ q1298 q1982 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q1984 := Cash.Proof.both _ _ _ _ _ _ _ q1514 q1304 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q1985 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q1797 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q1986 := @Cash.Proof.both (NSA.Obj.El q2) _ q1798 q792 q1822 q929 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1985 q969 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q1987 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q789 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q1988 := @Cash.Proof.both (NSA.Obj.El q2) _ q1800 q928 q1973 q790 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1986 q1987 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q1989 := @Cash.Proof.both (NSA.Obj.El q2) _ q348 q1812 q221 (Cash.Proof.node q1973 q790) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1984 q1988
                                                                                    (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q1990 := Cash.Proof.both _ _ _ _ _ _ _ q1983 q1989 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2000 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q1841 q1571) q1712 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1856 q1714)
                                                                                  let q2001 := Cash.Proof.node q1856 q1714
                                                                                  have q2002 := Cash.Proof.right0 _ _ _ _ _ q2000 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2001 q594)
                                                                                  let q2003 := Cash.Proof.node q2001 q594
                                                                                  have q2004 := Cash.Proof.right1 _ _ _ _ _ q2002 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1622 q2003)
                                                                                  have q2005 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q200 (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                                                                  let q2006 := Cash.Proof.leaf ⟨3, 0, 0⟩ q200
                                                                                  have q2007 := Cash.Proof.right0 _ _ _ _ _ q2005 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2006 q602)
                                                                                  let q2008 := Cash.Proof.node q2006 q602
                                                                                  have q2009 := @Cash.Proof.aj (NSA.Obj.El q2) q16 q2008 (Cash.Proof.node q1622 q2003)
                                                                                  have q2010 := Cash.Proof.both _ _ _ _ _ _ _ q1720 (Cash.Proof.both _ _ _ _ _ _ _ q2007 q2004 q2009) (@Cash.Proof.aj _ _ q1721 _)
                                                                                  have q2011 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q184 (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨0, 3, 0⟩) rfl
                                                                                  let q2012 := Cash.Proof.node q1726 q583
                                                                                  have q2013 := @Cash.Proof.right0 (NSA.Obj.El q2) _ q332 q583 q100 q1726 q2012 q1724 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1726 q583)
                                                                                  let q2014 := Cash.Proof.leaf ⟨0, 3, 0⟩ q184
                                                                                  have q2015 := Cash.Proof.both _ _ _ _ _ _ _ q2013 q2011 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2012 q2014)
                                                                                  have q2016 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q2012 q2014) q1850
                                                                                  have q2017 := Cash.Proof.both _ _ _ _ _ _ _ q2010 (Cash.Proof.left0 _ _ _ _ _ q2015 q2016) (@Cash.Proof.aj _ _ _ _)
                                                                                  let q2019 := Cash.Proof.node q1542 q1714
                                                                                  have q2020 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1542 q1714) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q192 q2019)
                                                                                  let q2021 := Cash.Proof.node q192 q2019
                                                                                  have q2022 := Cash.Proof.right1 _ _ _ _ _ q2020 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1856 q2021)
                                                                                  let q2023 := Cash.Proof.node q1856 q2021
                                                                                  have q2024 := Cash.Proof.right0 _ _ _ _ _ q2022 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2023 q594)
                                                                                  let q2025 := Cash.Proof.node q2023 q594
                                                                                  have q2026 := Cash.Proof.right1 _ _ _ _ _ q2024 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1622 q2025)
                                                                                  let q2027 := Cash.Proof.node q199 q2006
                                                                                  have q2028 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q199 q2006) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2027 q602)
                                                                                  let q2029 := Cash.Proof.node q2027 q602
                                                                                  let q2030 := Cash.Proof.node q1622 q2025
                                                                                  have q2031 := Cash.Proof.both _ _ _ _ _ _ _ q2028 q2026 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2029 q2030)
                                                                                  have q2032 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q1721 q1538) (Cash.Proof.node q2029 q2030)
                                                                                  let q2033 := Cash.Proof.node q181 q1726
                                                                                  have q2034 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q181 q1726) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2033 q583)
                                                                                  let q2035 := Cash.Proof.node q2033 q583
                                                                                  have q2036 := Cash.Proof.right0 _ _ _ _ _ q2034 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2035 q2014)
                                                                                  have q2037 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q2035 q2014) q1876
                                                                                  have q2038 := Cash.Proof.both _ _ _ _ _ _ _ q2036 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1822 q1850) q2037
                                                                                  have q2039 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q2031 q2032) q2038 (@Cash.Proof.aj _ _ _ _)
                                                                                  have q2041 := Cash.Proof.both _ _ _ _ _ _ _ q1961 q1713 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q36 q516)
                                                                                  let q2042 := Cash.Proof.node q273 q1020
                                                                                  have q2043 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q273 q1211 q1137 q1020 q2042 q2041 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q273 q1020)
                                                                                  let q2044 := Cash.Proof.node q298 q509
                                                                                  have q2045 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q298 q509) q2043 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2044 q2042)
                                                                                  let q2046 := Cash.Proof.node q303 q34
                                                                                  have q2047 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q303 q304 q54 q34 q2046 q1957 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q303 q34)
                                                                                  let q2048 := Cash.Proof.node q2044 q2042
                                                                                  have q2049 := Cash.Proof.both _ _ _ _ _ _ _ q2047 q2045 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2046 q2048)
                                                                                  have q2050 := Cash.Proof.both _ _ _ _ _ _ _ q1969 q1725 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q219 q497)
                                                                                  let q2051 := Cash.Proof.node q253 q1022
                                                                                  have q2052 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q253 q1213 (Cash.Proof.node q100 q542) q1022 q2051 q2050 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q253 q1022)
                                                                                  let q2053 := Cash.Proof.node q316 q1685
                                                                                  have q2054 := Cash.Proof.both _ _ _ _ _ _ _ q2052 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q316 q1685) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2051 q2053)
                                                                                  have q2055 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q2046 q2048) (Cash.Proof.node q2051 q2053)
                                                                                  have q2057 := Cash.Proof.right1 _ _ _ _ _ q1298 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q303)
                                                                                  have q2058 := @Cash.Proof.left1 (NSA.Obj.El q2) _ q341 q296 q36 Cash.Proof.z q341 q1299 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q341)
                                                                                  let q2059 := Cash.Proof.node q778 q341
                                                                                  have q2060 := @Cash.Proof.left1 (NSA.Obj.El q2) _ q778 q345 q36 q341 q2059 q2058 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q778 q341)
                                                                                  have q2061 := Cash.Proof.right0 _ _ _ _ _ q2060 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2059 q516)
                                                                                  have q2062 := Cash.Proof.both _ _ _ _ _ _ _ q1105 q2061 (@Cash.Proof.aj _ _ q51 _)
                                                                                  let q2063 := Cash.Proof.node q413 q298
                                                                                  have q2064 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q413 q298) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2063 q509)
                                                                                  have q2065 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q2063 q509) (Cash.Proof.node q51 (Cash.Proof.node q2059 q516))
                                                                                  have q2066 := Cash.Proof.both _ _ _ _ _ _ _ q2057 (Cash.Proof.both _ _ _ _ _ _ _ q2064 q2062 q2065) (@Cash.Proof.aj _ _ q303 _)
                                                                                  have q2067 := Cash.Proof.right0 _ _ _ _ _ q1480 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q331 q497)
                                                                                  let q2068 := Cash.Proof.node q253 q1482
                                                                                  have q2069 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q253 q1022 q348 q1482 q2068 q2067 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q253 q1482)
                                                                                  have q2070 := Cash.Proof.right0 _ _ _ _ _ q2069 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2068 q2053)
                                                                                  have q2071 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q2068 q2053) q1812
                                                                                  have q2072 := Cash.Proof.both _ _ _ _ _ _ _ q2066 (Cash.Proof.left0 _ _ _ _ _ q2070 q2071) (@Cash.Proof.aj _ _ _ _)
                                                                                  have q2074 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q44 (⟨2, 0, 0⟩) (⟨0, 1, 1⟩) (⟨3, 0, 1⟩) rfl
                                                                                  have q2075 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q777 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  let q2076 := Cash.Proof.node q341 q1618
                                                                                  have q2077 := Cash.Proof.both _ _ _ _ _ _ _ q2075 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q341 q1618) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1354 q2076)
                                                                                  let q2078 := Cash.Proof.node q1354 q2076
                                                                                  have q2079 := Cash.Proof.left0 _ _ _ _ _ q2077 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2078 q516)
                                                                                  let q2080 := Cash.Proof.node q2078 q516
                                                                                  have q2081 := Cash.Proof.both _ _ _ _ _ _ _ q2074 q2079 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1695 q2080)
                                                                                  have q2082 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q200 (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨0, 3, 0⟩) rfl
                                                                                  let q2083 := Cash.Proof.leaf ⟨0, 3, 0⟩ q200
                                                                                  have q2084 := Cash.Proof.left1 _ _ _ _ _ q2082 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q413 q2083)
                                                                                  let q2085 := Cash.Proof.node q413 q2083
                                                                                  have q2086 := Cash.Proof.left0 _ _ _ _ _ q2084 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2085 q509)
                                                                                  let q2087 := Cash.Proof.node q2085 q509
                                                                                  let q2088 := Cash.Proof.node q1695 q2080
                                                                                  have q2089 := Cash.Proof.both _ _ _ _ _ _ _ q2086 q2081 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2087 q2088)
                                                                                  let q2090 := Cash.Proof.node q303 q1537
                                                                                  have q2091 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q303 q1537) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2090 q1633)
                                                                                  have q2092 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q2090 q1633) (Cash.Proof.node q2087 q2088)
                                                                                  let q2093 := Cash.Proof.node q334 q497
                                                                                  have q2094 := @Cash.Proof.left0 (NSA.Obj.El q2) _ q331 q497 q332 q334 q2093 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q331 q332) (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q334 q497)
                                                                                  have q2095 := Cash.Proof.left1 _ _ _ _ _ q2094 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q253 q2093)
                                                                                  have q2096 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q184 (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                                                                  let q2097 := Cash.Proof.leaf ⟨3, 0, 0⟩ q184
                                                                                  have q2098 := Cash.Proof.left0 _ _ _ _ _ q2096 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2097 q1685)
                                                                                  let q2099 := Cash.Proof.node q253 q2093
                                                                                  let q2100 := Cash.Proof.node q2097 q1685
                                                                                  have q2101 := Cash.Proof.both _ _ _ _ _ _ _ q2095 q2098 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2099 q2100)
                                                                                  have q2102 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q791 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                  let q2103 := Cash.Proof.node q1798 q1364
                                                                                  have q2104 := @Cash.Proof.left1 (NSA.Obj.El q2) _ q1798 q792 q792 q1364 q2103 q2102 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1798 q1364)
                                                                                  have q2105 := Cash.Proof.both _ _ _ _ _ _ _ q2104 q1987 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q2103)
                                                                                  have q2106 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q2099 q2100) q2103
                                                                                  have q2107 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q2091 q2089 q2092) (Cash.Proof.both _ _ _ _ _ _ _ q2101 q2105 q2106)
                                                                                    (@Cash.Proof.aj _ _ _ _)
                                                                                  have q2109 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q35 (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨0, 3, 1⟩) rfl
                                                                                  have q2110 := @Cash.Proof.aj (NSA.Obj.El q2) q16 q1553 (Cash.Proof.leaf ⟨0, 3, 1⟩ q35)
                                                                                  let q2111 := Cash.Proof.node q1553 (Cash.Proof.leaf ⟨0, 3, 1⟩ q35)
                                                                                  have q2112 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q1553 q296 q1618 (Cash.Proof.leaf ⟨0, 3, 1⟩ q35) q2111 q2109 q2110
                                                                                  have q2113 := Cash.Proof.left1 _ _ _ _ _ q2112 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q341 q2111)
                                                                                  let q2114 := Cash.Proof.node q1552 q1354
                                                                                  let q2115 := Cash.Proof.node q341 q2111
                                                                                  have q2116 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q1354 q1552) q2113 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2114 q2115)
                                                                                  let q2117 := Cash.Proof.node q2114 q2115
                                                                                  have q2118 := Cash.Proof.left0 _ _ _ _ _ q2116 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2117 q516)
                                                                                  have q2119 := Cash.Proof.both _ _ _ _ _ _ _ q1736 q2118 (@Cash.Proof.aj _ _ q1663 _)
                                                                                  let q2120 := Cash.Proof.node q1663 (Cash.Proof.node q2117 q516)
                                                                                  have q2121 := Cash.Proof.left1 _ _ _ _ _ q2119 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2087 q2120)
                                                                                  have q2122 := Cash.Proof.left1 _ _ _ _ _ q1580 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q303)
                                                                                  have q2123 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q33 (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨0, 3, 1⟩) rfl
                                                                                  let q2124 := Cash.Proof.leaf ⟨0, 3, 1⟩ q33
                                                                                  let q2125 := Cash.Proof.node q2124 q1563
                                                                                  have q2126 := @Cash.Proof.right0 (NSA.Obj.El q2) _ q304 q1563 q1633 q2124 q2125 q2123 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2124 q1563)
                                                                                  have q2127 := Cash.Proof.both _ _ _ _ _ _ _ q2122 q2126 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q303 q2125)
                                                                                  have q2128 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q303 q2125) (Cash.Proof.node q2087 q2120)
                                                                                  have q2129 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q37 (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                                                                  let q2130 := Cash.Proof.leaf ⟨3, 0, 0⟩ q37
                                                                                  have q2131 := Cash.Proof.left1 _ _ _ _ _ q2129 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q331 q2130)
                                                                                  let q2132 := Cash.Proof.node q331 q2130
                                                                                  have q2133 := Cash.Proof.left0 _ _ _ _ _ q2131 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2132 q497)
                                                                                  let q2134 := Cash.Proof.node q2132 q497
                                                                                  have q2135 := Cash.Proof.left1 _ _ _ _ _ q2133 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q253 q2134)
                                                                                  let q2136 := Cash.Proof.node q253 q2134
                                                                                  have q2137 := Cash.Proof.left0 _ _ _ _ _ q2135 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2136 q2100)
                                                                                  have q2138 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q2136 q2100) q2103
                                                                                  have q2139 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q2127 q2121 q2128) (Cash.Proof.left0 _ _ _ _ _ q2137 q2138)
                                                                                    (@Cash.Proof.aj _ _ _ _)
                                                                                  have q2141 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q200 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                                                                                  have q2142 := Cash.Proof.both _ _ _ _ _ _ _ q478 q2141 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2143 := @Cash.Proof.both (NSA.Obj.El q2) _ q2027 q602 q2085 q509 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2142 q1398 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2144 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q777 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  have q2145 := @Cash.Proof.both (NSA.Obj.El q2) _ q1571 q1841 q1552 q1354 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1570 q2144 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2146 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q35 (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) rfl
                                                                                  have q2147 := Cash.Proof.both _ _ _ _ _ _ _ q1584 q2146 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2148 := @Cash.Proof.both (NSA.Obj.El q2) _ q192 q2019 q341 q2111 Cash.Proof.z Cash.Proof.z Cash.Proof.z q480 q2147 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2149 := @Cash.Proof.both (NSA.Obj.El q2) _ q1856 q2021 q2114 q2115 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2145 q2148 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2150 := Cash.Proof.both _ _ _ _ _ _ _ q2149 q1768 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2151 := Cash.Proof.both _ _ _ _ _ _ _ q1764 q2150 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2152 := @Cash.Proof.both (NSA.Obj.El q2) _ q2029 q2030 q2087 q2120 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2143 q2151 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2153 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q33 (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) rfl
                                                                                  have q2154 := Cash.Proof.both _ _ _ _ _ _ _ q2153 q1581 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2155 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q303 q2125 (Cash.Proof.node q1721 q1538) Cash.Proof.z q303 q2154 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q303)
                                                                                  have q2156 := Cash.Proof.both _ _ _ _ _ _ _ q2155 q2152 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q303)
                                                                                  have q2157 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q37 (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                                                                  have q2158 := Cash.Proof.both _ _ _ _ _ _ _ q486 q2157 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2159 := @Cash.Proof.both (NSA.Obj.El q2) _ q2033 q583 q2132 q497 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2158 q1774 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2160 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q253 q2134 q2035 Cash.Proof.z q253 q2159 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q253)
                                                                                  have q2161 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q184 (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                                                                  have q2162 := Cash.Proof.right0 _ _ _ _ _ q2161 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q1685)
                                                                                  have q2163 := @Cash.Proof.both (NSA.Obj.El q2) _ q2035 q2014 q2136 q2100 q253 q1685 (Cash.Proof.node q253 q1685) q2160 q2162 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q253 q1685)
                                                                                  have q2164 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q1797 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q2165 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q791 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                  have q2166 := @Cash.Proof.both (NSA.Obj.El q2) _ q1822 q1850 q1798 q1364 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2164 q2165 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2167 := @Cash.Proof.azr (NSA.Obj.El q2) q16 (Cash.Proof.node q253 q1685)
                                                                                  have q2168 := Cash.Proof.both _ _ _ _ _ _ _ q2156 (Cash.Proof.both _ _ _ _ _ _ _ q2163 q2166 q2167) (@Cash.Proof.aj _ _ q303 _)
                                                                                  have q2179 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q64) rfl
                                                                                  have q2180 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q75) rfl
                                                                                  let q2181 := Cash.Proof.node q273 q1440
                                                                                  have q2182 := @Cash.Proof.left1 (NSA.Obj.El q2) _ q273 q36 q90 q1440 q2181 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q36 q90) (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q273 q1440)
                                                                                  have q2183 := Cash.Proof.left1 _ _ _ _ _ q2182 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q298 q2181)
                                                                                  let q2184 := Cash.Proof.node q298 q2181
                                                                                  have q2185 := Cash.Proof.left1 _ _ _ _ _ q2183 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q34 q2184)
                                                                                  have q2186 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q34 q2184) q1099
                                                                                  have q2193 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q263) rfl
                                                                                  let q2194 := Cash.Proof.leaf ⟨0, 2, 0⟩ q263
                                                                                  have q2195 := Cash.Proof.mulL _ _ _ _ _ _ q2193 q1134 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2194 q54)
                                                                                  have q2196 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q44) rfl
                                                                                  have q2197 := Cash.Proof.mulL _ _ _ _ _ _ q2196 q1135 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q51 q52)
                                                                                  let q2198 := Cash.Proof.node q638 q55
                                                                                  have q2199 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q279 q280 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q638 q55 q2198 q636 q2197 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q638 q55)
                                                                                  let q2200 := Cash.Proof.node q2194 q54
                                                                                  have q2201 := Cash.Proof.mulL _ _ _ _ _ _ q2195 q2199 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2200 q2198)
                                                                                  have q2202 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q252) rfl
                                                                                  let q2203 := Cash.Proof.leaf ⟨2, 0, 0⟩ q252
                                                                                  have q2204 := Cash.Proof.mulL _ _ _ _ _ _ q2202 q1143 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2203 q100)
                                                                                  have q2205 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q254) rfl
                                                                                  let q2206 := Cash.Proof.leaf ⟨2, 0, 0⟩ q254
                                                                                  have q2207 := Cash.Proof.mulL _ _ _ _ _ _ q645 q2205 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q649 q2206)
                                                                                  let q2208 := Cash.Proof.node q2203 q100
                                                                                  let q2209 := Cash.Proof.node q649 q2206
                                                                                  have q2210 := Cash.Proof.mulL _ _ _ _ _ _ q2204 q2207 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2208 q2209)
                                                                                  let q2211 := Cash.Proof.node q2208 q2209
                                                                                  have q2212 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q2200 q2198) q2211
                                                                                  have q2215 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.left1 _ _ q986 q135 q232 q131 _ (@Cash.Proof.right1 _ _ q131 q231 q135 _ q131 q229
                                                                                    (@Cash.Proof.azr _ _ q131)) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q986 q131)) q1185
                                                                                  have q2221 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q73) rfl
                                                                                  let q2222 := Cash.Proof.node q2194 q87
                                                                                  have q2223 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2194 q87) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2222 q54)
                                                                                  let q2224 := Cash.Proof.node q2222 q54
                                                                                  have q2225 := Cash.Proof.left0 _ _ _ _ _ q2223 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2224 q2198)
                                                                                  have q2226 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q2224 q2198) q2211
                                                                                  let q2228 := Cash.Proof.node q2222 q906
                                                                                  have q2229 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q2222 q54 q34 q906 q2228 q1418 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2222 q906)
                                                                                  have q2230 := Cash.Proof.both _ _ _ _ _ _ _ q1060 (@Cash.Proof.both _ _ q273 q1440 q51 q52 q1279 q1412 _ q1268
                                                                                    (@Cash.Proof.left1 _ _ q90 q36 q52 q897 q1412 q1411 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q90 q897)) (@Cash.Proof.aj _ _ q1279 q1412))
                                                                                    (@Cash.Proof.aj _ _ q279 _)
                                                                                  let q2231 := Cash.Proof.node q279 (Cash.Proof.node q1279 q1412)
                                                                                  have q2232 := Cash.Proof.both _ _ _ _ _ _ _ q2229 q2230 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2228 q2231)
                                                                                  let q2233 := Cash.Proof.node q2203 q913
                                                                                  have q2234 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q2203 q100 q219 q913 q2233 q1424 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2203 q913)
                                                                                  let q2235 := Cash.Proof.node q286 q2206
                                                                                  have q2236 := @Cash.Proof.right0 (NSA.Obj.El q2) _ q649 q2206 q316 q286 q2235 q1069 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q286 q2206)
                                                                                  have q2237 := Cash.Proof.both _ _ _ _ _ _ _ q2234 q2236 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2233 q2235)
                                                                                  have q2238 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q2228 q2231) (Cash.Proof.node q2233 q2235)
                                                                                  have q2240 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q780 rfl
                                                                                  have q2241 := @Cash.Proof.mulR (NSA.Obj.El q2) _ q131 q231 q131 q34 q264 q266 q169 q2240 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q34 q264)
                                                                                  have q2242 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q6 _ _ _ 1 1 q24) rfl
                                                                                  have q2243 := Cash.Proof.mulR _ _ _ _ _ _ q262 q2242 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q264 q67)
                                                                                  have q2244 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q263 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  let q2245 := Cash.Proof.node q34 q67
                                                                                  have q2246 := Cash.Proof.both _ _ _ _ _ _ _ q2244 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q34 q67) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2194 q2245)
                                                                                  let q2247 := Cash.Proof.node q2194 q2245
                                                                                  have q2248 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q2241 q2243 q2246) (Cash.Proof.mulL _ _ _ _ _ _ q173 q256 q260) (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q2247 q267)
                                                                                  have q2249 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q253 q182) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q257 q255) (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q258 q259)
                                                                                  have q2250 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q800 rfl
                                                                                  have q2251 := @Cash.Proof.mulR (NSA.Obj.El q2) _ q131 q231 q233 q257 q253 (Cash.Proof.node q253 q257) q269 q2250 (@Cash.Proof.ajs
                                                                                    (NSA.Obj.El q2) q16 q257 q253)
                                                                                  have q2252 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q803 rfl
                                                                                  have q2253 := @Cash.Proof.mulR (NSA.Obj.El q2) _ q131 q231 q132 q182 q255 (Cash.Proof.node q182 q255) q177 q2252 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q182 q255)
                                                                                  have q2254 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q2251 q2253 q2249) (Cash.Proof.mulL _ _ _ _ _ _ q274 q275 q277) (@Cash.Proof.ajs
                                                                                    (NSA.Obj.El q2) q16 q267 q281)
                                                                                  have q2255 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q254 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                  have q2256 := @Cash.Proof.both (NSA.Obj.El q2) _ q257 q255 q257 q255 q286 q2206 q2235 q285 q2255 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q286 q2206)
                                                                                  have q2257 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q252 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                  let q2258 := Cash.Proof.node q2203 q219
                                                                                  have q2259 := @Cash.Proof.both (NSA.Obj.El q2) _ q253 q182 q253 q182 q2203 q219 q2258 q2257 q38 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2203 q219)
                                                                                  have q2260 := Cash.Proof.both _ _ _ _ _ _ _ q2259 q2256 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2258 q2235)
                                                                                  have q2261 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q2247 q281) (Cash.Proof.node q2258 q2235)
                                                                                  have q2262 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2247 q281) q2260 q2261
                                                                                  have q2264 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q263) rfl
                                                                                  have q2265 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q66) rfl
                                                                                  have q2266 := Cash.Proof.mulL _ _ _ _ _ _ q302 q2265 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q304 q86)
                                                                                  let q2267 := Cash.Proof.node q851 q1277
                                                                                  have q2268 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q2194 q2245 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q851 q1277 q2267 q2264 q2266 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q851 q1277)
                                                                                  have q2269 := Cash.Proof.mulL _ _ _ _ _ _ q2268 q300 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2267 q307)
                                                                                  have q2270 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q252) rfl
                                                                                  let q2271 := Cash.Proof.leaf ⟨0, 2, 0⟩ q252
                                                                                  have q2272 := Cash.Proof.mulL _ _ _ _ _ _ q2270 q310 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2271 q312)
                                                                                  have q2273 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q254) rfl
                                                                                  let q2274 := Cash.Proof.node q316 q857
                                                                                  have q2275 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q286 q2206 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q316 q857 q2274 q314 q2273 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q316 q857)
                                                                                  let q2276 := Cash.Proof.node q2271 q312
                                                                                  have q2277 := Cash.Proof.mulL _ _ _ _ _ _ q2272 q2275 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2276 q2274)
                                                                                  have q2278 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q2267 q307) (Cash.Proof.node q2276 q2274)
                                                                                  have q2280 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q44 (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨0, 3, 0⟩) rfl
                                                                                  let q2281 := Cash.Proof.node q76 q376
                                                                                  have q2282 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q76 q115 q296 q376 q2281 q375 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q76 q376)
                                                                                  have q2283 := Cash.Proof.right1 _ _ _ _ _ q2282 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q65 q2281)
                                                                                  let q2284 := Cash.Proof.node q65 q2281
                                                                                  have q2285 := Cash.Proof.both _ _ _ _ _ _ _ q2280 q2283 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q689 q2284)
                                                                                  let q2286 := Cash.Proof.node q689 q2284
                                                                                  have q2287 := Cash.Proof.left1 _ _ _ _ _ q2285 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q298 q2286)
                                                                                  have q2288 := Cash.Proof.both _ _ _ _ _ _ _ q382 q445 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q384)
                                                                                  let q2289 := Cash.Proof.node q851 q74
                                                                                  have q2290 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q851 q74) q2288 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2289 q384)
                                                                                  let q2291 := Cash.Proof.node q2289 q384
                                                                                  let q2292 := Cash.Proof.node q298 q2286
                                                                                  have q2293 := Cash.Proof.both _ _ _ _ _ _ _ q2290 q2287 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2291 q2292)
                                                                                  let q2294 := Cash.Proof.node q2271 q391
                                                                                  have q2295 := @Cash.Proof.left1 (NSA.Obj.El q2) _ q2271 q312 q125 q391 q2294 q390 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2271 q391)
                                                                                  have q2296 := Cash.Proof.left0 _ _ _ _ _ q2295 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2294 q2274)
                                                                                  have q2297 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q2291 q2292) (Cash.Proof.node q2294 q2274)
                                                                                  have q2299 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q263 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                  have q2300 := @Cash.Proof.both (NSA.Obj.El q2) _ q2194 q87 q851 q74 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2299 q934 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2301 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q33 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                                                                                  have q2302 := @Cash.Proof.both (NSA.Obj.El q2) _ q2222 q906 q2289 q384 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2300 q2301 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2303 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q44 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                                                                                  have q2304 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q35 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                                                                                  have q2305 := Cash.Proof.both _ _ _ _ _ _ _ q703 q2304 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2306 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q65 q2281 q1412 Cash.Proof.z q65 q2305 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q65)
                                                                                  have q2307 := @Cash.Proof.both (NSA.Obj.El q2) _ q1279 q1412 q689 q2284 Cash.Proof.z q65 q65 q2303 q2306 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q65)
                                                                                  have q2308 := Cash.Proof.both _ _ _ _ _ _ _ q1112 q2307 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q65)
                                                                                  have q2309 := @Cash.Proof.both (NSA.Obj.El q2) _ q2228 q2231 q2291 q2292 Cash.Proof.z q65 q65 q2302 q2308 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q65)
                                                                                  have q2310 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q252 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  have q2311 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q37 (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                                                                  have q2312 := @Cash.Proof.both (NSA.Obj.El q2) _ q2203 q913 q2271 q391 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2310 q2311 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2313 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q254 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  have q2314 := @Cash.Proof.both (NSA.Obj.El q2) _ q286 q2206 q316 q857 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1119 q2313 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2315 := @Cash.Proof.both (NSA.Obj.El q2) _ q2233 q2235 q2294 q2274 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2312 q2314 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2316 := @Cash.Proof.both (NSA.Obj.El q2) _ (Cash.Proof.node q2228 q2231) (Cash.Proof.node q2233 q2235) (Cash.Proof.node q2291 q2292)
                                                                                    (Cash.Proof.node q2294 q2274) q65 Cash.Proof.z q65 q2309 q2315 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q65)
                                                                                  have q2326 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q44) rfl
                                                                                  have q2327 := Cash.Proof.mulL _ _ _ _ _ _ q295 q1324 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q296 q594)
                                                                                  have q2328 := Cash.Proof.mulL _ _ _ _ _ _ q2326 q2327 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q273 q1211)
                                                                                  have q2329 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q602 q1129 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q509 q1681 q1682 q1323 q2328 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q509 q1681)
                                                                                  have q2330 := Cash.Proof.mulL _ _ _ _ _ _ q302 q2329 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q304 q1682)
                                                                                  have q2331 := Cash.Proof.mulL _ _ _ _ _ _ q310 q1326 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q312 q583)
                                                                                  have q2332 := Cash.Proof.mulL _ _ _ _ _ _ q2330 q2331 (@Cash.Proof.aj _ _ _ q1213)
                                                                                  have q2333 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q44 (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                                                  have q2334 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q35 (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                                                  let q2335 := Cash.Proof.node q1571 q1664
                                                                                  have q2336 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q1571 q1618 q36 q1664 q2335 q2334 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1571 q1664)
                                                                                  have q2337 := Cash.Proof.right0 _ _ _ _ _ q2336 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2335 q594)
                                                                                  let q2338 := Cash.Proof.node q2335 q594
                                                                                  have q2339 := Cash.Proof.both _ _ _ _ _ _ _ q2333 q2337 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1663 q2338)
                                                                                  have q2340 := Cash.Proof.both _ _ _ _ _ _ _ q2007 q2339 (@Cash.Proof.aj _ _ q2008 _)
                                                                                  have q2341 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q33 (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                                                  have q2342 := @Cash.Proof.left1 (NSA.Obj.El q2) _ q264 q34 q1633 q1668 (Cash.Proof.node q264 q1668) q2341 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q264 q1668)
                                                                                  let q2343 := Cash.Proof.node q2008 (Cash.Proof.node q1663 q2338)
                                                                                  have q2344 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q264 q1668) q2343
                                                                                  have q2345 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q37 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  let q2346 := Cash.Proof.node q182 q583
                                                                                  have q2347 := @Cash.Proof.right0 (NSA.Obj.El q2) _ q332 q583 q219 q182 q2346 q2345 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q182 q583)
                                                                                  have q2348 := Cash.Proof.left1 _ _ _ _ _ q2347 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q253 q2346)
                                                                                  let q2349 := Cash.Proof.node q2014 q255
                                                                                  have q2350 := @Cash.Proof.left0 (NSA.Obj.El q2) _ q286 q255 q257 q2014 q2349 q2011 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2014 q255)
                                                                                  let q2351 := Cash.Proof.node q253 q2346
                                                                                  have q2352 := Cash.Proof.both _ _ _ _ _ _ _ q2348 q2350 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2351 q2349)
                                                                                  have q2353 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q2342 q2340 q2344) q2352 (@Cash.Proof.aj _ _ _ _)
                                                                                  let q2355 := Cash.Proof.node q264 q1537
                                                                                  have q2356 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q264 q1537) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2355 q1668)
                                                                                  let q2357 := Cash.Proof.node q2355 q1668
                                                                                  have q2358 := Cash.Proof.left0 _ _ _ _ _ q2356 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2357 q2343)
                                                                                  let q2359 := Cash.Proof.node q2351 q2349
                                                                                  have q2360 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q2357 q2343) q2359
                                                                                  let q2362 := Cash.Proof.node q1542 q1664
                                                                                  have q2363 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1542 q1664) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1571 q2362)
                                                                                  let q2364 := Cash.Proof.node q1571 q2362
                                                                                  have q2365 := Cash.Proof.right0 _ _ _ _ _ q2363 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2364 q594)
                                                                                  let q2366 := Cash.Proof.node q2364 q594
                                                                                  have q2367 := Cash.Proof.right1 _ _ _ _ _ q2365 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1663 q2366)
                                                                                  let q2368 := Cash.Proof.node q1663 q2366
                                                                                  have q2369 := Cash.Proof.right1 _ _ _ _ _ q2367 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2008 q2368)
                                                                                  let q2370 := Cash.Proof.node q2008 q2368
                                                                                  have q2371 := Cash.Proof.right1 _ _ _ _ _ q2369 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2357 q2370)
                                                                                  have q2372 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q2357 q2370) q2359
                                                                                  have q2374 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q200 (⟨0, 2, 0⟩) (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q2375 := Cash.Proof.right0 _ _ _ _ _ q2374 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q201 q602)
                                                                                  have q2376 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q35 (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨5, 0, 1⟩) rfl
                                                                                  have q2377 := @Cash.Proof.aj (NSA.Obj.El q2) q16 q1542 (Cash.Proof.leaf ⟨5, 0, 1⟩ q35)
                                                                                  let q2378 := Cash.Proof.node q1542 (Cash.Proof.leaf ⟨5, 0, 1⟩ q35)
                                                                                  have q2379 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q1542 q1664 q52 (Cash.Proof.leaf ⟨5, 0, 1⟩ q35) q2378 q2376 q2377
                                                                                  have q2380 := Cash.Proof.right1 _ _ _ _ _ q2379 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1571 q2378)
                                                                                  let q2381 := Cash.Proof.node q1571 q2378
                                                                                  have q2382 := Cash.Proof.both _ _ _ _ _ _ _ q2380 q1713 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2381 q516)
                                                                                  let q2383 := Cash.Proof.node q2381 q516
                                                                                  have q2384 := Cash.Proof.right1 _ _ _ _ _ q2382 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1663 q2383)
                                                                                  let q2385 := Cash.Proof.node q1663 q2383
                                                                                  have q2386 := Cash.Proof.both _ _ _ _ _ _ _ q2375 q2384 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q610 q2385)
                                                                                  have q2387 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q33 (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨5, 0, 1⟩) rfl
                                                                                  have q2388 := @Cash.Proof.aj (NSA.Obj.El q2) q16 q2355 (Cash.Proof.leaf ⟨5, 0, 1⟩ q33)
                                                                                  have q2389 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q2355 q1668 q54 (Cash.Proof.leaf ⟨5, 0, 1⟩ q33) (Cash.Proof.node q2355 (Cash.Proof.leaf
                                                                                    ⟨5, 0, 1⟩ q33)) q2387 q2388
                                                                                  have q2390 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q2355 (Cash.Proof.leaf ⟨5, 0, 1⟩ q33)) (Cash.Proof.node q610 q2385)
                                                                                  have q2391 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q184 (⟨2, 0, 0⟩) (⟨0, 3, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q2392 := Cash.Proof.right0 _ _ _ _ _ q2391 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q257 q255)
                                                                                  have q2393 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q37 (⟨0, 4, 0⟩) (⟨0, 1, 0⟩) (⟨0, 5, 0⟩) rfl
                                                                                  have q2394 := Cash.Proof.both _ _ _ _ _ _ _ q2393 q1725 (@Cash.Proof.aj _ _ _ q497)
                                                                                  let q2395 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 5, 0⟩ q37) q497
                                                                                  have q2396 := Cash.Proof.right1 _ _ _ _ _ q2394 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q253 q2395)
                                                                                  have q2397 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q253 q2395) q259
                                                                                  have q2398 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q2389 q2386 q2390) (Cash.Proof.both _ _ _ _ _ _ _ q2396 q2392 q2397)
                                                                                    (@Cash.Proof.aj _ _ _ _)
                                                                                  have q2400 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q263) rfl
                                                                                  have q2401 := Cash.Proof.mulL _ _ _ _ _ _ q1611 q1536 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1633 q1538)
                                                                                  let q2402 := Cash.Proof.node q303 q1638
                                                                                  have q2403 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q2194 q2245 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q303 q1638 q2402 q2400 q2401 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q303 q1638)
                                                                                  have q2404 := Cash.Proof.mulL _ _ _ _ _ _ q1917 (@Cash.Proof.mulL _ _ q273 q36 _ q1622 q1618 _ q1615 q1617 (@Cash.Proof.aj _ _ q1622 q1618))
                                                                                    (@Cash.Proof.aj _ _ q212 _)
                                                                                  let q2405 := Cash.Proof.node q212 (Cash.Proof.node q1622 q1618)
                                                                                  have q2406 := Cash.Proof.mulL _ _ _ _ _ _ q2403 q2404 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2402 q2405)
                                                                                  have q2407 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q252) rfl
                                                                                  have q2408 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q2203 q219 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q311 q332 q806 q2407 q1628 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q311 q332)
                                                                                  have q2409 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q254) rfl
                                                                                  have q2410 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q286 q2206 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q185 q317 q807 q1925 q2409 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q185 q317)
                                                                                  have q2411 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q2258 q2235 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q806 q807 q813 q2408 q2410 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q806 q807)
                                                                                  have q2412 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q2402 q2405) q813
                                                                                  have q2414 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q44 (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨0, 3, 1⟩) rfl
                                                                                  let q2415 := Cash.Proof.node q1552 q2111
                                                                                  have q2416 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q1552 q1554 q1618 q2111 q2415 q2112 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1552 q2111)
                                                                                  have q2417 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.leaf ⟨0, 3, 1⟩ q44) q2415
                                                                                  let q2418 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 3, 1⟩ q44) q2415
                                                                                  have q2419 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q2414 q2416 q2417) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q212 q2418)
                                                                                  have q2420 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.both _ _ q303 q1638 q1562 q1564 q1749 q2124 _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q303 q1562)
                                                                                    (@Cash.Proof.both _ _ q1633 q1538 q304 q1563 q2124 _ q2124 q2123 q1581 (@Cash.Proof.azr _ _ q2124)) (@Cash.Proof.aj _ _ q1749 q2124)) q2419
                                                                                    (@Cash.Proof.aj _ _ _ _)
                                                                                  let q2421 := Cash.Proof.node q311 q2130
                                                                                  have q2422 := @Cash.Proof.left1 (NSA.Obj.El q2) _ q311 q332 q312 q2130 q2421 q2129 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q311 q2130)
                                                                                  have q2423 := Cash.Proof.left0 _ _ _ _ _ q2422 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2421 q807)
                                                                                  have q2424 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node (Cash.Proof.node q1749 q2124) (Cash.Proof.node q212 q2418)) (Cash.Proof.node q2421 q807)
                                                                                  have q2426 := Cash.Proof.both _ _ _ _ _ _ _ q1781 q1580 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2427 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q33 (⟨5, 0, 1⟩) (⟨0, 3, 1⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q2428 := Cash.Proof.both _ _ _ _ _ _ _ q2426 q2427 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q34)
                                                                                  have q2429 := Cash.Proof.left0 _ _ _ _ _ q1762 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q602)
                                                                                  have q2430 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q44 (⟨1, 0, 1⟩) (⟨0, 3, 1⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q2431 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q35 (⟨5, 0, 1⟩) (⟨0, 3, 1⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q2432 := Cash.Proof.both _ _ _ _ _ _ _ q1584 q2431 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q36)
                                                                                  have q2433 := @Cash.Proof.both (NSA.Obj.El q2) _ q1571 q2378 q1552 q2111 Cash.Proof.z q36 q36 q1570 q2432 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q36)
                                                                                  have q2434 := @Cash.Proof.left0 (NSA.Obj.El q2) _ q2381 q516 q2415 q36 q1020 q2433 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q36 q516)
                                                                                  have q2435 := Cash.Proof.both _ _ _ _ _ _ _ q2430 q2434 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q210 q1020)
                                                                                  have q2436 := Cash.Proof.both _ _ _ _ _ _ _ q2429 q2435 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q602 q1129)
                                                                                  have q2437 := @Cash.Proof.aj (NSA.Obj.El q2) q16 q34 (Cash.Proof.node q602 q1129)
                                                                                  have q2438 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q252 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q2439 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q37 (⟨0, 5, 0⟩) (⟨3, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  have q2440 := Cash.Proof.left0 _ _ _ _ _ q2439 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q219 q497)
                                                                                  have q2441 := Cash.Proof.both _ _ _ _ _ _ _ q2438 q2440 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q1022)
                                                                                  have q2442 := Cash.Proof.both _ _ _ _ _ _ _ q218 q1782 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2443 := @Cash.Proof.both (NSA.Obj.El q2) _ (Cash.Proof.node q253 q2395) q259 q2421 q807 q1022 Cash.Proof.z q1022 q2441 q2442 (@Cash.Proof.azr
                                                                                    (NSA.Obj.El q2) q16 q1022)
                                                                                  have q2444 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q2428 q2436 q2437) q2443 (@Cash.Proof.aj _ _ _ q1022)
                                                                                  have q2446 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q508 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q2447 := Cash.Proof.both _ _ _ _ _ _ _ q1299 q1768 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2448 := Cash.Proof.both _ _ _ _ _ _ _ q730 q2447 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2449 := @Cash.Proof.both (NSA.Obj.El q2) _ q509 q1681 q602 q1129 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2446 q2448 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2450 := @Cash.Proof.both (NSA.Obj.El q2) _ q304 q1682 q34 (Cash.Proof.node q602 q1129) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1298 q2449
                                                                                    (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2451 := Cash.Proof.both _ _ _ _ _ _ _ q1304 q1774 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2452 := Cash.Proof.both _ _ _ _ _ _ _ q2450 q2451 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2468 := Cash.Proof.mulL _ _ _ _ _ _ (@Cash.Proof.mulR _ _ q131 q132 q131 q34 q182 _ q169 q172 (@Cash.Proof.aj _ _ q34 q182))
                                                                                    (@Cash.Proof.mulR _ _ q131 q132 _ _ _ _ q187 (@Cash.Proof.mulL _ _ q145 q153 q132 q212 q204 _ q208 q193 (@Cash.Proof.aj _ _ q212 q204))
                                                                                    (@Cash.Proof.ajs _ _ _ _)) (@Cash.Proof.both _ _ q34 q182 _ _ _ _ _ (@Cash.Proof.aj _ _ q34 _) (@Cash.Proof.right0 _ _ q186 q185 q182 q221 _ q220
                                                                                    (@Cash.Proof.aj _ _ q221 q185)) (@Cash.Proof.aj _ _ _ _))
                                                                                  have q2469 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q33) rfl
                                                                                  have q2470 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q200) rfl
                                                                                  have q2471 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q191) rfl
                                                                                  have q2472 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q35) rfl
                                                                                  let q2473 := Cash.Proof.leaf ⟨4, 0, 0⟩ q191
                                                                                  let q2474 := Cash.Proof.leaf ⟨4, 0, 0⟩ q35
                                                                                  have q2475 := Cash.Proof.mulL _ _ _ _ _ _ q2471 q2472 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2473 q2474)
                                                                                  let q2476 := Cash.Proof.leaf ⟨0, 4, 0⟩ q200
                                                                                  let q2477 := Cash.Proof.node q2473 q2474
                                                                                  have q2478 := Cash.Proof.mulL _ _ _ _ _ _ q2470 q2475 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2476 q2477)
                                                                                  let q2479 := Cash.Proof.leaf ⟨4, 0, 0⟩ q33
                                                                                  let q2480 := Cash.Proof.node q2476 q2477
                                                                                  have q2481 := Cash.Proof.mulL _ _ _ _ _ _ q2469 q2478 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2479 q2480)
                                                                                  have q2482 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q184) rfl
                                                                                  have q2483 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q180) rfl
                                                                                  have q2484 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q37) rfl
                                                                                  let q2485 := Cash.Proof.leaf ⟨0, 4, 0⟩ q180
                                                                                  let q2486 := Cash.Proof.leaf ⟨0, 8, 0⟩ q37
                                                                                  have q2487 := Cash.Proof.mulL _ _ _ _ _ _ q2483 q2484 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2485 q2486)
                                                                                  let q2488 := Cash.Proof.node q2485 q2486
                                                                                  let q2489 := Cash.Proof.leaf ⟨4, 0, 0⟩ q184
                                                                                  have q2490 := Cash.Proof.mulL _ _ _ _ _ _ q2487 q2482 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2488 q2489)
                                                                                  have q2491 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q2479 q2480) (Cash.Proof.node q2488 q2489)
                                                                                  have q2493 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q33 (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨5, 0, 0⟩) rfl
                                                                                  have q2494 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q200 (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  have q2495 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q35 (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨5, 0, 0⟩) rfl
                                                                                  let q2496 := Cash.Proof.leaf ⟨5, 0, 0⟩ q35
                                                                                  let q2497 := Cash.Proof.node q2473 q2496
                                                                                  have q2498 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q2473 q2474 q36 q2496 q2497 q2495 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2473 q2496)
                                                                                  have q2499 := Cash.Proof.left1 _ _ _ _ _ q2498 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q273 q2497)
                                                                                  let q2500 := Cash.Proof.node q273 q2497
                                                                                  have q2501 := Cash.Proof.both _ _ _ _ _ _ _ q2494 q2499 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q298 q2500)
                                                                                  have q2502 := Cash.Proof.both _ _ _ _ _ _ _ q2493 q2501 (@Cash.Proof.aj _ _ _ _)
                                                                                  have q2503 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q184 (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                  have q2504 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q37 (⟨0, 2, 0⟩) (⟨0, 8, 0⟩) (⟨0, 10, 0⟩) rfl
                                                                                  let q2505 := Cash.Proof.leaf ⟨0, 10, 0⟩ q37
                                                                                  have q2506 := Cash.Proof.right1 _ _ _ _ _ q2504 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2485 q2505)
                                                                                  let q2507 := Cash.Proof.node q2485 q2505
                                                                                  have q2508 := Cash.Proof.both _ _ _ _ _ _ _ q2506 q2503 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2507 q316)
                                                                                  let q2509 := Cash.Proof.leaf ⟨5, 0, 0⟩ q33
                                                                                  have q2510 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q2509 (Cash.Proof.node q298 q2500)) (Cash.Proof.node q2507 q316)
                                                                                  have q2512 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q328 rfl
                                                                                  have q2513 := @Cash.Proof.mulR (NSA.Obj.El q2) _ q152 q132 q131 q181 q182 q186 q2512 q172 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q181 q182)
                                                                                  have q2514 := @Cash.Proof.mulR (NSA.Obj.El q2) _ q145 q153 q131 q185 q186 (Cash.Proof.node q186 q185) q493 q2513 (@Cash.Proof.ajs
                                                                                    (NSA.Obj.El q2) q16 q185 q186)
                                                                                  have q2515 := @Cash.Proof.aj (NSA.Obj.El q2) q16 q34 (Cash.Proof.node q186 q185)
                                                                                  have q2516 := Cash.Proof.preR q10 _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q141)
                                                                                  have q2517 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q2516 rfl
                                                                                  let q2518 := Cash.Proof.node q413 q212
                                                                                  have q2519 := @Cash.Proof.mulR (NSA.Obj.El q2) _ q152 q132 q145 q413 q212 q2518 q2517 q208 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q413 q212)
                                                                                  have q2520 := Cash.Proof.mulR _ _ _ _ _ _ q42 q2519 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q273 q2518)
                                                                                  have q2521 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q196 rfl
                                                                                  have q2522 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q152 q132 q145 q413 q212 q2518 q2521 q525 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q413 q212)
                                                                                  have q2523 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q10 _ _ _ 1 1 q24) rfl
                                                                                  have q2524 := Cash.Proof.mulR _ _ _ _ _ _ q2523 q190 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q76 q192)
                                                                                  have q2525 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q338 rfl
                                                                                  have q2526 := @Cash.Proof.mulR (NSA.Obj.El q2) _ q152 q132 q132 q192 q36 q204 q2525 q188 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q192 q36)
                                                                                  let q2527 := Cash.Proof.node q76 q36
                                                                                  have q2528 := Cash.Proof.both _ _ _ _ _ _ _ q895 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q76 q36) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q565 q2527)
                                                                                  let q2529 := Cash.Proof.node q565 q2527
                                                                                  have q2530 := Cash.Proof.mulR _ _ _ _ _ _ q2522 (Cash.Proof.mulL _ _ _ _ _ _ q2524 q2526 q2528) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2518 q2529)
                                                                                  have q2531 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q198 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  let q2532 := Cash.Proof.node q568 q298
                                                                                  have q2533 := @Cash.Proof.both (NSA.Obj.El q2) _ q413 q212 q413 q212 q568 q298 q2532 q2531 q531 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q568 q298)
                                                                                  let q2534 := Cash.Proof.node q273 q2529
                                                                                  have q2535 := Cash.Proof.both _ _ _ _ _ _ _ q2533 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q273 q2529) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2532 q2534)
                                                                                  have q2536 := Cash.Proof.mulR _ _ _ _ _ _ q187 (Cash.Proof.mulL _ _ _ _ _ _ q2520 q2530 q2535) (@Cash.Proof.ajs _ _ _ _)
                                                                                  let q2537 := Cash.Proof.node q2532 q2534
                                                                                  have q2538 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.both _ _ q181 q182 q181 q182 q572 q219 _ q911 q38 (@Cash.Proof.aj _ _ q572 q219)) q540
                                                                                    (@Cash.Proof.aj _ _ _ q316)
                                                                                  have q2539 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q34 q2537) (Cash.Proof.node (Cash.Proof.node q572 q219) q316)
                                                                                  have q2540 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q34 q2537) q2538 q2539
                                                                                  have q2541 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q169 q2514 q2515) q2536 q2540
                                                                                  have q2542 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q191) rfl
                                                                                  have q2543 := Cash.Proof.mulL _ _ _ _ _ _ q2180 q295 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q90 q296)
                                                                                  let q2544 := Cash.Proof.node q90 q296
                                                                                  have q2545 := Cash.Proof.mulL _ _ _ _ _ _ q2542 q2543 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q359 q2544)
                                                                                  let q2546 := Cash.Proof.node q359 q2544
                                                                                  have q2547 := Cash.Proof.mulL _ _ _ _ _ _ q294 q2545 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q210 q2546)
                                                                                  have q2548 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q198) rfl
                                                                                  have q2549 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q200) rfl
                                                                                  let q2550 := Cash.Proof.node q637 q279
                                                                                  have q2551 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q568 q298 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q637 q279 q2550 q2548 q2549 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q637 q279)
                                                                                  let q2552 := Cash.Proof.node q210 q2546
                                                                                  have q2553 := Cash.Proof.mulL _ _ _ _ _ _ q2551 q2547 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2550 q2552)
                                                                                  have q2554 := Cash.Proof.mulL _ _ _ _ _ _ q302 q2553 (@Cash.Proof.aj _ _ q304 _)
                                                                                  have q2555 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q184) rfl
                                                                                  have q2556 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q180) rfl
                                                                                  let q2557 := Cash.Proof.node q367 q312
                                                                                  have q2558 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q572 q219 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q367 q312 q2557 q2556 q310 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q367 q312)
                                                                                  have q2559 := Cash.Proof.mulL _ _ _ _ _ _ q2558 q2555 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2557 q286)
                                                                                  have q2560 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q304 (Cash.Proof.node q2550 q2552)) (Cash.Proof.node q2557 q286)
                                                                                  have q2562 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q33) rfl
                                                                                  have q2563 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q44) rfl
                                                                                  have q2564 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q191) rfl
                                                                                  have q2565 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q35) rfl
                                                                                  have q2566 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q192 q36 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q359 q115 q361 q2564 q2565 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q359 q115)
                                                                                  let q2567 := Cash.Proof.node q51 q361
                                                                                  have q2568 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q210 q204 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q51 q361 q2567 q2563 q2566 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q51 q361)
                                                                                  have q2569 := Cash.Proof.mulL _ _ _ _ _ _ q562 q2568 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q568 q2567)
                                                                                  have q2570 := Cash.Proof.mulL _ _ _ _ _ _ q2562 q2569 (@Cash.Proof.aj _ _ q112 _)
                                                                                  have q2571 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q180) rfl
                                                                                  have q2572 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q37) rfl
                                                                                  have q2573 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q181 q219 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q367 q125 q369 q2571 q2572 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q367 q125)
                                                                                  let q2574 := Cash.Proof.node q568 q2567
                                                                                  have q2575 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q112 q2574) q369
                                                                                  have q2577 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q198 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  have q2578 := @Cash.Proof.left0 (NSA.Obj.El q2) _ q637 q279 q568 Cash.Proof.z q279 q2577 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q279)
                                                                                  have q2579 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q191 (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) rfl
                                                                                  let q2580 := Cash.Proof.node q90 q376
                                                                                  have q2581 := @Cash.Proof.left1 (NSA.Obj.El q2) _ q90 q296 q115 q376 q2580 q375 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q90 q376)
                                                                                  let q2582 := Cash.Proof.leaf ⟨0, 4, 0⟩ q191
                                                                                  have q2583 := Cash.Proof.both _ _ _ _ _ _ _ q2579 q2581 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2582 q2580)
                                                                                  let q2584 := Cash.Proof.node q2582 q2580
                                                                                  have q2585 := Cash.Proof.both _ _ _ _ _ _ _ q459 q2583 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q273 q2584)
                                                                                  let q2586 := Cash.Proof.node q273 q2584
                                                                                  have q2587 := Cash.Proof.both _ _ _ _ _ _ _ q2578 q2585 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q279 q2586)
                                                                                  have q2588 := Cash.Proof.both _ _ _ _ _ _ _ q382 q2587 (@Cash.Proof.aj _ _ q384 _)
                                                                                  have q2589 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q180 (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                                                                  let q2590 := Cash.Proof.leaf ⟨4, 0, 0⟩ q180
                                                                                  have q2591 := Cash.Proof.both _ _ _ _ _ _ _ q2589 q390 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2590 q391)
                                                                                  let q2592 := Cash.Proof.node q2590 q391
                                                                                  have q2593 := Cash.Proof.left0 _ _ _ _ _ q2591 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2592 q286)
                                                                                  have q2594 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q384 (Cash.Proof.node q279 q2586)) (Cash.Proof.node q2592 q286)
                                                                                  have q2596 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q33 (⟨5, 0, 0⟩) (⟨0, 3, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                  have q2597 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q191 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                                                  have q2598 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q35 (⟨5, 0, 0⟩) (⟨0, 3, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                  have q2599 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q90 q376 q2496 q52 q92 q2598 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q90 q52)
                                                                                  have q2600 := @Cash.Proof.both (NSA.Obj.El q2) _ q2473 q2496 q2582 q2580 Cash.Proof.z q92 q92 q2597 q2599 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q92)
                                                                                  have q2601 := @Cash.Proof.both (NSA.Obj.El q2) _ q273 q2497 q273 q2584 q51 q92 (Cash.Proof.node q51 q92) q1105 q2600 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q51 q92)
                                                                                  have q2602 := Cash.Proof.both _ _ _ _ _ _ _ q374 q2601 (@Cash.Proof.azl _ _ _)
                                                                                  have q2603 := Cash.Proof.both _ _ _ _ _ _ _ q2596 q2602 (@Cash.Proof.aj _ _ q54 _)
                                                                                  have q2604 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q180 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                                                                  have q2605 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q37 (⟨0, 10, 0⟩) (⟨6, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                                                  have q2606 := @Cash.Proof.both (NSA.Obj.El q2) _ q2485 q2505 q2590 q391 Cash.Proof.z q100 q100 q2604 q2605 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q100)
                                                                                  have q2607 := @Cash.Proof.both (NSA.Obj.El q2) _ q2507 q316 q2592 q286 q100 Cash.Proof.z q100 q2606 q388 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q100)
                                                                                  have q2608 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q54 (Cash.Proof.node q51 q92)) q100
                                                                                  have q2612 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.right1 _ _ q981 q138 q153 q132 _ (@Cash.Proof.left0 _ _ q152 q132 q138 _ q132 q165
                                                                                    (@Cash.Proof.azl _ _ q132)) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q981 q132)) q1017
                                                                                  have q2613 := Cash.Proof.left1 _ _ _ _ _ q2612 (@Cash.Proof.aj _ _ q131 _)
                                                                                  have q2619 := @Cash.Proof.right0 (NSA.Obj.El q2) _ q65 q116 q91 Cash.Proof.z q116 q1506 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q116)
                                                                                  let q2620 := Cash.Proof.node q118 q116
                                                                                  have q2621 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q118 q119 q91 q116 q2620 q2619 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q118 q116)
                                                                                  have q2622 := Cash.Proof.right1 _ _ _ _ _ q2621 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q121 q2620)
                                                                                  have q2623 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q121 q2620) q125
                                                                                  have q2625 := @Cash.Proof.right0 (NSA.Obj.El q2) _ q112 q67 q54 Cash.Proof.z q67 q106 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q67)
                                                                                  have q2626 := @Cash.Proof.both (NSA.Obj.El q2) _ q87 q54 q74 q113 Cash.Proof.z q67 q67 q934 q2625 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q67)
                                                                                  have q2627 := Cash.Proof.both _ _ _ _ _ _ _ q703 q108 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2628 := Cash.Proof.both _ _ _ _ _ _ _ q107 q2627 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2629 := @Cash.Proof.both (NSA.Obj.El q2) _ (Cash.Proof.node q87 q54) (Cash.Proof.node q51 q92) q121 q2620 q67 Cash.Proof.z q67 q2626 q2628
                                                                                    (@Cash.Proof.azr (NSA.Obj.El q2) q16 q67)
                                                                                  have q2630 := Cash.Proof.both _ _ _ _ _ _ _ q2629 q105 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q67)
                                                                                  have q2641 := Cash.Proof.mulL _ _ _ _ _ _ (@Cash.Proof.mulR _ _ q131 q132 q232 q266 _ _ q265 (@Cash.Proof.mulL _ _ q131 q231 q132 q182 q255 _ q172 q251
                                                                                    (@Cash.Proof.aj (NSA.Obj.El q2) q16 q182 q255)) (@Cash.Proof.aj _ _ q266 _)) (@Cash.Proof.mulR _ _ q131 q132 q234 q278 _ _ q270
                                                                                    (@Cash.Proof.mulL _ _ q233 q132 q132 q201 q36 _ q272 q188 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q201 q36)) (@Cash.Proof.ajs _ _ q278 _))
                                                                                    (@Cash.Proof.both _ _ q266 _ _ q278 _ _ _ (@Cash.Proof.aj _ _ q266 _) (@Cash.Proof.both _ _ q182 q255 q182 q257 q219 q259 _ q38
                                                                                    (@Cash.Proof.ajs _ _ q255 q257) (@Cash.Proof.aj _ _ q219 q259)) (@Cash.Proof.aj _ _ _ _))
                                                                                  have q2642 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q263) rfl
                                                                                  let q2643 := Cash.Proof.leaf ⟨0, 4, 0⟩ q263
                                                                                  have q2644 := Cash.Proof.mulL _ _ _ _ _ _ q2642 q2469 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2643 q2479)
                                                                                  have q2645 := Cash.Proof.mulL _ _ _ _ _ _ q1221 q2472 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q638 q2474)
                                                                                  let q2646 := Cash.Proof.node q2643 q2479
                                                                                  let q2647 := Cash.Proof.node q638 q2474
                                                                                  have q2648 := Cash.Proof.mulL _ _ _ _ _ _ q2644 q2645 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2646 q2647)
                                                                                  have q2649 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q254) rfl
                                                                                  let q2650 := Cash.Proof.leaf ⟨4, 0, 0⟩ q254
                                                                                  have q2651 := Cash.Proof.mulL _ _ _ _ _ _ q1230 q2649 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q649 q2650)
                                                                                  let q2652 := Cash.Proof.node q649 q2650
                                                                                  have q2653 := Cash.Proof.mulL _ _ _ _ _ _ q2484 q2651 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2486 q2652)
                                                                                  let q2654 := Cash.Proof.node q2486 q2652
                                                                                  have q2655 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q2646 q2647) q2654
                                                                                  let q2657 := Cash.Proof.node q2643 q87
                                                                                  have q2658 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q87 q2643) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2657 q2479)
                                                                                  let q2659 := Cash.Proof.node q2657 q2479
                                                                                  have q2660 := Cash.Proof.right0 _ _ _ _ _ q2658 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2659 q2647)
                                                                                  have q2661 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q2659 q2647) q2654
                                                                                  have q2663 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q33 (⟨4, 0, 0⟩) (⟨0, 3, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q2664 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q200 (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  have q2665 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q35 (⟨4, 0, 0⟩) (⟨0, 3, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q2666 := Cash.Proof.right1 _ _ _ _ _ q2665 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q90 q36)
                                                                                  have q2667 := @Cash.Proof.both (NSA.Obj.El q2) _ q2473 q2474 q2582 q2580 Cash.Proof.z q1440 q1440 q2597 q2666 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q1440)
                                                                                  have q2668 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q273 q2584 q2477 q1440 q2181 q2667 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q273 q1440)
                                                                                  have q2669 := Cash.Proof.both _ _ _ _ _ _ _ q2664 q2668 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q298 q2181)
                                                                                  have q2670 := Cash.Proof.both _ _ _ _ _ _ _ q2663 q2669 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q34 q2184)
                                                                                  have q2671 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q37 (⟨0, 8, 0⟩) (⟨6, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  have q2672 := Cash.Proof.both _ _ _ _ _ _ _ q2604 q2671 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q219)
                                                                                  have q2673 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q184 (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                  have q2674 := @Cash.Proof.both (NSA.Obj.El q2) _ q2488 q2489 q2592 q286 q219 q316 q1099 q2672 q2673 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q219 q316)
                                                                                  have q2675 := @Cash.Proof.both (NSA.Obj.El q2) _ (Cash.Proof.node q2479 q2480) (Cash.Proof.node q2488 q2489) (Cash.Proof.node q384
                                                                                    (Cash.Proof.node q279 q2586)) (Cash.Proof.node q2592 q286) (Cash.Proof.node q34 q2184) q1099 (Cash.Proof.node
                                                                                    (Cash.Proof.node q34 q2184) q1099) q2670 q2674 q2186
                                                                                  have q2677 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q35 (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) rfl
                                                                                  let q2678 := Cash.Proof.node q90 q2496
                                                                                  have q2679 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q90 q36 q2474 q2496 q2678 q2677 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q90 q2496)
                                                                                  have q2680 := Cash.Proof.right1 _ _ _ _ _ q2679 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q273 q2678)
                                                                                  let q2681 := Cash.Proof.node q273 q2678
                                                                                  have q2682 := Cash.Proof.both _ _ _ _ _ _ _ q682 q2680 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q279 q2681)
                                                                                  have q2683 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q33 (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) rfl
                                                                                  let q2684 := Cash.Proof.node q2657 q2509
                                                                                  have q2685 := @Cash.Proof.left1 (NSA.Obj.El q2) _ q2657 q2479 q34 q2509 q2684 q2683 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2657 q2509)
                                                                                  let q2686 := Cash.Proof.node q279 q2681
                                                                                  have q2687 := Cash.Proof.both _ _ _ _ _ _ _ q2685 q2682 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2684 q2686)
                                                                                  have q2688 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q37 (⟨0, 8, 0⟩) (⟨0, 2, 0⟩) (⟨0, 10, 0⟩) rfl
                                                                                  let q2689 := Cash.Proof.node q286 q2650
                                                                                  have q2690 := @Cash.Proof.left0 (NSA.Obj.El q2) _ q649 q2650 q316 q286 q2689 q698 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q286 q2650)
                                                                                  have q2691 := Cash.Proof.both _ _ _ _ _ _ _ q2688 q2690 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2505 q2689)
                                                                                  have q2692 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q2684 q2686) (Cash.Proof.node q2505 q2689)
                                                                                  have q2694 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q800 rfl
                                                                                  have q2695 := @Cash.Proof.mulR (NSA.Obj.El q2) _ q131 q231 q145 q185 q311 (Cash.Proof.node q311 q185) q176 q2694 (@Cash.Proof.ajs
                                                                                    (NSA.Obj.El q2) q16 q185 q311)
                                                                                  have q2696 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q873 rfl
                                                                                  have q2697 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q152 q132 q231 q876 q255 q878 q2696 q2252 (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q876 q255)
                                                                                  have q2698 := @Cash.Proof.mulR (NSA.Obj.El q2) _ q131 q231 q153 q186 q878 (Cash.Proof.node q186 q878) q183 q2697 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q186 q878)
                                                                                  have q2699 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q311 q186) (Cash.Proof.node q185 q878)
                                                                                  have q2700 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q311 q186) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q185 q878) q2699
                                                                                  have q2701 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q2695 q2698 q2700) (Cash.Proof.mulL _ _ _ _ _ _ q209 q205 q215)
                                                                                    (@Cash.Proof.ajs _ _ _ q217)
                                                                                  have q2702 := Cash.Proof.mulL _ _ _ _ _ _ (@Cash.Proof.mulR _ _ q232 q234 q131 q266 q278 _ q2241 q173 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q266 q278)) q2701 q887
                                                                                  have q2703 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q252) rfl
                                                                                  let q2704 := Cash.Proof.node q2203 q369
                                                                                  have q2705 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q311 q221 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q2203 q369 q2704 q2703 q2573 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q2203 q369)
                                                                                  have q2706 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q254) rfl
                                                                                  have q2707 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q830) (@Eq.refl Bool true)
                                                                                  let q2708 := Cash.Proof.leaf ⟨0, 2, 0⟩ q830
                                                                                  have q2709 := Cash.Proof.mulL _ _ _ _ _ _ q2706 q2707 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q857 q2708)
                                                                                  let q2710 := Cash.Proof.node q857 q2708
                                                                                  have q2711 := Cash.Proof.mulL _ _ _ _ _ _ q2705 q2709 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2704 q2710)
                                                                                  have q2712 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q263) rfl
                                                                                  let q2713 := Cash.Proof.node q851 q112
                                                                                  have q2714 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q264 q34 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q851 q112 q2713 q2712 q2562 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q851 q112)
                                                                                  have q2715 := Cash.Proof.mulL _ _ _ _ _ _ q2714 q2569 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2713 q2574)
                                                                                  let q2716 := Cash.Proof.node q2704 q2710
                                                                                  have q2717 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q2713 q2574) q2716
                                                                                  let q2719 := Cash.Proof.node q91 q361
                                                                                  have q2720 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q361 q91) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q51 q2719)
                                                                                  let q2721 := Cash.Proof.node q51 q2719
                                                                                  have q2722 := Cash.Proof.left1 _ _ _ _ _ q2720 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q568 q2721)
                                                                                  let q2723 := Cash.Proof.node q568 q2721
                                                                                  have q2724 := Cash.Proof.left1 _ _ _ _ _ q2722 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2713 q2723)
                                                                                  have q2725 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q2713 q2723) q2716
                                                                                  have q2727 := Cash.Proof.hmul _ _ _ _ _ q407 q436 (@Cash.Proof.mulR _ _ _ _ q138 _ _ _ (@Cash.Proof.mulR _ _ q22 q135 q138 q181 q876 _ q408 q874
                                                                                    (@Cash.Proof.aj _ _ q181 q876)) (@Cash.Proof.mulR _ _ q145 q21 q138 q199 q192 _ q551 q410 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q199 q192))
                                                                                    (@Cash.Proof.ajs _ _ _ _))
                                                                                  have q2728 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q191) rfl
                                                                                  have q2729 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q199 q192 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q637 q565 (Cash.Proof.node q637 q565) q635 q2728
                                                                                    (@Cash.Proof.aj (NSA.Obj.El q2) q16 q637 q565)
                                                                                  have q2730 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q180) rfl
                                                                                  have q2731 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q830) rfl
                                                                                  let q2732 := Cash.Proof.leaf ⟨2, 0, 0⟩ q830
                                                                                  have q2733 := Cash.Proof.mulL _ _ _ _ _ _ q2730 q2731 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q572 q2732)
                                                                                  have q2734 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q637 q565) (Cash.Proof.node q572 q2732)
                                                                                  have q2735 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q2727 q354 (Cash.Proof.mulL _ _ _ _ _ _ q2729 q2733 q2734)
                                                                                  let q2736 := Cash.Proof.node q565 q116
                                                                                  have q2737 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q565 q116) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q65 q2736)
                                                                                  let q2738 := Cash.Proof.node q65 q2736
                                                                                  have q2739 := Cash.Proof.right1 _ _ _ _ _ q2737 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q118 q2738)
                                                                                  let q2740 := Cash.Proof.node q118 q2738
                                                                                  have q2741 := Cash.Proof.left1 _ _ _ _ _ q2739 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q637 q2740)
                                                                                  let q2742 := Cash.Proof.node q637 q2740
                                                                                  have q2743 := Cash.Proof.right1 _ _ _ _ _ q2741 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q121 q2742)
                                                                                  let q2744 := Cash.Proof.node q572 q125
                                                                                  have q2745 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q572 q125) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2744 q2732)
                                                                                  have q2746 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q121 q2742) (Cash.Proof.node q2744 q2732)
                                                                                  have q2748 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q35 (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) rfl
                                                                                  have q2749 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q76 q115 q115 q1033 q1235 q2748 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q76 q1033)
                                                                                  have q2750 := @Cash.Proof.both (NSA.Obj.El q2) _ q359 q115 q565 q116 Cash.Proof.z q1235 q1235 q954 q2749 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q1235)
                                                                                  have q2751 := @Cash.Proof.both (NSA.Obj.El q2) _ q91 q361 q65 q2736 Cash.Proof.z q1235 q1235 q1506 q2750 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q1235)
                                                                                  have q2752 := Cash.Proof.both _ _ _ _ _ _ _ q107 q2751 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q1235)
                                                                                  have q2753 := Cash.Proof.both _ _ _ _ _ _ _ q660 q2752 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q1235)
                                                                                  have q2754 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q33 (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) rfl
                                                                                  let q2755 := Cash.Proof.node q1038 q67
                                                                                  have q2756 := @Cash.Proof.right0 (NSA.Obj.El q2) _ q112 q67 q112 q1038 q2755 q2754 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1038 q67)
                                                                                  have q2757 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q851 q74) q2756 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2289 q2755)
                                                                                  have q2758 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q2289 q2755) q1235
                                                                                  have q2759 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q830 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                  have q2760 := @Cash.Proof.left1 (NSA.Obj.El q2) _ q857 q2708 q2732 Cash.Proof.z q857 q2759 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q857)
                                                                                  have q2761 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q37 (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨8, 0, 0⟩) rfl
                                                                                  have q2762 := Cash.Proof.both _ _ _ _ _ _ _ q961 q2761 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q1044)
                                                                                  have q2763 := @Cash.Proof.left1 (NSA.Obj.El q2) _ q2203 q369 q2744 q1044 (Cash.Proof.node q2203 q1044) q2762 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2203 q1044)
                                                                                  have q2764 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q2203 q1044) q857
                                                                                  have q2765 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q2757 q2753 q2758) (Cash.Proof.both _ _ _ _ _ _ _ q2763 q2760 q2764)
                                                                                    (@Cash.Proof.aj _ _ _ _)
                                                                                  have q2767 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q263 (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  have q2768 := @Cash.Proof.both (NSA.Obj.El q2) _ q2643 q87 q851 q74 q2194 Cash.Proof.z q2194 q2767 q934 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q2194)
                                                                                  have q2769 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q33 (⟨5, 0, 0⟩) (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q2770 := Cash.Proof.right0 _ _ _ _ _ q2769 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q34 q67)
                                                                                  have q2771 := @Cash.Proof.both (NSA.Obj.El q2) _ q2657 q2509 q2289 q2755 q2194 q2245 q2247 q2768 q2770 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2194 q2245)
                                                                                  have q2772 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q35 (⟨5, 0, 0⟩) (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q2773 := Cash.Proof.both _ _ _ _ _ _ _ q703 q2772 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q36)
                                                                                  have q2774 := @Cash.Proof.left1 (NSA.Obj.El q2) _ q273 q2678 q1235 q36 q280 q2773 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q273 q36)
                                                                                  have q2775 := @Cash.Proof.left1 (NSA.Obj.El q2) _ q279 q2681 q1235 q280 q281 q2774 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q279 q280)
                                                                                  have q2776 := @Cash.Proof.both (NSA.Obj.El q2) _ q2684 q2686 (Cash.Proof.node q2289 q2755) q1235 q2247 q281 (Cash.Proof.node q2247 q281) q2771 q2775
                                                                                    (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2247 q281)
                                                                                  have q2777 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q37 (⟨0, 10, 0⟩) (⟨8, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  have q2778 := Cash.Proof.right1 _ _ _ _ _ q2777 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2203 q219)
                                                                                  have q2779 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q254 (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                  have q2780 := @Cash.Proof.left1 (NSA.Obj.El q2) _ q286 q2650 q857 q2206 q2235 q2779 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q286 q2206)
                                                                                  have q2781 := @Cash.Proof.both (NSA.Obj.El q2) _ q2505 q2689 (Cash.Proof.node q2203 q1044) q857 q2258 q2235 (Cash.Proof.node q2258 q2235) q2778 q2780
                                                                                    (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2258 q2235)
                                                                                  have q2783 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q263 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                  have q2784 := Cash.Proof.both _ _ _ _ _ _ _ q1298 q445 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2785 := @Cash.Proof.both (NSA.Obj.El q2) _ q851 q1277 q2194 q2245 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2783 q2784 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2786 := Cash.Proof.both _ _ _ _ _ _ _ q479 q1299 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2787 := Cash.Proof.both _ _ _ _ _ _ _ q374 q2786 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2788 := @Cash.Proof.both (NSA.Obj.El q2) _ q2267 q307 q2247 q281 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2785 q2787 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2789 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q252 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                  have q2790 := @Cash.Proof.both (NSA.Obj.El q2) _ q2271 q312 q2203 q219 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2789 q1304 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2791 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q254 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                  have q2792 := @Cash.Proof.both (NSA.Obj.El q2) _ q316 q857 q286 q2206 Cash.Proof.z Cash.Proof.z Cash.Proof.z q388 q2791 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2793 := @Cash.Proof.both (NSA.Obj.El q2) _ q2276 q2274 q2258 q2235 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2790 q2792 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2794 := @Cash.Proof.both (NSA.Obj.El q2) _ (Cash.Proof.node q2267 q307) (Cash.Proof.node q2276 q2274) (Cash.Proof.node q2247 q281)
                                                                                    (Cash.Proof.node q2258 q2235) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2788 q2793 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2810 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q134) rfl
                                                                                  have q2812 := Cash.Proof.mulL _ _ _ _ _ _ q1134 (@Cash.Proof.mulL _ _ q279 q1189 _ q638 _ _ q636 (@Cash.Proof.mulL _ _ q273 q1187 _ q51 q1843 _ q2196 q1842
                                                                                    (@Cash.Proof.aj _ _ q51 q1843)) (@Cash.Proof.aj _ _ q638 _)) (@Cash.Proof.aj _ _ q54 _)
                                                                                  have q2813 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q789) rfl
                                                                                  have q2814 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q929 q928 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q1850 q1911 q1913 q1847 q2813 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q1850 q1911)
                                                                                  have q2815 := Cash.Proof.mulL _ _ _ _ _ _ q1143 q645 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q100 q649)
                                                                                  let q2816 := Cash.Proof.node q100 q649
                                                                                  have q2817 := Cash.Proof.mulL _ _ _ _ _ _ q2815 q2814 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2816 q1913)
                                                                                  have q2818 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q54 (Cash.Proof.node q638 (Cash.Proof.node q51 q1843))) (Cash.Proof.node q2816 q1913)
                                                                                  have q2820 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q33 (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                                                                  have q2821 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q200 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                                                  have q2822 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q35 (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                                                                  have q2823 := @Cash.Proof.aj (NSA.Obj.El q2) q16 q2473 (Cash.Proof.leaf ⟨6, 0, 0⟩ q35)
                                                                                  let q2824 := Cash.Proof.node q2473 (Cash.Proof.leaf ⟨6, 0, 0⟩ q35)
                                                                                  have q2825 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q2473 q2474 q52 (Cash.Proof.leaf ⟨6, 0, 0⟩ q35) q2824 q2822 q2823
                                                                                  have q2826 := Cash.Proof.left1 _ _ _ _ _ q2825 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1841 q2824)
                                                                                  have q2827 := @Cash.Proof.aj (NSA.Obj.El q2) q16 q51 (Cash.Proof.node q1841 q2824)
                                                                                  have q2828 := Cash.Proof.both _ _ _ _ _ _ _ q2821 (Cash.Proof.left1 _ _ _ _ _ q2826 q2827) (@Cash.Proof.azl _ _ _)
                                                                                  have q2829 := Cash.Proof.both _ _ _ _ _ _ _ q2820 q2828 (@Cash.Proof.aj _ _ _ _)
                                                                                  have q2830 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q184 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                                                                  have q2831 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q37 (⟨0, 4, 0⟩) (⟨0, 8, 0⟩) (⟨0, 12, 0⟩) rfl
                                                                                  have q2832 := @Cash.Proof.aj (NSA.Obj.El q2) q16 q2485 (Cash.Proof.leaf ⟨0, 12, 0⟩ q37)
                                                                                  let q2833 := Cash.Proof.node q2485 (Cash.Proof.leaf ⟨0, 12, 0⟩ q37)
                                                                                  have q2834 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q2831 q2832) q2830 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q2833)
                                                                                  have q2835 := Cash.Proof.left0 _ _ _ _ _ q2834 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2833 q1913)
                                                                                  have q2836 := Cash.Proof.both _ _ _ _ _ _ _ q2829 q2835 (@Cash.Proof.aj _ _ _ _)
                                                                                  have q2837 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q33 (⟨6, 0, 0⟩) (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                                                                  have q2838 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q44 (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                                                                  have q2839 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q35 (⟨6, 0, 0⟩) (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                                                                  have q2840 := Cash.Proof.right1 _ _ _ _ _ q2839 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q90 q897)
                                                                                  have q2841 := @Cash.Proof.both (NSA.Obj.El q2) _ q2473 (Cash.Proof.leaf ⟨6, 0, 0⟩ q35) q2582 q2580 Cash.Proof.z q1412 q1412 q2597 q2840 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 q1412)
                                                                                  have q2842 := @Cash.Proof.left1 (NSA.Obj.El q2) _ q1841 q2824 q2584 q1412 (Cash.Proof.node q1841 q1412) q2841 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1841 q1412)
                                                                                  have q2843 := Cash.Proof.both _ _ _ _ _ _ _ q2838 q2842 (@Cash.Proof.aj _ _ q1279 _)
                                                                                  have q2844 := @Cash.Proof.aj (NSA.Obj.El q2) q16 q279 (Cash.Proof.node q1279 (Cash.Proof.node q1841 q1412))
                                                                                  have q2845 := Cash.Proof.both _ _ _ _ _ _ _ q2837 (Cash.Proof.right1 _ _ _ _ _ q2843 q2844) (@Cash.Proof.aj _ _ q906 _)
                                                                                  have q2846 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q16 q37 (⟨0, 12, 0⟩) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                                                                  have q2847 := Cash.Proof.both _ _ _ _ _ _ _ q2604 q2846 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q913)
                                                                                  have q2848 := Cash.Proof.right0 _ _ _ _ _ q2847 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q913 q286)
                                                                                  let q2849 := Cash.Proof.node q913 q286
                                                                                  have q2850 := Cash.Proof.left0 _ _ _ _ _ q2848 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2849 q1913)
                                                                                  have q2851 := Cash.Proof.both _ _ _ _ _ _ _ q2845 q2850 (@Cash.Proof.aj _ _ _ _)
                                                                                  let q2853 := Cash.Proof.node q91 q1841
                                                                                  have q2854 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q16 q91 q1841) (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2853 q1412)
                                                                                  let q2855 := Cash.Proof.node q2853 q1412
                                                                                  have q2856 := Cash.Proof.right1 _ _ _ _ _ q2854 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1279 q2855)
                                                                                  let q2857 := Cash.Proof.node q1279 q2855
                                                                                  have q2858 := Cash.Proof.right1 _ _ _ _ _ q2856 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q279 q2857)
                                                                                  let q2859 := Cash.Proof.node q279 q2857
                                                                                  have q2860 := Cash.Proof.right1 _ _ _ _ _ q2858 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q906 q2859)
                                                                                  have q2861 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q906 q2859) (Cash.Proof.node q2849 q1913)
                                                                                  have q2863 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q777) rfl
                                                                                  let q2864 := Cash.Proof.node q1354 q296
                                                                                  have q2865 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q1841 q36 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q1354 q296 q2864 q2863 q295 (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q1354 q296)
                                                                                  have q2866 := Cash.Proof.mulL _ _ _ _ _ _ q294 q2865 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q210 q2864)
                                                                                  let q2867 := Cash.Proof.node q210 q2864
                                                                                  have q2868 := Cash.Proof.mulL _ _ _ _ _ _ q293 q2866 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q298 q2867)
                                                                                  have q2869 := Cash.Proof.mulL _ _ _ _ _ _ (@Cash.Proof.mulL _ _ q74 q34 _ q87 q304 _ q2221 q302 (@Cash.Proof.aj _ _ q87 q304)) q2868 (@Cash.Proof.aj _ _ _ _)
                                                                                  have q2870 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q791) rfl
                                                                                  have q2871 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q16 q789) rfl
                                                                                  let q2872 := Cash.Proof.leaf ⟨2, 0, 0⟩ q789
                                                                                  have q2873 := Cash.Proof.mulL _ _ _ _ _ _ q2870 q2871 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1364 q2872)
                                                                                  let q2874 := Cash.Proof.node q1364 q2872
                                                                                  have q2875 := Cash.Proof.mulL _ _ _ _ _ _ q1203 q2873 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q1075 q2874)
                                                                                  have q2876 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node (Cash.Proof.node q87 q304) (Cash.Proof.node q298 q2867)) (Cash.Proof.node q1075 q2874)
                                                                                  have q2878 := @Cash.Proof.right0 (NSA.Obj.El q2) _ q112 q67 q304 q384 q866 q382 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q384 q67)
                                                                                  have q2879 := @Cash.Proof.both (NSA.Obj.El q2) _ q87 q304 q74 q113 Cash.Proof.z q866 q866 q934 q2878 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q866)
                                                                                  let q2880 := Cash.Proof.node q65 q1354
                                                                                  have q2881 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El q2) q16 q1354 q65) q2282 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2880 q2281)
                                                                                  let q2882 := Cash.Proof.node q2880 q2281
                                                                                  have q2883 := Cash.Proof.both _ _ _ _ _ _ _ q2280 q2881 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q689 q2882)
                                                                                  let q2884 := Cash.Proof.node q689 q2882
                                                                                  have q2885 := Cash.Proof.left1 _ _ _ _ _ q2883 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q298 q2884)
                                                                                  let q2886 := Cash.Proof.node q298 q2884
                                                                                  have q2887 := Cash.Proof.both _ _ _ _ _ _ _ q2879 q2885 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q866 q2886)
                                                                                  let q2888 := Cash.Proof.node q391 q316
                                                                                  have q2889 := @Cash.Proof.left0 (NSA.Obj.El q2) _ q312 q316 q125 q391 q2888 q390 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q391 q316)
                                                                                  have q2890 := Cash.Proof.left0 _ _ _ _ _ q2889 (@Cash.Proof.aj (NSA.Obj.El q2) q16 q2888 q2874)
                                                                                  have q2891 := @Cash.Proof.aj (NSA.Obj.El q2) q16 (Cash.Proof.node q866 q2886) (Cash.Proof.node q2888 q2874)
                                                                                  have q2893 := Cash.Proof.right0 _ _ _ _ _ q2301 (@Cash.Proof.azl (NSA.Obj.El q2) q16 q67)
                                                                                  have q2894 := Cash.Proof.both _ _ _ _ _ _ _ q1506 q2144 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2895 := Cash.Proof.both _ _ _ _ _ _ _ q2894 q2305 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2896 := Cash.Proof.both _ _ _ _ _ _ _ q2303 q2895 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2897 := Cash.Proof.both _ _ _ _ _ _ _ q1112 q2896 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2898 := Cash.Proof.both _ _ _ _ _ _ _ q2893 q2897 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q67)
                                                                                  have q2899 := Cash.Proof.both _ _ _ _ _ _ _ q2311 q1119 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2900 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q16 q789 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                  have q2901 := @Cash.Proof.both (NSA.Obj.El q2) _ q1850 q1911 q1364 q2872 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2165 q2900 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2902 := @Cash.Proof.both (NSA.Obj.El q2) _ q2849 q1913 q2888 q2874 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2899 q2901 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)
                                                                                  have q2903 := @Cash.Proof.both (NSA.Obj.El q2) _ (Cash.Proof.node q906 q2859) (Cash.Proof.node q2849 q1913) (Cash.Proof.node q866 q2886)
                                                                                    (Cash.Proof.node q2888 q2874) q67 Cash.Proof.z q67 q2898 q2902 (@Cash.Proof.azr (NSA.Obj.El q2) q16 q67)
                                                                                  have q2910 := fun (q1527 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q124 q125)) => have q2458 := (fun
                                                                                    (q1528 : Cash.Proof.Holds Cash.Proof.Kind.ge q152) => have q1540 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q407 q1528 q150) q72 :);
                                                                                    have q1816 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q407 q1528 q150) (@Cash.Proof.mulR _ _ _ q234 q138 _ _ _
                                                                                    (@Cash.Proof.mulR _ _ q986 q131 q138 q1798 q331 _ q1796 q550 (@Cash.Proof.ajs _ _ q1798 q331)) (@Cash.Proof.mulR _ _ q233 q132 q138 q413 q341 _ q409 q552
                                                                                    (@Cash.Proof.aj _ _ q413 q341)) (@Cash.Proof.ajs _ _ _ _)) :); have q1825 := (Cash.Proof.heqMul _ _ _ q1816
                                                                                    (Cash.Proof.mulL _ _ _ _ _ _ q1819 q1823 q1824) :); have q1826 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q1540 q1541) q1825
                                                                                    (@Cash.Proof.right0 _ _ _ _ q1542 _ _ (@Cash.Proof.right1 _ _ q199 q192 q1542 _ _ (@Cash.Proof.ajs _ _ q1542 q192) (@Cash.Proof.aj _ _ q199 _))
                                                                                    (@Cash.Proof.aj _ _ _ _)) :); have q2175 := (fun (q1529 : Cash.Proof.Holds Cash.Proof.Kind.ge q231) => have q1535 := (Cash.Proof.heqMul _ _ _
                                                                                    (Cash.Proof.heq _ _ q432 q1529 q229) q63 :); have q1600 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q432 q1529 q229) q1599 :); have q1790 := (fun
                                                                                    (q1530 : Cash.Proof.Holds Cash.Proof.Kind.ge q983) => have q1533 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q922 q1530 q984) q70 :);
                                                                                    have q1539 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q1533 q1534) (Cash.Proof.heqMul _ _ _ q1535 q1536) (@Cash.Proof.aj
                                                                                    (NSA.Obj.El q2) q16 q1537 q1538) :); have q1544 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q1540 q1541) q1539 q1543 :);
                                                                                    have q1545 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.hsq _ _ q42) q1544 (@Cash.Proof.right1 _ _ _ q1542 q273 _ _
                                                                                    (@Cash.Proof.aj _ _ q273 q1542) (@Cash.Proof.aj _ _ _ _)) :); have q1591 := (fun (q1531 : Cash.Proof.Holds Cash.Proof.Kind.ge q995) =>
                                                                                    have q1577 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q1314 q1531 q993) q61 :); have q1579 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
                                                                                    (Cash.Proof.heqMul _ _ _ q1577 q1578) (Cash.Proof.hmul _ _ _ _ _ q1527 q1546 q1569) (Cash.Proof.right0 _ _ _ _ _ q1575 q1576) :);
                                                                                    have q1589 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q1545 q1579 (Cash.Proof.right0 _ _ _ _ _ q1587 q1588) :);
                                                                                    have q1590 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q1532 q1589 (@Cash.Proof.both _ _ _ q219 _ q312 _ _ _
                                                                                    (@Cash.Proof.both _ _ q34 q36 q304 q296 _ _ _ q477 q481 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)) q487 (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)) :); (Cash.Proof.hfalse q1590 :) :); have q1788 := (fun (q1592 : Cash.Proof.Holds Cash.Proof.Kind.gt q981) =>
                                                                                    have q1608 := (fun (q1606 : Cash.Proof.Holds Cash.Proof.Kind.eq q995) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q1606 q1592 q1008) :);
                                                                                    have q1609 := (Or.resolve_right (Or.imp q1001 q1005 (And.right q1006)) q1608 :); have q1610 := (Cash.Proof.heqMul _ _ _
                                                                                    (Cash.Proof.heqMul _ _ _ q1609 q1018) (Cash.Proof.mulL _ _ _ _ _ _ q501 q538 q548) :); have q1636 := (Cash.Proof.heqMul _ _ _ q1610
                                                                                    (Cash.Proof.mulL _ _ _ _ _ _ q1627 q1632 q1635) :); have q1637 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q1533 q1534) q1636
                                                                                    (@Cash.Proof.right0 _ _ _ q587 q1537 _ _ (@Cash.Proof.right0 _ _ q1633 q1634 q1537 _ _ (@Cash.Proof.aj _ _ q1537 q1633) (@Cash.Proof.aj _ _ _ q1634))
                                                                                    (@Cash.Proof.aj _ _ _ q587)) :); have q1643 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q1637 (Cash.Proof.heqMul _ _ _ q1535 q1536)
                                                                                    (Cash.Proof.left0 _ _ _ _ _ q1641 q1642) :); have q1655 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q1540 q1541) q1643
                                                                                    (Cash.Proof.right0 _ _ _ _ _ q1653 q1654) :); have q1657 := (Cash.Proof.heqMul _ _ _ (@Cash.Proof.heqMul _ _ _ _ _
                                                                                    (Cash.Proof.heqMul _ _ _ q1609 q1018) q1027) q1656 :); have q1735 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q1657 q1709 q1734 :);
                                                                                    have q1757 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q1735 (Cash.Proof.hmul _ _ _ _ _ q1527 q1546 q1569) q1756 :);
                                                                                    have q1780 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q1655 q1757 q1779 :); have q1787 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
                                                                                    (Cash.Proof.heqMul _ _ _ q1600 q1605) q1780 q1786 :); (Cash.Proof.hfalse q1787 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q1008) q1591 q1788 :) :);
                                                                                    have q2173 := (fun (q1791 : Cash.Proof.Holds Cash.Proof.Kind.gt q986) => have q1829 := (fun (q1827 : Cash.Proof.Holds Cash.Proof.Kind.eq q983) =>
                                                                                    Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q1827 q1791 q1177) :); have q1830 := (Or.resolve_right (Or.imp q1171 q1175 (And.right q921)) q1829 :);
                                                                                    have q1831 := (Cash.Proof.heqMul _ _ _ q1830 (Cash.Proof.mulL _ _ _ _ _ _ q1184 q1182 q1185) :); have q1854 := (Cash.Proof.heqMul _ _ _
                                                                                    (Cash.Proof.heqMul _ _ _ q1831 q1839) (Cash.Proof.mulL _ _ _ _ _ _ q1846 q1851 q1853) :); have q1932 := (Cash.Proof.heqMul _ _ _
                                                                                    (Cash.Proof.heqMul _ _ _ q1831 q1916) (Cash.Proof.mulL _ _ _ _ _ _ q1924 q1930 q1931) :);
                                                                                    have q1946 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q1889 q1932 (Cash.Proof.both _ _ _ _ _ _ _ q1941 q1944 q1945) :);
                                                                                    have q1956 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q1946 (Cash.Proof.hmul _ _ _ _ _ q1527 q1546 q1569) q1955 :); have q1992 := (fun
                                                                                    (q1792 : Cash.Proof.Holds Cash.Proof.Kind.ge q995) => have q1855 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q1314 q1792 q993) q61 :);
                                                                                    have q1863 := (Cash.Proof.hadd _ _ _ _ _ q1854 (Cash.Proof.heqMul _ _ _ q1855 q1578) (Cash.Proof.left0 _ _ _ _ _ q1861 q1862) :);
                                                                                    have q1864 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q1863 (Cash.Proof.heqMul _ _ _ q1535 q1536) (@Cash.Proof.left0 _ _ _ q1852 q1538 _ _
                                                                                    (@Cash.Proof.left0 _ _ q54 q1860 q1538 _ _ (@Cash.Proof.aj _ _ q54 q1538) (@Cash.Proof.aj _ _ _ q1860)) (@Cash.Proof.aj _ _ _ q1852)) :);
                                                                                    have q1879 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q1826 q1864 (Cash.Proof.both _ _ _ _ _ _ _ q1873 q1877 q1878) :);
                                                                                    have q1978 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q1879 q1956 q1977 :);
                                                                                    have q1991 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q326 q772 q1815) q1978 q1990 :);
                                                                                    (Cash.Proof.hfalse q1991 :) :); have q2171 := (fun (q1993 : Cash.Proof.Holds Cash.Proof.Kind.gt q981) => have q1996 := (fun
                                                                                    (q1994 : Cash.Proof.Holds Cash.Proof.Kind.eq q995) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q1994 q1993 q1008) :); have q1997 := (Or.resolve_right
                                                                                    (Or.imp q1001 q1005 (And.right q1006)) q1996 :); have q1998 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q1997 q1018)
                                                                                    (Cash.Proof.mulL _ _ _ _ _ _ q501 q538 q548) :); have q1999 := (Cash.Proof.heqMul _ _ _ q1998 (Cash.Proof.mulL _ _ _ _ _ _ q1627 q1632 q1635) :);
                                                                                    have q2018 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ (Cash.Proof.hadd _ _ _ _ _ q1854 q1999 q2017) (Cash.Proof.heqMul _ _ _ q1535 q1536)
                                                                                    (@Cash.Proof.left0 _ _ _ _ q1538 _ _ (@Cash.Proof.left0 _ _ q1721 _ q1538 _ _ (@Cash.Proof.aj _ _ q1721 q1538) (@Cash.Proof.aj _ _ _ _))
                                                                                    (@Cash.Proof.aj _ _ _ _)) :); have q2040 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q1826 q2018 q2039 :);
                                                                                    have q2056 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.heqMul _ _ _ _ _ (@Cash.Proof.heqMul _ _ _ _ _
                                                                                    (Cash.Proof.heqMul _ _ _ q1997 q1018) q1027) q1656) q1690 (Cash.Proof.both _ _ _ _ _ _ _ q2049 q2054 q2055) :);
                                                                                    have q2073 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q326 q772 q1815) q2056 q2072 :);
                                                                                    have q2108 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q2073 q1932 q2107 :);
                                                                                    have q2140 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q2108 (Cash.Proof.hmul _ _ _ _ _ q1527 q1546 q1569) q2139 :);
                                                                                    have q2169 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q2040 q2140 q2168 :); have q2170 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
                                                                                    (Cash.Proof.heqMul _ _ _ q1600 q1605) q2169 q1786 :); (Cash.Proof.hfalse q2170 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q1008) q1992 q2171 :) :); (Or.elim
                                                                                    (Cash.Proof.branchWeak _ _ q1177) q1790 q2173 :) :); have q2187 := (@Cash.Proof.hadd (NSA.Obj.El q2) _ Cash.Proof.Kind.ge Cash.Proof.Kind.eq
                                                                                    (Cash.Proof.node (Cash.Proof.node q34 (Cash.Proof.node q298 q280)) q1099) q90 (Cash.Proof.node (Cash.Proof.node q34 q2184) q1099) (Cash.Proof.hsq _ _ q1881)
                                                                                    (Cash.Proof.heqMul _ _ _ q1540 q2180) (Cash.Proof.left0 _ _ _ _ _ q2185 q2186) :); have q2456 := (fun (q2176 : Cash.Proof.Holds Cash.Proof.Kind.gt q135) =>
                                                                                    have q2190 := (fun (q2188 : Cash.Proof.Holds Cash.Proof.Kind.eq q231) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q2188 q2176 q244) :);
                                                                                    have q2191 := (Or.resolve_right (Or.imp q237 q241 (And.right q242)) q2190 :); have q2192 := (Cash.Proof.heqMul _ _ _ q2191
                                                                                    (Cash.Proof.mulL _ _ _ _ _ _ q268 q282 q291) :); have q2213 := (Cash.Proof.heqMul _ _ _ q2192 (Cash.Proof.mulL _ _ _ _ _ _ q2201 q2210 q2212) :);
                                                                                    have q2216 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (@Cash.Proof.hadd _ _ _ _ q135 q986 _ q2176 q922 (@Cash.Proof.ajs _ _ q135 q986)) q2191 q2215 :);
                                                                                    have q2218 := (fun (q2214 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.node q983 q22) (Cash.Proof.node q145 q21))) =>
                                                                                    have q2217 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q2214 q2216 (@Cash.Proof.both _ _ _ _ _ q234 _ _ _
                                                                                    (@Cash.Proof.both _ _ q983 q22 q986 q131 _ _ _ q1177 (@Cash.Proof.cLeaf _ _ q17 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)) (@Cash.Proof.both _ _ q145 q21 q233 q132 _ _ _ q142 q147 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z))
                                                                                    (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)) :); (Cash.Proof.hfalse q2217 :) :); have q2219 := (Or.resolve_left (Or.imp q1171 q1175
                                                                                    (And.right q921)) q2218 :); have q2220 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q2219 q1183) q70 :);
                                                                                    have q2227 := (Cash.Proof.hadd _ _ _ _ _ q2213 (Cash.Proof.heqMul _ _ _ q2220 q2221) (Cash.Proof.left0 _ _ _ _ _ q2225 q2226) :);
                                                                                    have q2239 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q2187 q2227 (Cash.Proof.both _ _ _ _ _ _ _ q2232 q2237 q2238) :);
                                                                                    have q2263 := (Cash.Proof.heqMul _ _ _ q2191 (Cash.Proof.mulL _ _ _ _ _ _ q2248 q2254 q2262) :); have q2279 := (Cash.Proof.heqMul _ _ _ q2263
                                                                                    (Cash.Proof.mulL _ _ _ _ _ _ q2269 q2277 q2278) :); have q2298 := (Cash.Proof.hadd _ _ _ _ _ q2279 q1527
                                                                                    (Cash.Proof.both _ _ _ _ _ _ _ q2293 q2296 q2297) :); have q2317 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q2239 q2298 q2316 :);
                                                                                    have q2319 := (fun (q2177 : Cash.Proof.Holds Cash.Proof.Kind.ge q995) => have q2178 := (Cash.Proof.heqMul _ _ _
                                                                                    (Cash.Proof.heq _ _ q1314 q2177 q993) q61 :); have q2318 := (@Cash.Proof.hadd (NSA.Obj.El q2) _ Cash.Proof.Kind.eq Cash.Proof.Kind.gt q91 q65 Cash.Proof.z
                                                                                    (Cash.Proof.heqMul _ _ _ q2178 q2179) q2317 q1506 :); (Cash.Proof.hfalse q2318 :) :); have q2413 := (Cash.Proof.heqMul _ _ _ q2263
                                                                                    (Cash.Proof.mulL _ _ _ _ _ _ q2406 q2411 q2412) :); have q2425 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q2413
                                                                                    (Cash.Proof.hmul _ _ _ _ _ q1527 q1546 q1569) (Cash.Proof.both _ _ _ _ _ _ _ q2420 q2423 q2424) :); have q2454 := (fun
                                                                                    (q2320 : Cash.Proof.Holds Cash.Proof.Kind.gt q981) => have q2323 := (fun (q2321 : Cash.Proof.Holds Cash.Proof.Kind.eq q995) => Cash.Proof.hfalse
                                                                                    (Cash.Proof.hadd _ _ _ _ _ q2321 q2320 q1008) :); have q2324 := (Or.resolve_right (Or.imp q1001 q1005 (And.right q1006)) q2323 :);
                                                                                    have q2325 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q2324 q1018) q1132 :); have q2354 := (Cash.Proof.hadd _ _ _ _ _ q2192
                                                                                    (@Cash.Proof.heqMul _ _ _ _ _ (@Cash.Proof.heqMul _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q2324 q1018) (Cash.Proof.mulL _ _ _ _ _ _ q501 q538 q548))
                                                                                    (Cash.Proof.mulL _ _ _ _ _ _ q1627 q1632 q1635)) q2353 :); have q2361 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q2354
                                                                                    (Cash.Proof.heqMul _ _ _ q2220 q1534) (Cash.Proof.left0 _ _ _ _ _ q2358 q2360) :); have q2373 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _
                                                                                    (Cash.Proof.heqMul _ _ _ q1540 q1541) q2361 (Cash.Proof.right0 _ _ _ _ _ q2371 q2372) :); have q2399 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _
                                                                                    (@Cash.Proof.heqMul _ _ _ _ _ (@Cash.Proof.heqMul _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q2324 q1018) q1027) q1656) q2373 q2398 :);
                                                                                    have q2445 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q2399 q2425 q2444 :); have q2453 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
                                                                                    (Cash.Proof.heqMul _ _ _ q2325 q2332) q2445 q2452 :); (Cash.Proof.hfalse q2453 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q1008) q2319 q2454 :) :); (Or.elim
                                                                                    (Cash.Proof.branchWeak _ _ q244) q2175 q2456 :) :); have q2747 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q2735 q1527
                                                                                    (Cash.Proof.both _ _ _ _ _ _ _ q2743 q2745 q2746) :); have q2908 := (fun (q2459 : Cash.Proof.Holds Cash.Proof.Kind.gt q138) => have q2466 := (fun
                                                                                    (q2464 : Cash.Proof.Holds Cash.Proof.Kind.eq q152) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q2464 q2459 q165) :); have q2467 := (Or.resolve_right
                                                                                    (Or.imp q158 q162 (And.right q163)) q2466 :); have q2492 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q2467 q2468)
                                                                                    (Cash.Proof.mulL _ _ _ _ _ _ q2481 q2490 q2491) :); have q2511 := (Cash.Proof.hadd _ _ _ _ _ q1658 q2492
                                                                                    (Cash.Proof.both _ _ _ _ _ _ _ q2502 q2508 q2510) :); have q2561 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q2467 q2541)
                                                                                    (Cash.Proof.mulL _ _ _ _ _ _ q2554 q2559 q2560) :); have q2576 := (Cash.Proof.heqMul _ _ _ (@Cash.Proof.heqMul _ _ _ _ _ q2467
                                                                                    (Cash.Proof.mulL _ _ _ _ _ _ q174 q216 q224)) (Cash.Proof.mulL _ _ _ _ _ _ q2570 q2573 q2575) :); have q2595 := (Cash.Proof.hadd _ _ _ _ _ q2561 q2576
                                                                                    (Cash.Proof.both _ _ _ _ _ _ _ q2588 q2593 q2594) :); have q2609 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q2511 q2595
                                                                                    (Cash.Proof.both _ _ _ _ _ _ _ q2603 q2607 q2608) :); have q2614 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q2467
                                                                                    (@Cash.Proof.hadd _ _ _ _ q138 q981 _ q2459 q1314 (@Cash.Proof.ajs _ _ q138 q981)) q2613 :); have q2616 := (fun (q2611 : Cash.Proof.Holds Cash.Proof.Kind.eq
                                                                                    (Cash.Proof.node q22 q998)) => have q2615 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q2611 q2614 (@Cash.Proof.both _ _ q22 q998 q131 _ _ _ _
                                                                                    (@Cash.Proof.cLeaf _ _ q17 _ _ (@Eq.refl Bool true)) (@Cash.Proof.both _ _ q233 q996 q145 _ _ _ _ q143
                                                                                    (@Cash.Proof.both _ _ q995 q21 q981 q132 _ _ _ q1008 q147 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)) (@Cash.Proof.azl
                                                                                    (NSA.Obj.El q2) q16 Cash.Proof.z)) (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)) :); (Cash.Proof.hfalse q2615 :) :); have q2617 := (Or.resolve_left
                                                                                    (Or.imp q1001 q1005 (And.right q1006)) q2616 :); have q2618 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q2617 q1014) q61 :);
                                                                                    have q2624 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q2618 q2179) q1527 (Cash.Proof.right0 _ _ _ _ _ q2622 q2623) :);
                                                                                    have q2676 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q2492 q2595 q2675 :); have q2718 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q2467 q2702)
                                                                                    (Cash.Proof.mulL _ _ _ _ _ _ q2715 q2711 q2717) :); have q2726 := (Cash.Proof.hadd _ _ _ _ _ q2718 (Cash.Proof.heqMul _ _ _ q2618 q2179)
                                                                                    (Cash.Proof.left0 _ _ _ _ _ q2724 q2725) :); have q2766 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q2726 q2747 q2765 :);
                                                                                    have q2798 := (fun (q2460 : Cash.Proof.Holds Cash.Proof.Kind.ge q983) => have q2463 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q922 q2460 q984) q70 :);
                                                                                    have q2610 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ q2463 q2221) q2609 (@Cash.Proof.right0 _ _ _ q100 q87 _ _
                                                                                    (@Cash.Proof.right0 _ _ q54 _ q87 _ _ (@Cash.Proof.aj _ _ q87 q54) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ q100)) :);
                                                                                    have q2631 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q2610 q2624 q2630 :); have q2633 := (fun
                                                                                    (q2461 : Cash.Proof.Holds Cash.Proof.Kind.ge q231) => have q2462 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q432 q2461 q229) q63 :);
                                                                                    have q2632 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q2462 q2265) q2631 q445 :); (Cash.Proof.hfalse q2632 :) :);
                                                                                    have q2796 := (fun (q2634 : Cash.Proof.Holds Cash.Proof.Kind.gt q135) => have q2637 := (fun (q2635 : Cash.Proof.Holds Cash.Proof.Kind.eq q231) =>
                                                                                    Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q2635 q2634 q244) :); have q2638 := (Or.resolve_right (Or.imp q237 q241 (And.right q242)) q2637 :);
                                                                                    have q2639 := (Cash.Proof.heqMul _ _ _ q2638 (Cash.Proof.mulL _ _ _ _ _ _ q2248 q2254 q2262) :); have q2640 := (Cash.Proof.heqMul _ _ _ q2639
                                                                                    (Cash.Proof.mulL _ _ _ _ _ _ q2269 q2277 q2278) :); have q2656 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q2638 q2641)
                                                                                    (Cash.Proof.mulL _ _ _ _ _ _ q2648 q2653 q2655) :); have q2662 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q2463 q2221) q2656
                                                                                    (Cash.Proof.right0 _ _ _ _ _ q2660 q2661) :); have q2693 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q2662 q2676
                                                                                    (Cash.Proof.both _ _ _ _ _ _ _ q2687 q2691 q2692) :); have q2782 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q2693 q2766
                                                                                    (Cash.Proof.both _ _ _ _ _ _ _ q2776 q2781 q2261) :); have q2795 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q2640 q2782 q2794 :);
                                                                                    (Cash.Proof.hfalse q2795 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q244) q2633 q2796 :) :); have q2906 := (fun
                                                                                    (q2799 : Cash.Proof.Holds Cash.Proof.Kind.gt q986) => have q2803 := (fun (q2801 : Cash.Proof.Holds Cash.Proof.Kind.eq q983) => Cash.Proof.hfalse
                                                                                    (Cash.Proof.hadd _ _ _ _ _ q2801 q2799 q1177) :); have q2804 := (Or.resolve_right (Or.imp q1171 q1175 (And.right q921)) q2803 :);
                                                                                    have q2805 := (Cash.Proof.hadd _ _ _ _ _ q2804 q432 (@Cash.Proof.left0 _ _ _ _ q135 _ _ (@Cash.Proof.left1 _ _ q983 q22 q135 _ _
                                                                                    (@Cash.Proof.aj _ _ q22 q135) (@Cash.Proof.aj _ _ q983 _)) (@Cash.Proof.aj _ _ _ _)) :);
                                                                                    have q2806 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q2805 q2799 (@Cash.Proof.left0 _ _ _ _ q986 _ _ (@Cash.Proof.left0 _ _ q983 _ q986 _ _ q1177
                                                                                    (@Cash.Proof.azl _ _ _)) (@Cash.Proof.aj _ _ _ _)) :); have q2808 := (fun (q2800 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q232 q234)) =>
                                                                                    have q2807 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q2800 q2806 (@Cash.Proof.both _ _ q232 q234 _ _ _ _ _
                                                                                    (@Cash.Proof.both _ _ q131 q231 q22 q135 _ _ _ q18 q244 (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z))
                                                                                    (@Cash.Proof.both _ _ q233 q132 q145 q21 _ _ _ q143 (@Cash.Proof.cLeaf _ _ q20 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z))
                                                                                    (@Cash.Proof.azl (NSA.Obj.El q2) q16 Cash.Proof.z)) :); (Cash.Proof.hfalse q2807 :) :); have q2809 := (Or.resolve_left (Or.imp q237 q241
                                                                                    (And.right q242)) q2808 :); have q2811 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q2809 q2810) q63 :); have q2819 := (Cash.Proof.heqMul _ _ _
                                                                                    (@Cash.Proof.heqMul _ _ _ _ _ (@Cash.Proof.heqMul _ _ _ _ _ q2804 (Cash.Proof.mulL _ _ _ _ _ _ q1184 q1182 q1185)) q1197)
                                                                                    (Cash.Proof.mulL _ _ _ _ _ _ q2812 q2817 q2818) :); have q2852 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _
                                                                                    (Cash.Proof.hadd _ _ _ _ _ q2819 q2492 q2836) q2595 q2851 :); have q2862 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _
                                                                                    (Cash.Proof.heqMul _ _ _ q2618 q2179) q2852 (Cash.Proof.right0 _ _ _ _ _ q2860 q2861) :); have q2877 := (Cash.Proof.heqMul _ _ _
                                                                                    (@Cash.Proof.heqMul _ _ _ _ _ (@Cash.Proof.heqMul _ _ _ _ _ q2804 (Cash.Proof.mulL _ _ _ _ _ _ q1184 q1182 q1185)) q1916)
                                                                                    (Cash.Proof.mulL _ _ _ _ _ _ q2869 q2875 q2876) :); have q2892 := (Cash.Proof.hadd _ _ _ _ _ q2877 q1527
                                                                                    (Cash.Proof.both _ _ _ _ _ _ _ q2887 q2890 q2891) :); have q2904 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q2862 q2892 q2903 :);
                                                                                    have q2905 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q2811 q2265) q2904 q445 :); (Cash.Proof.hfalse q2905 :) :); (Or.elim
                                                                                    (Cash.Proof.branchWeak _ _ q1177) q2798 q2906 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q165) q2458 q2908 :)
                                                                                  have q2912 := fun (q1 : ¬q11 = q13) => Or.elim (Or.imp q103 q128 (Cash.Proof.neCases _ _ _ q1)) q1526 q2910
                                                                                  exact Classical.byContradiction q2912)

theorem near_self (X : V.Flag) : X.excess X 2 = 0 := by
  have a := excess_down (by norm_num : (0:G.R) ≤ 2) X X
  rw [excess_zero] at a; exact le_antisymm (by simpa using a) (X.excess_nonneg ..)

theorem drop {O : C.Obj} (s : Stack O V)
    (h : Surf water f X m) (flat : Smooth water X m) (loud : Loud X m) :
    ∃ (W : C.Obj) (Y : Board A W) (t : G.R), Stack O W ∧ Surf wave f Y t ∧
      Smooth wave Y t ∧ Loud Y t ∧ Ground Y := by
  obtain ⟨b,mb,nb,u⟩ := h.bounded
  have gp : 0 < grain := by (set_option backward.isDefEq.respectTransparency false in
                             have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                             let q4 := Q 509999970
                             let q5 := Tropic.Op.inv q3 q4
                             have q6 := Tropic.Op.scaleMul _ _ _ (1 / q4) _ _ (Tropic.Op.divRow q3 (Tropic.Step.one q3) q4) (Tropic.Op.oneRow q3)
                             have q7 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => 1 / q4) fun h => q5 }) 0 (1 / q4) 5 rfl rfl
                             have q8 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => 1 / q4) fun h => q5 }) 1 q5 5 rfl rfl
                             have q9 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rscale _ _ _ _ q7 _ _ q8 _ _ q6)
                             have q16 := fun (q14 : Tropic.Good q3 true true q5) => @Iff.mp (0 < q4) (¬Tropic.Good q3 true true q4) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q4) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _
                               (@Tropic.Step.inv_good q3 q4 q5 rfl _ _) q14)
                             have q18 := fun (q1 : ¬0 < grain) => have q11 := (fun (q10 : ¬Tropic.Good q3 true true (1 / q4)) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q3 _ _) q10) :); have q12 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q7
                               (Classical.byContradiction q11) :); have q13 := (Tropic.Lin.plus _ _ _ _ _ q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0))) q12 :);
                               (Tropic.Lin.finish q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => 1 / q4) fun h => q5 }) true q5 true (Tropic.Pack.spot (Nat.pow 5 1)) (@Tropic.spot_intro _ _ 1 _ 5 rfl rfl) (Tropic.Pack.plus
                                  (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 5 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 5 1)) 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) q13 0
                                  (@Tropic.checked q3 _ _ 5 rfl rfl) q16 :)
                             exact Classical.byContradiction q18)
  obtain ⟨n,nl,nr⟩ : ∃ n : ℕˢ, 2*b/grain ≤ n ∧ (n:ℝˢ) ≤ 2*b/grain+1 := by
    have y : 0 ≤ 2*b/grain := by (set_option backward.isDefEq.respectTransparency false in
                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                  let q3 := 2 * b
                                  have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                  have q6 := Tropic.Op.scaleMul q5 2 b q3 1 2 rfl (Tropic.Op.castRow q5 2)
                                  let q7 := Tropic.Step.one q5
                                  have q8 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q3) fun h => b) (Tropic.fork q5 2 (fun h => Tropic.Op.sub q5 q7 b) fun h => q7) }) 0 q3 15 rfl rfl
                                  have q9 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q3) fun h => b) (Tropic.fork q5 2 (fun h => Tropic.Op.sub q5 q7 b) fun h => q7) }) 1 b 15 rfl rfl
                                  have q10 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 2 _ 15 rfl rfl) b _ q9 q7 _ (@Tropic.spot_intro q5 _ 3 q7 15 rfl rfl) (@Tropic.Op.subRow q5 q7 b)) 2
                                  have q11 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rscale _ _ _ _ q8 _ _ q9 _ _ q6) _ q10
                                  let q13 := 1 / Q 509999970
                                  let q15 := Tropic.Op.inv q5 q13
                                  have q17 := fun (q14 : ¬Tropic.Good q5 true false q15) => @Iff.mp (0 < grain) (¬Tropic.Good q5 true true q13) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q13) gp (@Iff.mp _ _
                                    (@Tropic.Step.inv_good q5 q13 q15 rfl _ _) (@Tropic.Step.sign_cover q5 q15 q14))
                                  have q21 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q3) fun h => b) (Tropic.fork q5 2 (fun h => Tropic.Op.sub q5 q7 b) fun h => q7) }) 2
                                    (Tropic.Op.sub q5 q7 b) 15 rfl rfl
                                  have q22 := @Iff.mp (1 ≤ b) (Tropic.Good q5 true true (Tropic.Op.sub q5 q7 b)) (Tropic.Op.leSub q5 q7 b) nb
                                  have q23 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q21 q22) 2
                                  have q27 := fun (q1 : ¬0 ≤ q3 / grain) => have q19 := (fun (q12 : Tropic.Good q5 true false q3) => have q18 := (Tropic.Step.prod_sign q5 q3 q15 (q3 / grain) (Tropic.Op.divRow q5 q3 q13) false false q12
                                    (Classical.byContradiction q17) :); (q1 q18 :) :); have q20 := (Tropic.Lin.ofGood _ _ true q7 true _ _ q8 (Tropic.Step.sign_cover _ _ q19) :); have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 15 0))) q20 _ q23 :); have q25 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q11) _ q24 :);
                                    (Tropic.Lin.finish q5 ({ base := 15, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q3) fun h => b) (Tropic.fork q5 2 (fun h => Tropic.Op.sub q5 q7 b) fun h => q7) }) true q7 true (Tropic.Pack.spot
                                       (Nat.pow 15 3)) (@Tropic.spot_intro _ _ 3 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 0)) 1) (Tropic.Pack.swap
                                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 15 3)))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) 2))) q25 1
                                       (@Tropic.checked q5 _ _ 15 rfl rfl) (Tropic.Step.pos_one q5) :)
                                  exact Classical.byContradiction q27)
    generalize 2*b/grain=a at y ⊢; (suffices q0 : ∀ (a : ℝ), 0 ≤ a → ∃ n, a ≤ Nat.cast n ∧ Nat.cast n ≤ a + 1 from (by
                                       set_option backward.isDefEq.respectTransparency false in
                                       have q29 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :);
                                         have q27 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 a q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                         ρ.1.2 ≤ ρ.2) _ _ q5 :); have q26 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 ≤ q2 (q7.run i)) => have q22 := (fun (q9 : NSA.Obj.El (fixed ℕ)) (q10 : Reidx q7.stage)
                                         (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q10.stage q9 q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ (fun i => q2 (q7.run (q10.run i)))
                                         (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q7) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ q11
                                         (@Transfer.Prog.models_empty q10.stage) q12 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q9) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ =>
                                         ℝ) (fixed ℝ) _ (hnatCast q9) _ (fun i => Nat.cast (q11 i)) q13 q15 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ =>
                                         ℝ) (fixed ℝ) _ (hnatCast q9) _ (fun i => Nat.cast (q11 i)) (@Transfer.Prog.models_empty q10.stage) q15 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd a 1) _
                                         (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q13 (@Transfer.tr_std _ ℝ _)) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (a + 1) _ (fun i => q2 (q7.run
                                         (q10.run i)) + 1) q18 q19 :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q20 :); (Transfer.tr_and _ _ _ _ q17 q21 :) :); have q23 := (@Transfer.tr_ex q7.stage (fixed ℕ)
                                         (fun i => ℕ) (fun n => a ≤ hnatCast n ∧ hnatCast n ≤ a + 1) (fun i n => q2 (q7.run i) ≤ Nat.cast n ∧ Nat.cast n ≤ q2 (q7.run i) + 1) (@Transfer.tr_std q7.stage Type ℕ) q22 :);
                                         have q25 := (Transfer.finish _ _ q23 (fun (q24 : ShelfModel.Sample) => q0 _ (q8 q24)) :); (Transfer.doneBase q7.stage _ q25 :) :); (Transfer.dischargeProof _ _ _ y _ q6 q26 :) :);
                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q27 :)
                                       exact Transfer.doneClose _ _ q29); clear a y; intro a y)
    exact ⟨_,Nat.le_ceil _,(Nat.ceil_lt_add_one y).le⟩
  have r : Ridge water 509999960 := ⟨by decide,by (set_option backward.isDefEq.respectTransparency false in
                                                   have q2 := @Nat.le_of_ble_eq_true (Nat.succ 509999970) 510000000 rfl
                                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                   have q5 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 509999970) (Q 510000000) (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap q2)
                                                   have q6 := Tropic.Step.cmp_link q4 (Scale.v ledgerD) (Q 510000000) (Tropic.Step.one q4) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q5)
                                                   have q7 := @Nat.le_of_ble_eq_true (Nat.succ 509999900) 509999960 rfl
                                                   have q8 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 509999900) (Q 509999960) (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap q7)
                                                   have q9 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Q 509999960) fun h => Scale.v locTier) }) 1
                                                     (Q 509999960) 5 rfl rfl
                                                   have q10 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Q 509999960) fun h => Scale.v locTier) }) 0
                                                     (Tropic.Step.one q4) 5 rfl rfl
                                                   have q11 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Q 509999900) (Scale.v (QS 509999960)))
                                                   have q12 := Tropic.Mag.weak _ _ _ _ _ _ q9 _ _ q10 (And.right (QS_cmp 509999960)) (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.rightMark _ _ _ _ q11)
                                                   have q13 := Tropic.checked q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Q 509999960) fun h => Scale.v locTier) }) (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
                                                   have q14 := Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q9 q8 q6 _ q12 q13
                                                   have q17 := fun (q1 : ¬locTier ≤ QS 509999960) => have q15 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ (@Tropic.spot_intro q4 _ 2 _ 5 rfl rfl) q1 q6 _ (@Tropic.Mag.weak q4 _ _ _ _ _
                                                     (@Tropic.spot_intro q4 _ 2 _ 5 rfl rfl) _ _ q10 (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_z q4 _ _ _ q1) (@Tropic.Mag.leftMark q4 _ _ _ q11)) (@Tropic.checked q4 _ _ 5 rfl rfl) :);
                                                     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q14 q15) :)
                                                   exact Classical.byContradiction q17),by (set_option backward.isDefEq.respectTransparency false in
                                                                                            let q2 := Q (509999960 + 2)
                                                                                            have q3 := @Nat.le_of_ble_eq_true (Nat.succ 509999990) 510000000 rfl
                                                                                            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                            let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                                            have q6 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509999990) (Q 510000000) (Tropic.Step.one q5)) (@Iff.refl _) (Q_gap q3)
                                                                                            have q7 := Tropic.Step.cmp_link q5 (Scale.v ledgerD) (Q 510000000) (Tropic.Step.one q5) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q6)
                                                                                            have q8 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h =>
                                                                                                                                 Q 509999970) fun h => Tropic.Step.cost q5 (Q 509999970))) (Tropic.fork q5 3 (fun h => Q 509999990)
                                                                                              (Tropic.fork q5 4 (fun h => q2) fun h => Tropic.Step.cost q5 q2)) }) 2 (Tropic.Step.cost q5 (Q 509999970)) 7 rfl rfl
                                                                                            have q9 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q2 (Q 509999970)) (Scale.v water))
                                                                                            have q10 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q9)
                                                                                            have q11 := @Nat.le_of_ble_eq_true (Nat.succ (509999960 + 2)) 509999970 rfl
                                                                                            have q12 := @Iff.mp _ (¬Tropic.Cmp q5 q2 (Q 509999970) (Tropic.Step.one q5)) (@Iff.refl _) (Q_gap q11)
                                                                                            let q13 := Tropic.Step.two q5
                                                                                            have q14 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h =>
                                                                                                                                  Q 509999970) fun h => Tropic.Step.cost q5 (Q 509999970))) (Tropic.fork q5 3 (fun h => Q 509999990)
                                                                                              (Tropic.fork q5 4 (fun h => q2) fun h => Tropic.Step.cost q5 q2)) }) 1 (Q 509999970) 7 rfl rfl
                                                                                            have q15 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q2 (Q 509999970)) (Scale.v water))
                                                                                            have q16 := Tropic.Mag.weak _ _ _ q13 _ _ q14 _ _ q8 (Tropic.Step.cost_lb q5 (Q 509999970)) (Tropic.Step.cmp_z _ _ _ _ q12) q15
                                                                                            have q17 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q8 q10) _ q16
                                                                                            have q18 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 _ 7 rfl rfl))) _ q17
                                                                                            have q19 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h =>
                                                                                                                                  Q 509999970) fun h => Tropic.Step.cost q5 (Q 509999970))) (Tropic.fork q5 3 (fun h => Q 509999990)
                                                                                              (Tropic.fork q5 4 (fun h => q2) fun h => Tropic.Step.cost q5 q2)) }) 0 (Tropic.Step.one q5) 7 rfl rfl
                                                                                            have q20 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h =>
                                                                                                                               Q 509999970) fun h => Tropic.Step.cost q5 (Q 509999970))) (Tropic.fork q5 3 (fun h => Q 509999990)
                                                                                              (Tropic.fork q5 4 (fun h => q2) fun h => Tropic.Step.cost q5 q2)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1))
                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                              (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                              (Nat.pow 7 1))))))) 7 rfl rfl
                                                                                            have q21 := Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ q14 q12 q7 _ q18 q20
                                                                                            have q22 := @Nat.le_of_ble_eq_true (Nat.succ 509999970) 509999990 rfl
                                                                                            have q23 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509999970) (Q 509999990) (Tropic.Step.one q5)) (@Iff.refl _) (Q_gap q22)
                                                                                            have q24 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) _ _ q19 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q23)
                                                                                              (@Tropic.Mag.rightMark q5 _ _ _ q9)
                                                                                            have q25 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h =>
                                                                                                                                  Q 509999970) fun h => Tropic.Step.cost q5 (Q 509999970))) (Tropic.fork q5 3 (fun h => Q 509999990)
                                                                                              (Tropic.fork q5 4 (fun h => q2) fun h => Tropic.Step.cost q5 q2)) }) 3 (Q 509999990) 7 rfl rfl
                                                                                            have q26 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h =>
                                                                                                                               Q 509999970) fun h => Tropic.Step.cost q5 (Q 509999970))) (Tropic.fork q5 3 (fun h => Q 509999990)
                                                                                              (Tropic.fork q5 4 (fun h => q2) fun h => Tropic.Step.cost q5 q2)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3))
                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                              (Nat.pow 7 3))))) 7 rfl rfl
                                                                                            have q27 := Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ q25 q23 q7 _ q24 q26
                                                                                            have q30 := fun (q28 : Tropic.Good q5 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5
                                                                                              (Tropic.Step.zero q5) q2) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q2 true q28)
                                                                                            have q31 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h =>
                                                                                                                                  Q 509999970) fun h => Tropic.Step.cost q5 (Q 509999970))) (Tropic.fork q5 3 (fun h => Q 509999990)
                                                                                              (Tropic.fork q5 4 (fun h => q2) fun h => Tropic.Step.cost q5 q2)) }) 4 q2 7 rfl rfl
                                                                                            have q32 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h =>
                                                                                                                                  Q 509999970) fun h => Tropic.Step.cost q5 (Q 509999970))) (Tropic.fork q5 3 (fun h => Q 509999990)
                                                                                              (Tropic.fork q5 4 (fun h => q2) fun h => Tropic.Step.cost q5 q2)) }) 5 (Tropic.Step.cost q5 q2) 7 rfl rfl
                                                                                            have q33 := Tropic.Mag.weak _ _ _ q13 _ _ q31 _ _ q32 (Tropic.Step.cost_lb q5 q2) q30 q15
                                                                                            have q34 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ q2 _ (@Tropic.spot_intro q5 _ 5 _ 7 rfl rfl) (@Tropic.Mag.leftMark q5 _ q2 _
                                                                                              (Tropic.Mag.leftMark _ _ _ _ q9))) _ q33
                                                                                            have q35 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q19)) _ q34
                                                                                            have q38 := fun (q1 : ¬Scale.Mod water q2) => have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _
                                                                                              (@Tropic.spot_intro q5 _ 4 q2 7 rfl rfl) q1 q7 _ q35 (@Tropic.checked q5 _ _ 7 rfl rfl) :); have q37 := (Tropic.Mag.joinOut _ _ _ _
                                                                                              (Tropic.Mag.joinOut _ _ _ _ q21 q27) q36 :); (Tropic.Mag.finish _ _ q37 :)
                                                                                            exact Classical.byContradiction q38),by 
                                                                                           (set_option backward.isDefEq.respectTransparency false in
                                                                                            have q2 := @Nat.le_of_ble_eq_true (Nat.succ 509999990) 510000000 rfl
                                                                                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                            let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                            let q5 := Tropic.Step.one q4
                                                                                            have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 509999990) (Q 510000000) q5) (@Iff.refl _) (Q_gap q2)
                                                                                            have q7 := Tropic.Step.cmp_link q4 (Scale.v ledgerD) (Q 510000000) q5 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q6)
                                                                                            let q8 := Tropic.Step.cost q4 (Scale.v water)
                                                                                            let q9 := Tropic.Step.cost q4 (Scale.v ledgerD)
                                                                                            have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                            let q11 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q8) fun h => q5)
                                                                                                                               (Tropic.fork q4 2 (fun h => Scale.v water) (Tropic.fork q4 3 (fun h => q9) fun h => Scale.v ledgerD)))
                                                                                                                               (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Q 510000000) fun h => Q 509999990) (Tropic.fork q4 7 (fun h => 2)
                                                                                              (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 2 (Scale.v water)) fun h => Tropic.Op.sub q4 2 (Scale.v ledgerD)))) }
                                                                                            have q12 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q11 1 q5 11 rfl rfl)
                                                                                            have q13 := Tropic.Mag.ofUnit _ _ (Q 509999990) _ (Tropic.Mag.negUnit _ _ _ q12)
                                                                                            have q14 := Tropic.spot_intro q4 q11 4 (Scale.v ledgerD) 11 rfl rfl
                                                                                            have q18 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzPlus q4 q11 _ (@Tropic.Lin.rscale q4 q11 _ _
                                                                                              (@Tropic.spot_intro q4 q11 7 _ 11 rfl rfl) q5 _ (Tropic.spot_intro q4 q11 1 q5 11 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2)) _
                                                                                              (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 9 _ 11 rfl rfl) _ _ q14 _ _ (@Tropic.spot_intro q4 q11 7 _ 11 rfl rfl)
                                                                                              (@Tropic.Op.subRow q4 _ _)))
                                                                                            have q19 := Tropic.spot_intro q4 q11 9 (Tropic.Op.sub q4 2 (Scale.v ledgerD)) 11 rfl rfl
                                                                                            have q20 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v ledgerD))) (Tropic.Op.leSub q4 2 (Scale.v ledgerD)) (Scale.two_le
                                                                                              (QS 510000000))
                                                                                            have q23 := fun (q17 : ¬Tropic.Promo q4 true q5 (Scale.v ledgerD)) => have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                              (Nat.pow 11 4))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q14 q17) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9)))
                                                                                              (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q19 q20) :);
                                                                                              (Tropic.Lin.finish q4 q11 true q5 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q4 q11 1 q5 11 rfl rfl) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                 (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Pack.spot (Nat.pow 11 4)))
                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
                                                                                                 (Tropic.Pack.spot (Nat.pow 11 9))))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q21) 1 (@Tropic.checked q4 q11 _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
                                                                                            have q24 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q23)
                                                                                            let q25 := Tropic.Step.two q4
                                                                                            have q26 := Tropic.spot_intro q4 q11 2 (Scale.v water) 11 rfl rfl
                                                                                            have q28 := Tropic.spot_intro q4 q11 6 (Q 509999990) 11 rfl rfl
                                                                                            have q29 := @Nat.le_of_ble_eq_true (Nat.succ 509999970) 509999990 rfl
                                                                                            have q30 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 509999970) (Q 509999990) q5) (@Iff.refl _) (Q_gap q29)
                                                                                            have q31 := Tropic.Mag.ofUnit _ _ (Q 509999970) _ (Tropic.Mag.negUnit _ _ _ q12)
                                                                                            have q34 := fun (q32 : Tropic.Good q4 false false q8) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q32)
                                                                                            have q38 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                              (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) 11 rfl rfl
                                                                                            have q40 := fun (q27 : Tropic.Cmp q4 q25 q8 q5) => have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q8 11 rfl rfl) _ _
                                                                                              (Tropic.spot_intro q4 q11 1 q5 11 rfl rfl) q27 q34 (Tropic.Mag.twoMark q4 (Q 509999970)) :); have q36 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                                              (Tropic.spot_intro q4 q11 0 q8 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q31 _ q35) (@Tropic.checked q4 q11 _ 11 rfl rfl) :);
                                                                                              have q37 := (Tropic.Mag.weak _ _ _ _ _ _ q28 _ _ (Tropic.spot_intro q4 q11 1 q5 11 rfl rfl) (@And.right _ _ (@QS_cmp _))
                                                                                              (Tropic.Step.cmp_z _ _ _ _ q30) q36 :); have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                              (Tropic.spot_intro q4 q11 1 q5 11 rfl rfl) _ _ q28 q30 q7 _ q37 q38 :); (Tropic.Mag.finish _ _ q39 :)
                                                                                            have q41 := Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q4 q11 0 q8 11 rfl rfl) _ _ q26 (Tropic.Step.cost_ub _ _ q40) q34
                                                                                              (Tropic.Mag.twoMark q4 (Q 509999990))
                                                                                            have q43 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzPlus q4 q11 _ (@Tropic.Lin.rscale q4 q11 _ _
                                                                                              (@Tropic.spot_intro q4 q11 7 _ 11 rfl rfl) q5 _ (Tropic.spot_intro q4 q11 1 q5 11 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2)) _
                                                                                              (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 8 _ 11 rfl rfl) _ _ q26 _ _ (@Tropic.spot_intro q4 q11 7 _ 11 rfl rfl)
                                                                                              (@Tropic.Op.subRow q4 _ _)))
                                                                                            have q44 := Tropic.spot_intro q4 q11 8 (Tropic.Op.sub q4 2 (Scale.v water)) 11 rfl rfl
                                                                                            have q45 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v water))) (Tropic.Op.leSub q4 2 (Scale.v water)) (Scale.two_le
                                                                                              (QS 509999990))
                                                                                            have q48 := fun (q42 : ¬Tropic.Promo q4 true q5 (Scale.v water)) => have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                              (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q26 q42) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8)))
                                                                                              (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q44 q45) :);
                                                                                              (Tropic.Lin.finish q4 q11 true q5 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q4 q11 1 q5 11 rfl rfl) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                 (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 2)))
                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap
                                                                                                 (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q46) 1 (@Tropic.checked q4 q11 _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
                                                                                            have q49 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q48)
                                                                                            have q50 := Tropic.Mag.weak _ _ _ _ _ _ q26 _ _ (Tropic.spot_intro q4 q11 1 q5 11 rfl rfl) (@And.left _ _ (@QS_cmp _))
                                                                                              (Tropic.Step.cmp_link _ q25 _ _ q49 q7) (Tropic.Mag.rootMark q4 (Q 509999990))
                                                                                            have q51 := Tropic.Mag.plus _ _ _ _ q13 _ (Tropic.Mag.plus _ _ _ _ q41 _ q50)
                                                                                            have q52 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q8 11 rfl rfl) _ q51 (@Tropic.checked q4 q11 _ 11 rfl rfl)
                                                                                            have q55 := Tropic.spot_intro q4 q11 5 (Q 510000000) 11 rfl rfl
                                                                                            have q58 := fun (q56 : Tropic.Good q4 false false q9) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q56)
                                                                                            have q63 := fun (q54 : Tropic.Cmp q4 q25 q9 q5) => have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 3 q9 11 rfl rfl) _ _
                                                                                              (Tropic.spot_intro q4 q11 1 q5 11 rfl rfl) q54 q58 (Tropic.Mag.twoMark q4 (Q 509999990)) :); have q60 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                                              (Tropic.spot_intro q4 q11 3 q9 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q13 _ q59) (@Tropic.checked q4 q11 _ 11 rfl rfl) :);
                                                                                              have q61 := (Tropic.Mag.weak _ _ _ _ _ _ q55 _ _ (Tropic.spot_intro q4 q11 1 q5 11 rfl rfl) (@And.right _ _ (@QS_cmp _))
                                                                                              (Tropic.Step.cmp_z _ _ _ _ q6) q60 :); have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 q5 11 rfl rfl) _ _ q55 q6 q7 _ q61
                                                                                              (@Tropic.checked q4 q11 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q62 :)
                                                                                            have q64 := Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q4 q11 3 q9 11 rfl rfl) _ _ q14 (Tropic.Step.cost_ub _ _ q63) q58
                                                                                              (Tropic.Mag.twoMark q4 (Q 509999990))
                                                                                            have q68 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                              (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) 11 rfl rfl
                                                                                            have q70 := fun (q1 : ¬water < ledgerD) => have q16 := (fun (q15 : ¬Tropic.Cmp q4 (Scale.v water) (Scale.v ledgerD) q5) => q1 (@Iff.mpr _ _
                                                                                              (@Iff.refl _) q15) :); have q53 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ (Tropic.spot_intro q4 q11 1 q5 11 rfl rfl) (Classical.byContradiction q16)
                                                                                              (Tropic.Step.cmp_link _ q25 _ _ q24 q7) q52 :); have q65 := (Tropic.Mag.plus _ _ _ _ q13 _ (Tropic.Mag.plus _ _ _ _ q53 _ q64) :);
                                                                                              have q66 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl) _ q65 (@Tropic.checked q4 q11 _ 11 rfl rfl) :);
                                                                                              have q67 := (Tropic.Mag.weak _ _ _ _ _ _ q55 _ _ (Tropic.spot_intro q4 q11 1 q5 11 rfl rfl) (And.right (QS_cmp 510000000))
                                                                                              (Tropic.Step.cmp_z _ _ _ _ q6) q66 :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                              (Tropic.spot_intro q4 q11 1 q5 11 rfl rfl) _ _ q55 q6 q7 _ q67 q68 :); (Tropic.Mag.finish _ _ q69 :)
                                                                                            exact Classical.byContradiction q70)⟩
  obtain ⟨g,gn,ga,gh,w⟩ := arch h flat r n (-b) grain (by (set_option backward.isDefEq.respectTransparency false in
                                                           let q2 : (Hy ℝ) := hnatCast n
                                                           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                           let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                           let q5 := Q 509999970
                                                           let q6 := Tropic.Op.inv q4 q5
                                                           let q7 := Tropic.Step.one q4
                                                           let q8 := 1 / q5
                                                           have q9 := Tropic.Op.scaleMul _ _ _ q8 _ _ (Tropic.Op.divRow q4 q7 q5) (Tropic.Op.oneRow q4)
                                                           let q10 := Tropic.Op.inv q4 q8
                                                           have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                           let q12 := 2 * b
                                                           let q13 : (Tropic.Basis q4) := { base := 21, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => q6) fun h => q7))
                                                                                              (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q2) fun h => b) (Tropic.fork q4 5 (fun h => q5) fun h => q10))) (Tropic.fork q4 9 (Tropic.fork q4 7
                                                             (fun h => q12) (Tropic.fork q4 8 (fun h => q12 / grain) fun h => Tropic.Step.cost q4 q5)) (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => Q 510000000) fun h =>
                                                             Tropic.Op.sub q4 q7 b) (Tropic.fork q4 12 (fun h => 2 * b / grain + 1) fun h => Tropic.Op.sub q4 q2 (2 * b / grain + 1)))) }
                                                           have q14 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q13 0 q8 21 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 q6 21 rfl rfl) _ _ q9
                                                           let q16 := Tropic.Step.two q4
                                                           have q17 := @Nat.le_of_ble_eq_true (Nat.succ 509999970) 510000000 rfl
                                                           have q18 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Q 510000000) q7) (@Iff.refl _) (Q_gap q17)
                                                           have q19 := Tropic.Step.cmp_link q4 (Scale.v ledgerD) (Q 510000000) q7 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q18)
                                                           have q22 := Tropic.spot_intro q4 q13 11 (Tropic.Op.sub q4 q7 b) 21 rfl rfl
                                                           have q23 := @Iff.mp (1 ≤ b) (Tropic.Good q4 true true (Tropic.Op.sub q4 q7 b)) (Tropic.Op.leSub q4 q7 b) nb
                                                           have q27 := fun (q20 : ¬Tropic.Promo q4 true q7 b) => have q21 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q13 4 b 21 rfl rfl) q20 :);
                                                             have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))) q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11)))
                                                             (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q22 q23) :); have q25 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q13 _ q7 _ (@Tropic.Lin.radd q4 q13 _ _
                                                             (@Tropic.spot_intro q4 q13 11 _ 21 rfl rfl) b _ (Tropic.spot_intro q4 q13 4 b 21 rfl rfl) q7 _ (Tropic.spot_intro q4 q13 2 q7 21 rfl rfl) (@Tropic.Op.subRow q4 q7 b))) _ q24 :);
                                                             (Tropic.Lin.finish q4 q13 true q7 true (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q4 q13 2 q7 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))))) q25 0 (@Tropic.checked q4 q13 _ 21 rfl rfl) (Tropic.Step.pos_one q4) :)
                                                           have q28 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q27)
                                                           have q29 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 4 b 21 rfl rfl) _ _ (Tropic.spot_intro q4 q13 2 q7 21 rfl rfl) mb (Tropic.Step.cmp_link _ q16 _ _ q28 q19)
                                                             (@Tropic.Mag.leftMark q4 _ _ q5 (@Tropic.Mag.rootMark q4 _))
                                                           let q31 := Tropic.Step.zero q4
                                                           have q35 := fun (q30 : Tropic.Good q4 false false q5) => have q32 := (Iff.mpr (Tropic.Step.inv_good q4 q5 q6 rfl false false) q30 :); have q33 := (Iff.mp
                                                             (Tropic.Step.inv_good q4 q5 q6 rfl true true) (Tropic.Step.of_zero _ _ true q32) :);
                                                             (@Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 q31 q5) (@And.left _ _ (@Q_large _)) q33 :)
                                                           have q36 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q4 q13 5 q5 21 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 q6 21 rfl rfl) rfl q35
                                                           let q37 := Tropic.Mag.join q4 (Scale.v ledgerD) q5
                                                           have q38 := Tropic.Mag.plus _ _ _ _ q29 _ (Tropic.Mag.ofUnit _ _ q37 _ q36)
                                                           have q43 := fun (q39 : Tropic.Good q4 false false q8) => have q40 := (Iff.mpr (Tropic.Step.inv_good q4 q8 q10 rfl false false) q39 :); have q41 := (Iff.mp
                                                             (Tropic.Step.inv_good q4 q8 q10 rfl true true) (Tropic.Step.of_zero _ _ true q40) :); (@Iff.mp (0 < grain) (¬Tropic.Good q4 true true q8) (Tropic.Op.ltNot q4 q31 q8) gp q41 :)
                                                           have q44 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q4 q13 0 q8 21 rfl rfl) _ _ (Tropic.spot_intro q4 q13 6 q10 21 rfl rfl) rfl q43
                                                           have q45 := Tropic.Mag.ofUnit _ _ q37 _ (Tropic.Mag.negUnit _ _ _ q44)
                                                           have q46 := Tropic.spot_intro q4 q13 8 (q12 / grain) 21 rfl rfl
                                                           have q48 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzPlus q4 q13 _ (@Tropic.Lin.radd q4 q13 _ _ q46 q7 _ (Tropic.spot_intro q4 q13 2 q7 21 rfl rfl) _ _
                                                             (@Tropic.spot_intro q4 q13 12 _ 21 rfl rfl) rfl) _ (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 13 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 12 _ 21 rfl rfl) q2 _
                                                             (Tropic.spot_intro q4 q13 3 q2 21 rfl rfl) (@Tropic.Op.subRow q4 q2 _)))
                                                           have q54 := Tropic.spot_intro q4 q13 13 (Tropic.Op.sub q4 q2 (2 * b / grain + 1)) 21 rfl rfl
                                                           have q55 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q2 (2 * b / grain + 1))) (@Tropic.Op.leSub q4 q2 _) nr
                                                           have q67 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q4 q37)
                                                           have q68 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q13 9 _ 21 rfl rfl) q67
                                                           have q69 := Tropic.Mag.plus _ _ _ _ q68 _ (@Tropic.Mag.weak q4 q13 q37 q16 q5 _ (Tropic.spot_intro q4 q13 5 q5 21 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 9 _ 21 rfl rfl)
                                                             (@Tropic.Step.cost_lb q4 q5) q35 (@Tropic.Mag.twoMark q4 q37))
                                                           have q72 := Tropic.Op.scaleMul q4 2 b q12 1 2 rfl (Tropic.Op.castRow q4 2)
                                                           have q73 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q13 7 q12 21 rfl rfl) _ _ (Tropic.spot_intro q4 q13 4 b 21 rfl rfl) _ _ q72
                                                           have q74 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzNeg _ _ _ q73)
                                                           have q80 := fun (q78 : ¬Tropic.Good q4 true false q10) => @Iff.mp (0 < grain) (¬Tropic.Good q4 true true q8) (Tropic.Op.ltNot q4 q31 q8) gp (@Iff.mp _ _
                                                             (Tropic.Step.inv_good q4 q8 q10 rfl true true) (@Tropic.Step.sign_cover q4 q10 q78))
                                                           have q93 := fun (q91 : Tropic.Good q4 false false q6) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 q31 q5) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _
                                                             (Tropic.Step.inv_good q4 q5 q6 rfl true true) (@Tropic.Step.of_zero q4 q6 _ q91))
                                                           have q98 := Tropic.spot_intro q4 q13 10 (Q 510000000) 21 rfl rfl
                                                           have q99 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q37)
                                                           have q100 := Tropic.Mag.weak _ _ _ _ _ _ q98 _ _ (Tropic.spot_intro q4 q13 2 q7 21 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q18) q99
                                                           have q101 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q13 2 q7 21 rfl rfl) _ _ q98 q18 q19 _ q100 (@Tropic.checked q4 q13 _ 21 rfl rfl)
                                                           have q108 := fun (q106 : Tropic.Good q4 true true q6) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 q31 q5) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _
                                                             (Tropic.Step.inv_good q4 q5 q6 rfl true true) q106)
                                                           have q110 := fun (q1 : ¬Scale.Mod ledgerD q2) => have q51 := (fun (q49 : Tropic.Cmp q4 q16 q2 q7) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q4 q13 _ _ q7 _
                                                             (Tropic.spot_intro q4 q13 2 q7 21 rfl rfl) q2 _ (Tropic.spot_intro q4 q13 3 q2 21 rfl rfl) q1 q19 _ (@Tropic.Mag.weak q4 q13 _ q16 q2 _
                                                             (Tropic.spot_intro q4 q13 3 q2 21 rfl rfl) q7 _ (Tropic.spot_intro q4 q13 2 q7 21 rfl rfl) q49 (@Tropic.Step.cmp_z q4 _ q2 q7 q1) (@Tropic.Mag.twoMark q4 _))
                                                             (@Tropic.checked q4 q13 _ 21 rfl rfl)) :); have q52 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q13 2 q7 21 rfl rfl) q51 :);
                                                             have q53 := (Tropic.Lin.plus _ _ _ _ _ q48 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))) q52 :); have q60 := (fun (q57 : Tropic.Good q4 true true q2) =>
                                                             have q58 := (Tropic.Step.sign_zero q4 q2 (trop_hnatCast n) q57 :); (Tropic.Step.cmp_z q4 (Scale.v ledgerD) q2 q7 q1 q58 :) :); have q62 := (fun (q47 : ¬Tropic.Promo q4 true q2
                                                             (q12 / grain)) => have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q46 q47) (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 21 13))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q54 q55) :); (Tropic.Lin.finish q4 q13 true q2 true (Tropic.Pack.spot (Nat.pow 21 3))
                                                             (Tropic.spot_intro q4 q13 3 q2 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8))
                                                             (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.Pack.spot
                                                             (Nat.pow 21 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))))) (Tropic.Lin.plus _ _ _ _ _ q53 _ q56) 0 (@Tropic.checked q4 q13 _ 21 rfl rfl) q60 :) :);
                                                             have q63 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q62) :); have q64 := (Tropic.Step.cmp_link _ q16 _ _ q63 (Tropic.Step.cmp_z q4
                                                             (Scale.v ledgerD) q2 q7 q1) :); have q65 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q13 7 q12 21 rfl rfl) _ _ (Tropic.spot_intro q4 q13 6 q10 21 rfl rfl) _ _ q46
                                                             (Tropic.Op.divRow q4 q12 q8) q64 :); have q66 := (Tropic.Mag.plus _ _ _ _ q45 _ (Tropic.Mag.ofUnit _ _ q37 _ q65) :); have q70 := (Tropic.Mag.weak _ _ _ q16 _ _
                                                             (Tropic.spot_intro q4 q13 3 q2 21 rfl rfl) _ _ q46 q63 (Tropic.Step.cmp_z q4 (Scale.v ledgerD) q2 q7 q1) (Tropic.Mag.twoMark q4 q37) :); have q83 := (fun
                                                             (q77 : Tropic.Good q4 true true q12) => have q81 := (Tropic.Step.prod_sign q4 q12 q10 (q12 / grain) (Tropic.Op.divRow q4 q12 q8) true false q77 (Classical.byContradiction q80) :);
                                                             (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q62) q81 :) :); have q85 := (fun (q71 : ¬Tropic.Cmp q4 q16 q12 b) => have q75 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                             (Tropic.spot_intro q4 q13 4 b 21 rfl rfl) q71 :); have q76 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))) q75 2 :);
                                                             (Tropic.Lin.finish q4 q13 true q12 true (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.spot_intro q4 q13 7 q12 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 4)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 21 4))) 2)) (Tropic.Lin.plus _ _ _ _ _ q74 _ q76) 0 (@Tropic.checked q4 q13 _ 21 rfl rfl) q83 :) :); have q89 := (fun
                                                             (q86 : Tropic.Good q4 false false q12) => have q87 := (Tropic.Step.prod_left q4 q12 q10 (q12 / grain) (Tropic.Op.divRow q4 q12 q8) q86 :); (Tropic.Step.cmp_link _ q16 _ _ q63
                                                             (Tropic.Step.cmp_z q4 (Scale.v ledgerD) q2 q7 q1) q87 :) :); have q90 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 7 q12 21 rfl rfl) _ _
                                                             (Tropic.spot_intro q4 q13 4 b 21 rfl rfl) (Classical.byContradiction q85) q89 (Tropic.Mag.twoMark q4 q37) :); have q103 := (fun (q15 : Tropic.Cmp q4 q16 q6 q8) =>
                                                             have q94 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 1 q6 21 rfl rfl) _ _ (Tropic.spot_intro q4 q13 0 q8 21 rfl rfl) q15 q93 (Tropic.Mag.twoMark q4 q37) :);
                                                             have q95 := (Tropic.Mag.plus _ _ _ _ q70 _ (Tropic.Mag.plus _ _ _ _ q90 _ q94) :); have q96 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q38 _ q66) _
                                                             (Tropic.Mag.plus _ _ _ _ q69 _ q95) :); have q97 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q13 2 q7 21 rfl rfl) _ _
                                                             (Tropic.spot_intro q4 q13 3 q2 21 rfl rfl) q1 q19 _ q96 (@Tropic.checked q4 q13 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q97 q101) :) :);
                                                             have q104 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q13 0 q8 21 rfl rfl) q103 :); have q105 := (Tropic.Lin.plus _ _ _ _ _
                                                             (Tropic.Lin.ofZero _ _ true q6 _ q14) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) q104 :);
                                                             (Tropic.Lin.finish q4 q13 true q6 true (Tropic.Pack.spot (Nat.pow 21 1)) (@Tropic.spot_intro _ _ 1 _ 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                                (Tropic.Pack.spot (Nat.pow 21 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 1)) 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) q105 0
                                                                (@Tropic.checked q4 q13 _ 21 rfl rfl) q108 :)
                                                           exact Classical.byContradiction q110)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                       have q2 := @Nat.le_of_ble_eq_true (Nat.succ 509999970) 510000000 rfl
                                                                                                       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                       let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                                       let q5 := Tropic.Step.one q4
                                                                                                       have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 509999970) (Q 510000000) q5) (@Iff.refl _) (Q_gap q2)
                                                                                                       have q7 := Tropic.Step.cmp_link q4 (Scale.v ledgerD) (Q 510000000) q5 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q6)
                                                                                                       have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => -b) (Tropic.fork q4 2
                                                                                                         (fun h => b) fun h => Tropic.Step.zero q4) }) 1 (-b) 7 rfl rfl
                                                                                                       have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => -b) (Tropic.fork q4 2
                                                                                                         (fun h => b) fun h => Tropic.Step.zero q4) }) 2 b 7 rfl rfl
                                                                                                       have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => -b) (Tropic.fork q4 2
                                                                                                         (fun h => b) fun h => Tropic.Step.zero q4) }) 3 (Tropic.Step.zero q4) 7 rfl rfl
                                                                                                       have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.negRow q4 b)
                                                                                                       have q13 := Tropic.Lin.ofZero _ _ false (-b) _ (Tropic.Lin.rzNeg _ _ _ q12)
                                                                                                       have q14 := Tropic.Lin.ofGood _ _ false (-b) true _ _ q11 rfl
                                                                                                       have q20 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => -b) (Tropic.fork q4 2
                                                                                                         (fun h => b) fun h => Tropic.Step.zero q4) }) 0 q5 7 rfl rfl
                                                                                                       have q23 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => -b) (Tropic.fork q4 2
                                                                                                         (fun h => b) fun h => Tropic.Step.zero q4) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap
                                                                                                         (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
                                                                                                         (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                         (Nat.pow 7 1)))))) 7 rfl rfl
                                                                                                       have q25 := fun (q1 : ¬Scale.Mod ledgerD (-b)) => have q16 := (Tropic.Step.cmp_z q4 (Scale.v ledgerD) (-b) q5 q1 :); have q18 := (fun
                                                                                                         (q8 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) (-b) b) => have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                         (Nat.pow 7 3))) q14 (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q10 q8) :);
                                                                                                         (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q4 _ 1 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q13 _ q15) 0
                                                                                                         (@Tropic.checked q4 _ _ 7 rfl rfl) q16 :) :); have q19 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q18) q16 :);
                                                                                                         have q21 := (Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q20 mb q19 (Tropic.Mag.rootMark q4 (Scale.v ledgerD)) :);
                                                                                                         have q22 := (Tropic.Mag.plus _ _ _ _ q21 _ (@Tropic.Mag.weak q4 _ _ _ _ _ q9 b _ q10 (Classical.byContradiction q18) q16
                                                                                                         (@Tropic.Mag.twoMark q4 _)) :); have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _ q20 _ _ q9 q1 q7 _ q22 q23 :);
                                                                                                         (Tropic.Mag.finish _ _ q24 :)
                                                                                                       exact Classical.byContradiction q25)) (by 
                                                                              (set_option backward.isDefEq.respectTransparency false in
                                                                               have q2 := @Nat.le_of_ble_eq_true (Nat.succ 509999990) 510000000 rfl
                                                                               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                               let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                               have q5 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 509999990) (Q 510000000) (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap q2)
                                                                               have q6 := Tropic.Step.cmp_link q4 (Scale.v ledgerD) (Q 510000000) (Tropic.Step.one q4) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q5)
                                                                               let q7 := Q 509999970
                                                                               let q8 := 1 / q7
                                                                               have q9 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q8) (Tropic.fork q4 2 (fun h =>
                                                                                 q7) fun h => Tropic.Op.inv q4 q7) }) 0 (Tropic.Step.one q4) 11 rfl rfl
                                                                               have q10 := Tropic.Mag.ofUnit _ _ (Scale.v water) _ (Tropic.Mag.ofOne _ _ _ q9)
                                                                               let q12 := Tropic.Step.zero q4
                                                                               have q13 := Tropic.Step.inv_good q4 q7 (Tropic.Op.inv q4 q7) rfl true true
                                                                               have q16 := fun (q11 : Tropic.Good q4 false false q7) => have q14 := (Iff.mpr (@Tropic.Step.inv_good q4 q7 _ rfl _ _) q11 :);
                                                                                 (@Iff.mp (0 < q7) (¬Tropic.Good q4 true true q7) (Tropic.Op.ltNot q4 q12 q7) (@And.left _ _ (@Q_large _)) (Iff.mp q13 (Tropic.Step.of_zero _ _ true q14)) :)
                                                                               have q17 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q8) (Tropic.fork q4 2 (fun h =>
                                                                                 q7) fun h => Tropic.Op.inv q4 q7) }) 2 q7 11 rfl rfl
                                                                               have q18 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q8) (Tropic.fork q4 2 (fun h =>
                                                                                 q7) fun h => Tropic.Op.inv q4 q7) }) 3 (Tropic.Op.inv q4 q7) 11 rfl rfl
                                                                               have q19 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Op.inv q4 q7)
                                                                               have q20 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofInv _ _ _ _ q17 _ _ q18 q19 q16)
                                                                               have q21 := Tropic.Mag.times q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q8) (Tropic.fork q4 2 (fun h =>
                                                                                 q7) fun h => Tropic.Op.inv q4 q7) }) (Scale.v water) (Tropic.Pack.spot (Nat.pow 11 0)) q10 2
                                                                               have q22 := Tropic.Mag.ofUnit _ _ (Scale.v water) _ q20
                                                                               have q23 := Tropic.Mag.strong _ _ (Scale.v water) _ _ _ q9 _ _ q17 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q6
                                                                               have q25 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q4 _ q8 _ (@Tropic.spot_intro q4 _ 1 q8 11 rfl rfl) _ _ q18 1 1 (@Tropic.Op.scaleMul q4 _ _ q8 1 1
                                                                                 (@Tropic.Op.divRow q4 _ q7) (@Tropic.Op.oneRow q4)))
                                                                               have q28 := fun (q24 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q8 (Tropic.Op.inv q4 q7)) => have q26 := (Tropic.Lin.plus q4
                                                                                 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q8) (Tropic.fork q4 2 (fun h => q7) fun h =>
                                                                                 Tropic.Op.inv q4 q7) }) true q8 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 1) (Tropic.Pack.swap
                                                                                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 3)) 1)))) (Tropic.Lin.ofZero _ _ true q8 _ q25) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))
                                                                                 (Tropic.Lin.ofSmall _ _ true _ true _ _ q18 q24) :);
                                                                                 (Tropic.Lin.finish q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q8) (Tropic.fork q4 2 (fun h => q7)
                                                                                    fun h => Tropic.Op.inv q4 q7) }) true q8 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q4 _ 1 q8 11 rfl rfl) (Tropic.Pack.plus
                                                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                    (Nat.pow 11 3)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) q26 0 (@Tropic.checked q4 _ _ 11 rfl rfl) (@Iff.mp _ _
                                                                                 (@Tropic.Op.ltNot q4 q12 q8) gp) :)
                                                                               have q30 := Tropic.Step.inv_good q4 q8 (Tropic.Op.inv q4 q8) rfl true true
                                                                               have q33 := fun (q29 : Tropic.Good q4 false false q8) => have q31 := (Iff.mpr (@Tropic.Step.inv_good q4 q8 _ rfl _ _) q29 :);
                                                                                 (@Iff.mp (0 < grain) (¬Tropic.Good q4 true true q8) (Tropic.Op.ltNot q4 q12 q8) gp (Iff.mp q30 (Tropic.Step.of_zero _ _ true q31)) :)
                                                                               have q34 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 1 q8 11 rfl rfl) _ _ q18 (Classical.byContradiction q28) q33 (Tropic.Mag.twoMark q4
                                                                                 (Scale.v water))
                                                                               have q35 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q21 _ q22) _ (Tropic.Mag.plus _ _ _ _ q23 _ q34)
                                                                               have q36 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q8) (Tropic.fork q4 2 (fun h =>
                                                                                 q7) fun h => Tropic.Op.inv q4 q7) }) 1 q8 11 rfl rfl
                                                                               have q37 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q8) (Tropic.fork q4 2 (fun h => q7)
                                                                                 fun h => Tropic.Op.inv q4 q7) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))
                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                 (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                 (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl
                                                                               have q39 := fun (q1 : ¬Scale.Mod water grain) => have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q36 q1 q6 _ q35 q37 :); (Tropic.Mag.finish _ _ q38 :)
                                                                               exact Classical.byContradiction q39)) gp (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                                             let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                                                                             let q6 := Tropic.Step.one q5
                                                                                                                             let q7 := Q 509999970
                                                                                                                             let q8 := 1 / q7
                                                                                                                             let q11 := Tropic.Step.zero q5
                                                                                                                             have q12 := Tropic.Step.inv_good q5 q8 (Tropic.Op.inv q5 q8) rfl true true
                                                                                                                             have q15 := fun (q10 : Tropic.Good q5 false false q8) => have q13 := (Iff.mpr
                                                                                                                               (@Tropic.Step.inv_good q5 q8 _ rfl _ _) q10 :);
                                                                                                                               (@Iff.mp (0 < grain) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 q11 q8) gp (Iff.mp q12
                                                                                                                               (Tropic.Step.of_zero _ _ true q13)) :)
                                                                                                                             let q16 := Tropic.Mag.join q5 (Scale.v water) q7
                                                                                                                             let q17 := Tropic.Op.inv q5 q7
                                                                                                                             have q18 := Tropic.spot_intro q5
                                                                                                                               ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => q6) fun h =>
                                                                                                                                    q7)) (Tropic.fork q5 3 (fun h => q17) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q7) fun h =>
                                                                                                                               Q 509999990)) }) 1 q6 11 rfl rfl
                                                                                                                             have q19 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q18)
                                                                                                                             have q24 := fun (q20 : Tropic.Good q5 false false q7) => have q21 := (Iff.mpr
                                                                                                                               (Tropic.Step.inv_good q5 q7 q17 rfl false false) q20 :); have q22 := (Iff.mp
                                                                                                                               (Tropic.Step.inv_good q5 q7 q17 rfl true true) (Tropic.Step.of_zero _ _ true q21) :);
                                                                                                                               (@Iff.mp (0 < q7) (¬Tropic.Good q5 true true q7) (Tropic.Op.ltNot q5 q11 q7) (@And.left _ _ (@Q_large _)) q22 :)
                                                                                                                             have q25 := Tropic.spot_intro q5
                                                                                                                               ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => q6) fun h =>
                                                                                                                                    q7)) (Tropic.fork q5 3 (fun h => q17) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q7) fun h =>
                                                                                                                               Q 509999990)) }) 2 q7 11 rfl rfl
                                                                                                                             have q26 := Tropic.spot_intro q5
                                                                                                                               ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => q6) fun h =>
                                                                                                                                    q7)) (Tropic.fork q5 3 (fun h => q17) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q7) fun h =>
                                                                                                                               Q 509999990)) }) 3 q17 11 rfl rfl
                                                                                                                             have q27 := Tropic.Mag.ofInv _ _ _ _ q25 _ _ q26 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q17) q24
                                                                                                                             have q28 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q19) _ (Tropic.Mag.ofUnit _ _ q16 _ q27)
                                                                                                                             have q30 := Tropic.Lin.ofZero _ _ true q17 _ (@Tropic.Lin.rscale q5 _ q8 _
                                                                                                                               (@Tropic.spot_intro q5 _ 0 q8 11 rfl rfl) q17 _ q26 1 1 (@Tropic.Op.scaleMul q5 q6 q17 q8 1 1
                                                                                                                               (@Tropic.Op.divRow q5 q6 q7) (@Tropic.Op.oneRow q5)))
                                                                                                                             have q31 := Tropic.spot_intro q5
                                                                                                                               ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => q6) fun h =>
                                                                                                                                    q7)) (Tropic.fork q5 3 (fun h => q17) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q7) fun h =>
                                                                                                                               Q 509999990)) }) 0 q8 11 rfl rfl
                                                                                                                             have q35 := fun (q33 : Tropic.Good q5 true true q17) => @Iff.mp (0 < q7) (¬Tropic.Good q5 true true q7)
                                                                                                                               (Tropic.Op.ltNot q5 q11 q7) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _
                                                                                                                               (Tropic.Step.inv_good q5 q7 q17 rfl true true) q33)
                                                                                                                             have q37 := fun (q29 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q17 q8) => have q32 := (Tropic.Lin.plus _ _ _ _ _ q30
                                                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q31 q29) :);
                                                                                                                               (Tropic.Lin.finish q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => q6) fun h => q7)) (Tropic.fork q5 3
                                                                                                                                  (fun h => q17) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q7) fun h => Q 509999990)) }) true q17 true
                                                                                                                                  (Tropic.Pack.spot (Nat.pow 11 3)) q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                                                  (Nat.pow 11 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 3)) 1)))
                                                                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) q32 0 (@Tropic.checked q5 _ _ 11 rfl rfl) q35 :)
                                                                                                                             have q40 := fun (q38 : Tropic.Good q5 false false q17) => @Iff.mp (0 < q7) (¬Tropic.Good q5 true true q7)
                                                                                                                               (Tropic.Op.ltNot q5 q11 q7) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _
                                                                                                                               (Tropic.Step.inv_good q5 q7 q17 rfl true true) (@Tropic.Step.of_zero q5 q17 _ q38))
                                                                                                                             have q41 := Tropic.Mag.weak _ _ _ _ _ _ q26 _ _ (@Tropic.spot_intro q5 _ 0 q8 11 rfl rfl)
                                                                                                                               (Classical.byContradiction q37) q40 (Tropic.Mag.twoMark q5 q16)
                                                                                                                             have q42 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ q16 _ q7 _ q25 _ _
                                                                                                                               (@Tropic.spot_intro q5 _ 4 _ 11 rfl rfl) (@Tropic.Step.cost_lb q5 q7) q24 (@Tropic.Mag.twoMark q5 q16)) _ q41
                                                                                                                             have q43 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ q16 q7 _ (@Tropic.spot_intro q5 _ 4 _ 11 rfl rfl)
                                                                                                                               (@Tropic.Mag.rightMark q5 q16 _ q7 (@Tropic.Mag.rootMark q5 q16))) _ q42
                                                                                                                             have q44 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => q6) fun h => q7)) (Tropic.fork q5 3
                                                                                                                               (fun h => q17) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q7) fun h => Q 509999990)) }) (Tropic.Pack.plus
                                                                                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))
                                                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.plus
                                                                                                                               (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                               (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4))
                                                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))))) 11 rfl rfl
                                                                                                                             have q46 := @Nat.le_of_ble_eq_true (Nat.succ 509999990) 510000000 rfl
                                                                                                                             have q47 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509999990) (Q 510000000) q6) (@Iff.refl _) (Q_gap q46)
                                                                                                                             have q48 := Tropic.Step.cmp_link q5 (Scale.v ledgerD) (Q 510000000) q6 (@And.right _ _ (@QS_cmp _))
                                                                                                                               (Tropic.Step.cmp_z _ _ _ _ q47)
                                                                                                                             have q49 := @Nat.le_of_ble_eq_true (Nat.succ 509999970) 509999990 rfl
                                                                                                                             have q50 := @Iff.mp _ (¬Tropic.Cmp q5 q7 (Q 509999990) q6) (@Iff.refl _) (Q_gap q49)
                                                                                                                             have q51 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q16)
                                                                                                                             have q52 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 5 _ 11 rfl rfl) _ _ q18 (@And.right _ _
                                                                                                                               (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q50) q51
                                                                                                                             have q53 := Tropic.spot_intro q5
                                                                                                                               ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => q6) fun h =>
                                                                                                                                    q7)) (Tropic.fork q5 3 (fun h => q17) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q7) fun h =>
                                                                                                                               Q 509999990)) }) 5 (Q 509999990) 11 rfl rfl
                                                                                                                             have q54 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => q6) fun h => q7)) (Tropic.fork q5 3
                                                                                                                               (fun h => q17) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q7) fun h => Q 509999990)) }) (Tropic.Pack.plus
                                                                                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))
                                                                                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                               (Nat.pow 11 5))))) 11 rfl rfl
                                                                                                                             have q55 := Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ q53 q50 q48 _ q52 q54
                                                                                                                             have q57 := fun (q1 : ¬¬Scale.Tiny water grain) => have q3 := (fun (q2 : ¬¬Grow (Scale.v water) 1 grain) => q1
                                                                                                                               (@Iff.mpr _ _ (@Iff.refl _) q2) :); have q9 := (@Iff.mp _ (¬Tropic.Cmp q5 (Scale.v water) q6 q8) (Iff.refl (¬Grow
                                                                                                                               (Scale.v water) 1 grain)) (Classical.byContradiction q3) :);
                                                                                                                               have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q18 q9 q15 _ (Tropic.Mag.plus _ _ _ _ q28 _ q43) q44 :);
                                                                                                                               (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q45 q55) :)
                                                                                                                             exact Classical.byContradiction q57))
  let p := X ∅ Classical.ofNonempty
  have hp x : X ∅ x = p := h.reads ∅ x _ (by (suffices q0 : ∀ (capture capture_1 capture_2 : ℕ) {A : Type} (x capture_3 : (Fin capture × Fin capture_1) × Fin capture_2 → A → Bool) (r : (Fin capture × Fin capture_1) × Fin capture_2)
                                                (i : A), Membership.mem (γ := Finset A) ∅ i → x r i = capture_3 r i from (by
                                                 set_option backward.isDefEq.respectTransparency false in
                                                 let q10 := GermKit.U.standard Type
                                                 have q47 := @tape_nonempty A Reed
                                                 have q124 := fun (q1 : ShelfModel.Stage) => have q122 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 chunks q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                   (fixed ℕ) _ chunks _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                                                   Type) q10 _ Current.Piece _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q12 :); have q120 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 height q4) =>
                                                   have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                   Fin ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Depth _ (fun i => Fin (q4 i)) q13 q15 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                   ρ.1.2 × ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Row _ (fun i => Fin (q2 i) × Fin (q4 i)) (@Transfer.Prog.models_empty q1) q17 :); have q118 := (fun
                                                   (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 extent q6) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ extent _ q6 (@Transfer.Prog.models_empty q1) q7 :);
                                                   have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Sheet _ (fun i => Fin (q6 i)) q18 q20 :);
                                                   have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Reed _ (fun i => (Fin (q2 i) × Fin (q4 i)) × Fin
                                                   (q6 i)) (@Transfer.Prog.models_empty q1) q22 :); have q116 := (fun (q8 : ShelfModel.Sample → Type) (q9 : Rep q1 A q8) => have q24 := (Transfer.Prog.models_push _ (fun ρ =>
                                                   Type) q10 _ A _ q8 (@Transfer.Prog.models_empty q1) q9 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Bit _ (fun i => Bool) q24 (@Transfer.tr_std q1 Type Bool) :);
                                                   have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (Packet A) _ (fun i => q8 i → Bool) q23 q26 :);
                                                   have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :); have q115 := (fun (q29 : Reidx q1) (q30 : (i : ShelfModel.Sample) → (Fin (q2 (q29.run i)) × Fin (q4
                                                   (q29.run i))) × Fin (q6 (q29.run i)) → q8 (q29.run i) → Bool) (q31 : Rep q29.stage x q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Current.Piece _ (fun i => Fin (q2
                                                   (q29.run i))) (@Transfer.Prog.models_empty q29.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q29.stage)
                                                   (@Rep.reidx q1 _ _ _ q2 q3 q29))) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Depth _ (fun i => Fin (q4 (q29.run i))) q32 (@Transfer.Prog.rep_readType _ _ _ _ _
                                                   (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx q1 _ _ _ q4 q5 q29))) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                   ρ.1.2 × ρ.2) _ _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Row _ (fun i => Fin (q2 (q29.run i)) × Fin (q4 (q29.run i)))
                                                   (@Transfer.Prog.models_empty q29.stage) q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Sheet _ (fun i => Fin (q6 (q29.run i))) q35
                                                   (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx q1 _ _ _ q6 q7 q29))) :);
                                                   have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Reed _ (fun i => (Fin (q2 (q29.run i)) × Fin (q4
                                                   (q29.run i))) × Fin (q6 (q29.run i))) (@Transfer.Prog.models_empty q29.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ A _ (fun i => q8 (q29.run i))
                                                   (@Transfer.Prog.models_empty q29.stage) (Rep.reidx q9 q29) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Bit _ (fun i => Bool) q39
                                                   (@Transfer.tr_std q29.stage Type Bool) :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _
                                                   (Packet A) _ (fun i => q8 (q29.run i) → Bool) q38 q41 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q42 :); have q114 := (fun (q44 : Reidx q29.stage)
                                                   (q45 : (i : ShelfModel.Sample) → (Fin (q2 (q29.run (q44.run i))) × Fin (q4 (q29.run (q44.run i)))) × Fin (q6 (q29.run (q44.run i))) → q8 (q29.run (q44.run i)) → Bool) (q46 : Rep q44.stage
                                                   (I := Sea A) (α := fun (i : ShelfModel.Sample) => (Fin (q2 (q29.run (q44.run i))) × Fin (q4 (q29.run (q44.run i)))) × Fin (q6 (q29.run (q44.run i))) → q8 (q29.run
                                                   (q44.run i)) → Bool) Classical.ofNonempty q45) => have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ (fun i => q2 (q29.run (q44.run i)))
                                                   (@Transfer.Prog.models_empty q44.stage) (Rep.reidx (Rep.reidx q3 q29) q44) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q48 :);
                                                   have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Current.Piece _ (fun i => Fin (q2 (q29.run (q44.run i)))) (@Transfer.Prog.models_empty q44.stage) q49 :);
                                                   have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ (fun i => q4 (q29.run (q44.run i))) (@Transfer.Prog.models_empty q44.stage) (Rep.reidx (Rep.reidx q5 q29) q44) :);
                                                   have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Depth _ (fun i => Fin (q4 (q29.run
                                                   (q44.run i)))) q50 q52 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Row _ (fun i => Fin
                                                   (q2 (q29.run (q44.run i))) × Fin (q4 (q29.run (q44.run i)))) (@Transfer.Prog.models_empty q44.stage) q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ extent _
                                                   (fun i => q6 (q29.run (q44.run i))) (@Transfer.Prog.models_empty q44.stage) (Rep.reidx (Rep.reidx q7 q29) q44) :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q56 :);
                                                   have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Sheet _ (fun i => Fin (q6 (q29.run (q44.run i)))) q55 q57 :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                   ρ.1.2 × ρ.2) _ _ q58 :); have q107 := (fun (q60 : NSA.Obj.El Reed) (q61 : Reidx q44.stage) (q62 : (i : ShelfModel.Sample) → (Fin (q2 (q29.run (q44.run (q61.run i)))) × Fin (q4 (q29.run
                                                   (q44.run (q61.run i))))) × Fin (q6 (q29.run (q44.run (q61.run i))))) (q63 : Rep q61.stage q60 q62) => have q99 := (@ieval._proof_1 Reed (Packet A) Classical.ofNonempty q60 :);
                                                   have q105 := (fun (q64 : NSA.Obj.El A) (q65 : Reidx q61.stage) (q66 : (i : ShelfModel.Sample) → q8 (q29.run (q44.run (q61.run (q65.run i))))) (q67 : Rep q65.stage q64 q66) =>
                                                   have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instEmptyCollectionEl._proof_1 A) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q10 _ A _ _ (@Transfer.Prog.models_empty _)
                                                   (@Rep.reidx _ q10 _ A _ (Rep.reidx (Rep.reidx (Rep.reidx q9 q29) q44) q61) q65)) :); have q69 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q9 q29) q44) q61) q65 :);
                                                   have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ A _ (fun i => q8 (q29.run (q44.run (q61.run (q65.run i))))) (@Transfer.Prog.models_empty q65.stage) q69 :);
                                                   have q71 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset A) _ ∅ _ (fun i => ∅) q70 q68 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) A _ q64 _ q66 q71 q67 :);
                                                   have q73 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q72 :); have q74 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q29) q44) q61) q65 :);
                                                   have q75 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ (fun i => q2 (q29.run (q44.run (q61.run (q65.run i))))) (@Transfer.Prog.models_empty q65.stage) q74 :);
                                                   have q76 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Current.Piece _ (fun i => Fin (q2 (q29.run (q44.run
                                                   (q61.run (q65.run i)))))) (@Transfer.Prog.models_empty q65.stage) q76 :); have q78 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q29) q44) q61) q65 :);
                                                   have q79 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ (fun i => q4 (q29.run (q44.run (q61.run (q65.run i))))) (@Transfer.Prog.models_empty q65.stage) q78 :);
                                                   have q80 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Depth _ (fun i => Fin (q4 (q29.run (q44.run (q61.run
                                                   (q65.run i)))))) q77 q80 :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Row _ (fun i => Fin
                                                   (q2 (q29.run (q44.run (q61.run (q65.run i))))) × Fin (q4 (q29.run (q44.run (q61.run (q65.run i)))))) (@Transfer.Prog.models_empty q65.stage) q82 :); have q84 := (Rep.reidx (Rep.reidx
                                                   (Rep.reidx (Rep.reidx q7 q29) q44) q61) q65 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ extent _ (fun i => q6 (q29.run (q44.run (q61.run (q65.run i)))))
                                                   (@Transfer.Prog.models_empty q65.stage) q84 :); have q86 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ =>
                                                   Type) q10 _ Sheet _ (fun i => Fin (q6 (q29.run (q44.run (q61.run (q65.run i)))))) q83 q86 :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q87 :);
                                                   have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Reed _ (fun i => (Fin (q2 (q29.run (q44.run (q61.run (q65.run i))))) × Fin (q4 (q29.run (q44.run (q61.run
                                                   (q65.run i)))))) × Fin (q6 (q29.run (q44.run (q61.run (q65.run i)))))) (@Transfer.Prog.models_empty q65.stage) q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _
                                                   (Packet A) _ (fun i => q8 (q29.run (q44.run (q61.run (q65.run i)))) → Bool) q89 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q10 _ _ _ _ q70
                                                   (@Transfer.tr_std _ Type Bool))) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Reed (Packet A)) _ x _ (fun i => q30 (q44.run (q61.run (q65.run i)))) q90
                                                   (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q30 q31 q44) q61) q65) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Reed _ q60 _ (fun i => q62
                                                   (q65.run i)) q91 (@Rep.reidx _ _ _ q60 q62 q63 q65) :); have q93 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Reed (Packet A) x q60) _ q92 :);
                                                   have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Bit _ (fun i => Bool) q70 (@Transfer.tr_std q65.stage Type Bool) :); have q95 := (@Transfer.Prog.models_push q65.stage
                                                   ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A Bit) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q10 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                   Type) q10 Transfer.Prog.empty A) Bit) (ieval x q60) (fun i => ⟨⟨PUnit.unit, q8 (q29.run (q44.run (q61.run (q65.run i))))⟩, Bool⟩) (fun i => q30 (q44.run (q61.run (q65.run i))) (q62
                                                   (q65.run i))) q94 q93 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q64 _ q66 q95 q67 :); have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A Bit
                                                   (ieval x q60) q64) _ q96 :); have q98 := (@ieval._proof_1 A Bit (ieval Classical.ofNonempty q60) q64 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Reed
                                                   (Packet A)) _ Classical.ofNonempty _ (fun i => q45 (q61.run (q65.run i))) q90 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q45 q46 q61) q65) :); have q101 := (Transfer.Prog.models_push _
                                                   (fun ρ => ρ.1.1.2) Reed _ q60 _ (fun i => q62 (q65.run i)) q100 (Rep.reidx q63 q65) :); have q102 := (@Transfer.Prog.models_push q65.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                                   ρ.1.2 → ρ.2) (Arr A Bit) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q10 Transfer.Prog.empty A) Bit)
                                                   (ieval Classical.ofNonempty q60) (fun i => ⟨⟨PUnit.unit, q8 (q29.run (q44.run (q61.run (q65.run i))))⟩, Bool⟩) (fun i => q45 (q61.run (q65.run i)) (q62 (q65.run i))) q94
                                                   (Transfer.Prog.rep_read _ _ _ _ _ q99 _ q101) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q64 _ q66 q102 q67 :); have q104 := (Transfer.tr_eq _ _ (ieval
                                                   (ieval x q60) q64) (ieval (ieval Classical.ofNonempty q60) q64) _ _ q97 (Transfer.Prog.rep_read _ _ _ _ _ q98 _ q103) :); (Transfer.tr_arrow _ _ _ _ q73 q104 :) :); (Transfer.tr_all _ _
                                                   (fun (i : NSA.Obj.El A) => Membership.mem (γ := NSA.Obj.El (HFinset A)) ∅ i → ieval (ieval x q60) i = ieval (ieval Classical.ofNonempty q60) i) (fun (i : ShelfModel.Sample) (i_1 : q8
                                                   (q29.run (q44.run (q61.run i)))) => Membership.mem (γ := Finset (q8 (q29.run (q44.run (q61.run i))))) ∅ i_1 → q30 (q44.run (q61.run i)) (q62 i) i_1 = q45 (q61.run i) (q62 i) i_1) (Rep.reidx
                                                   (Rep.reidx (Rep.reidx q9 q29) q44) q61) q105 :) :); have q108 := (Transfer.tr_all Reed _ (fun (r : NSA.Obj.El Reed) => ∀ (i : NSA.Obj.El A), Membership.mem (γ := NSA.Obj.El
                                                   (HFinset A)) ∅ i → ieval (ieval x r) i = ieval (ieval Classical.ofNonempty r) i) (fun (i : ShelfModel.Sample) (r : (Fin (q2 (q29.run (q44.run i))) × Fin (q4 (q29.run (q44.run i)))) × Fin
                                                   (q6 (q29.run (q44.run i)))) => ∀ (i_1 : q8 (q29.run (q44.run i))), Membership.mem (γ := Finset (q8 (q29.run (q44.run i)))) ∅ i_1 → q30 (q44.run i) r i_1 = q45 i r i_1) q59 q107 :);
                                                   have q112 : (∀ (q109 : ShelfModel.Sample) (r : (Fin (q2 (q29.run (q44.run q109))) × Fin (q4 (q29.run (q44.run q109)))) × Fin (q6 (q29.run (q44.run q109)))) (i : q8 (q29.run
                                                     (q44.run q109))), Membership.mem (γ := Finset (q8 (q29.run (q44.run q109)))) ∅ i → q30 (q44.run q109) r i = q45 q109 r i) := (fun (q109 : ShelfModel.Sample) => let q110 := (q29.run
                                                   (q44.run q109) :); (@q0 (q2 q110) (q4 q110) (q6 q110) (q8 q110) (q30 (q44.run q109)) (q45 q109) :) :); (Transfer.doneBase q44.stage _ (Transfer.finish _ _ q108 q112) :) :);
                                                   (Transfer.discharge _ _ (Sea A) _ _ q43 q114 :) :); (Transfer.discharge _ _ (Sea A) _ _ q28 q115 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q116 :) :);
                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q118 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q120 :) :);
                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q122 :)
                                                 exact Transfer.doneClose _ _ q124); rename_i qc0; clear A qc0 X f drop h flat loud u w p x; intro capture capture capture A x capture); simp)
  have d : g.trim p = p := by
    apply Flag.Within.clamp
    refine (u _ _).mono ga.le ?_
    rw [Bins.b,ga,gn,gh]
    linarith only [(div_le_iff₀ gp).mp nl]
  have loss := w.loss ∅ (by intro; rw [hp,d]; exact near_self _)
  let Y S x := sewBox g p (X S x)
  have fl := w.float p
  have lx : Legal X := h.legal
  have ly : Legal Y := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (legal_sewBox g p J_1) (Plot.app (Plot.app (lx J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
    (plot_id J_1)))) ‹Plot x_1›)
  have dist S T : d2 (Y S) (Y T) = prints g * (d2 (X S) (X T) - bill g X ∅ S T) := by
    unfold d2 Y bill; (suffices q0 : ∀ (i : NSA.Obj.El (Sea A)), e (sewBox g p (X S i)) (sewBox g p (X T i)) = prints g * (e (X S i) (X T i) - Bins.loss g (X S i) (X T i) (X ∅ i)) from (by
                          set_option backward.isDefEq.respectTransparency false in
                          rename_i qi1
                          have q10 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (Sea A)) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) (Nest g p) q1 :); have q5 := (@legal_auto _ _ _
                            (NSA.instAllLegalEl (HFinset A)) S q1 :); have q6 := (Plot.app (@legal_sewBox G κ C V g p q1) (Plot.app (Plot.app (lx q1) q5) q3) :); have q7 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) T q1 :);
                            have q8 := (Plot.app (@legal_sewBox G κ C V g p q1) (Plot.app (Plot.app (lx q1) q7) q3) :); (Plot.app (Plot.app (Plot.app (@legal_e G κ C q1) q4) q6) q8 :)
                          let q11 : (Space.{1}) := Space.witness (internalSpace Dyn)
                          have q12 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) (internalSpace Dyn) q11 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (sewBox g p (X S i))
                            (sewBox g p (X T i))) q10
                          have q13 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                          have q14 := @Scale.instSmallProdObj _ _ _ q13 instSmallRootSheet
                          have q15 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                          have q16 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qi1) (@instAirOfSmallRoot _ q15)
                          have q17 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q14 q16)
                          have q18 := @instHFiniteOfTestable _ q17
                          have q19 := @tape_nonempty A Reed
                          let q20 := HDist.measure (HDist.unif (Sea A))
                          have q21 := @HMeasure.slim_of_testable _ q20 q17
                          have q22 := @instModMassMeasure (Sea A) G (HDist.unif (Sea A))
                          have q23 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q20) (fun i => e (sewBox g p (X S i)) (sewBox g p (X T i))) q12
                          have q32 := fun (q24 : Probe) (q25 : NSA.Obj.El q24.obj → NSA.Obj.El (Sea A)) (q26 : Plot q25) => have q27 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q24 :); have q28 := (@legal_auto _ _ _
                            (NSA.instAllLegalEl (HFinset A)) S q24 :); have q29 := (Plot.app (Plot.app (@legal_e G κ C q24) q27) (Plot.app (Plot.app (lx q24) q28) q26) :); have q30 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                            (HFinset A)) T q24 :); (Plot.app q29 (Plot.app (Plot.app (lx q24) q30) q26) :)
                          have q33 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) (internalSpace Dyn) q11 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X S i) (X T i)) q32
                          have q34 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q20) (fun i => e (X S i) (X T i)) q33
                          have q45 := fun (q35 : Probe) (q36 : NSA.Obj.El q35.obj → NSA.Obj.El (Sea A)) (q37 : Plot q36) => have q38 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q35 :); have q39 := (@legal_auto _ _ _
                            (NSA.instAllLegalEl (HFinset A)) S q35 :); have q40 := (Plot.app (Plot.app (@Bins.legal_loss G κ C g q35) q38) (Plot.app (Plot.app (lx q35) q39) q37) :); have q41 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                            (HFinset A)) T q35 :); have q42 := (Plot.app q40 (Plot.app (Plot.app (lx q35) q41) q37) :); have q43 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) ∅ q35 :); (Plot.app q42 (Plot.app (Plot.app
                            (lx q35) q43) q37) :)
                          have q46 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) (internalSpace Dyn) q11 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Bins.loss g (X S i) (X T i)
                            (X ∅ i)) q45
                          have q47 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q20) (fun i => Bins.loss g (X S i) (X T i) (X ∅ i)) q46
                          have q48 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q21 q22 _ (@instSupportSupp (Sea A) q20)
                          have q49 := @Scale.instIsStrictOrderedRingR G
                          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ q23 (Sums.mul_left _ (prints g) (Sums.sub _ q34 q47)) True.intro q0)); intro; rw [nest_d,hp]
  refine ⟨_,Y,prints g*m,w.stack p s,fl.surf h (by (set_option backward.isDefEq.respectTransparency false in
                                                    have q2 := @Nat.le_of_ble_eq_true (Nat.succ 509999990) 510000000 rfl
                                                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                    let q5 := Tropic.Step.one q4
                                                    have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 509999990) (Q 510000000) q5) (@Iff.refl _) (Q_gap q2)
                                                    have q7 := Tropic.Step.cmp_link q4 (Scale.v ledgerD) (Q 510000000) q5 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q6)
                                                    have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Q 509999970) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Q 509999970))
                                                      (Tropic.fork q4 3 (fun h => Q 509999990) fun h => Scale.v wave)) }) 2 (Tropic.Step.cost q4 (Q 509999970)) 7 rfl rfl
                                                    have q9 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Q 509999960) (Q 509999970)) (Scale.v water))
                                                    have q10 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q9)
                                                    have q11 := @Nat.le_of_ble_eq_true (Nat.succ 509999960) 509999970 rfl
                                                    have q12 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 509999960) (Q 509999970) q5) (@Iff.refl _) (Q_gap q11)
                                                    have q13 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Q 509999970) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Q 509999970))
                                                      (Tropic.fork q4 3 (fun h => Q 509999990) fun h => Scale.v wave)) }) 1 (Q 509999970) 7 rfl rfl
                                                    have q14 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Q 509999960) (Q 509999970)) (Scale.v water))
                                                    have q15 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _ q13 _ _ q8 (Tropic.Step.cost_lb q4 (Q 509999970)) (Tropic.Step.cmp_z _ _ _ _ q12) q14
                                                    have q16 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q8 q10) _ q15
                                                    have q17 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl))) _ q16
                                                    have q18 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Q 509999970) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Q 509999970))
                                                      (Tropic.fork q4 3 (fun h => Q 509999990) fun h => Scale.v wave)) }) 0 q5 7 rfl rfl
                                                    have q19 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Q 509999970) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Q 509999970))
                                                      (Tropic.fork q4 3 (fun h => Q 509999990) fun h => Scale.v wave)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                      (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
                                                    have q20 := Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ q13 q12 q7 _ q17 q19
                                                    have q21 := @Nat.le_of_ble_eq_true (Nat.succ 509999970) 509999990 rfl
                                                    have q22 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 509999970) (Q 509999990) q5) (@Iff.refl _) (Q_gap q21)
                                                    have q23 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) _ _ q18 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q22) (@Tropic.Mag.rightMark q4 _ _ _ q9)
                                                    have q24 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Q 509999970) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Q 509999970))
                                                      (Tropic.fork q4 3 (fun h => Q 509999990) fun h => Scale.v wave)) }) 3 (Q 509999990) 7 rfl rfl
                                                    have q25 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Q 509999970) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Q 509999970))
                                                      (Tropic.fork q4 3 (fun h => Q 509999990) fun h => Scale.v wave)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
                                                    have q26 := Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ q24 q22 q7 _ q23 q25
                                                    have q29 := fun (q1 : ¬wave ≤ water) => have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ (@Tropic.spot_intro q4 _ 4 _ 7 rfl rfl) q1 q7 _ (@Tropic.Mag.weak q4 _ _ _ _ _
                                                      (@Tropic.spot_intro q4 _ 4 _ 7 rfl rfl) q5 _ q18 (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_z q4 _ _ q5 q1) (@Tropic.Mag.leftMark q4 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q9)))
                                                      (@Tropic.checked q4 _ _ 7 rfl rfl) :); have q28 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q20 q26) q27 :); (Tropic.Mag.finish _ _ q28 :)
                                                    exact Classical.byContradiction q29)),?_,?_,?_⟩
  · intro a b c d t
    unfold gap; simp only [dist]
    rw [← mul_add, ← mul_add, ← mul_add, ← mul_sub, ← mul_sub]
    suffices Small wave m (gap (X a) (X b) (X c) (X d) -
        bill g X ∅ a b - bill g X ∅ b c - bill g X ∅ c d -
        bill g X ∅ d a + bill g X ∅ a c + bill g X ∅ b d) by
      unfold Small; rw [mul_div_mul_left _ _ (show prints g ≠ 0 by (set_option backward.isDefEq.respectTransparency false in
                                                                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                    let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                    let q8 := Tropic.Step.one q5
                                                                    have q9 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q8 (Scale.R.val (prints g))) (Tropic.fork q5 1 (fun h => Scale.R.val
                                                                      (prints g)) fun h => q8) }) 1 (Scale.R.val (prints g)) 7 rfl rfl
                                                                    have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q8 (Scale.R.val (prints g))) (Tropic.fork q5 1 (fun h => Scale.R.val
                                                                      (prints g)) fun h => q8) }) 0 (Tropic.Op.sub q5 q8 (Scale.R.val (prints g))) 7 rfl rfl
                                                                    have q11 := @Iff.mp (@LE.le (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (Scale.R.val (prints g))) (Tropic.Good q5 true true (Tropic.Op.sub q5 q8 (Scale.R.val (prints g))))
                                                                      (Tropic.Op.leSub q5 q8 (Scale.R.val (prints g))) (Iff.mp (@RTrop.le G 1 (prints g)) (Float.one fl))
                                                                    have q15 := fun (q1 : ¬prints g ≠ 0) => have q3 := (fun (q2 : ¬prints g = 0) => q1 (Iff.mpr (Iff.refl (¬prints g = 0)) q2) :); have q6 := (@Iff.mp _
                                                                      (Tropic.Good q5 false false (Scale.R.val (prints g))) (@RTrop.eq G (prints g) 0) (Classical.byContradiction q3) :); have q7 := (Tropic.Step.of_zero q5 (Scale.R.val
                                                                      (prints g)) true q6 :); have q12 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q9 q7)
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q10 q11) :); have q13 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero _ _ _ _ _
                                                                      (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl)
                                                                      (@Tropic.Op.subRow _ _ _))) _ q12 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ q13 0 (@Tropic.checked q5 _ _ 7 rfl rfl)
                                                                                                               (Tropic.Step.pos_one q5) :)
                                                                    exact Classical.byContradiction q15))]
      unfold gap Small at this; ring_nf at this ⊢; exact this
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _ _
     have q2 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
     have q3 := @Scale.instSmallProdObj _ _ _ q2 instSmallRootSheet
     have q4 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
     have q5 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qi1) (@instAirOfSmallRoot _ q4)
     have q6 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q3 q5)
     have q7 := @tape_nonempty A Reed
     let q8 : (NSA.Obj.El (HFinset A)) := ∅
     let q9 := bill g X q8 a b
     let q10 := bill g X q8 b c
     let q11 := bill g X q8 c d
     let q12 := bill g X q8 d a
     let q13 := bill g X q8 a c
     let q14 := gap (X a) (X b) (X c) (X d) - q9 - q10 - q11 - q12 + q13
     let q15 := q14 + bill g X q8 b d
     have q16 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q17 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q16 }
     let q18 := Scale.v wave
     let q19 := Tropic.Step.one q17
     let q20 := Scale.R.val (bill g X q8 b d)
     let q21 := q20 / Scale.R.val m
     have q22 := @Iff.mp _ (¬Tropic.Cmp q17 q18 q19 q21) (@Iff.refl _) (loss b d)
     let q24 := Tropic.Step.two q17
     let q25 := Scale.R.val q14 + q20
     let q26 := Scale.R.val (gap (X a) (X b) (X c) (X d))
     let q27 := Tropic.Step.cost q17 q18
     have q28 := @Smooth._proof_1 _ qi1
     let q29 := Scale.R.val (gap (X a) (X b) (X c) (X d)) / Scale.R.val m
     have q30 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q31 : (Tropic.Basis q17) := { base := 27, env := Tropic.fork q17 13 (Tropic.fork q17 6 (Tropic.fork q17 2 (Tropic.fork q17 0 (fun h => q21) (Tropic.fork q17 1 (fun h => q19) fun h => q25)) (Tropic.fork q17 4 (Tropic.fork q17 3
                                         (fun h => Tropic.Op.inv q17 (Scale.R.val m)) fun h => Scale.R.val q15 / Scale.R.val m) (Tropic.fork q17 5 (fun h => q20) fun h => q26 - Scale.R.val q9))) (Tropic.fork q17 9 (Tropic.fork q17 7
                                         (fun h => Scale.R.val q9) (Tropic.fork q17 8 (fun h => q26) fun h => Scale.R.val (gap (X a) (X b) (X c) (X d) - q9) - Scale.R.val q10)) (Tropic.fork q17 11 (Tropic.fork q17 10 (fun h =>
                                         Scale.R.val q10) fun h => Scale.R.val (gap (X a) (X b) (X c) (X d) - q9 - q10) - Scale.R.val q11) (Tropic.fork q17 12 (fun h => Scale.R.val q11) fun h => Scale.R.val (gap (X a) (X b) (X c)
                                         (X d) - q9 - q10 - q11) - Scale.R.val q12)))) (Tropic.fork q17 20 (Tropic.fork q17 16 (Tropic.fork q17 14 (fun h => Scale.R.val q12) (Tropic.fork q17 15 (fun h => Scale.R.val q13) fun h =>
       Scale.R.val (gap (X a) (X b) (X c) (X d) - q9 - q10 - q11 - q12) + Scale.R.val q13)) (Tropic.fork q17 18 (Tropic.fork q17 17 (fun h => q27) fun h => q29) (Tropic.fork q17 19 (fun h => q18) fun h => Q 509999990))) (Tropic.fork q17 23
       (Tropic.fork q17 21 (fun h => 2) (Tropic.fork q17 22 (fun h => Tropic.Op.sub q17 2 q18) fun h => Scale.R.val q9 / Scale.R.val m)) (Tropic.fork q17 25 (Tropic.fork q17 24 (fun h => Scale.R.val q10 / Scale.R.val m) fun h =>
       Scale.R.val q11 / Scale.R.val m) (Tropic.fork q17 26 (fun h => Scale.R.val q12 / Scale.R.val m) fun h => Scale.R.val q13 / Scale.R.val m)))) }
     have q32 := Tropic.spot_intro q17 q31 9 (Scale.R.val (gap (X a) (X b) (X c) (X d) - q9) - Scale.R.val q10) 27 rfl rfl
     have q33 := Tropic.spot_intro q17 q31 10 (Scale.R.val q10) 27 rfl rfl
     have q34 := Tropic.spot_intro q17 q31 6 (q26 - Scale.R.val q9) 27 rfl rfl
     have q35 := Tropic.Op.subRow q17 (q26 - Scale.R.val q9) (Scale.R.val q10)
     have q36 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q32 _ _ q33 _ _ q34 q35)
     have q37 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q17 q31 _ _ (@Tropic.spot_intro q17 q31 11 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q17 q31 12 _ 27 rfl rfl) _ _ q32 (@Tropic.Op.subRow q17 _ _))
     have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q17 _ _ (@Tropic.Lin.radd q17 _ _ _ (@Tropic.spot_intro q17 _ 6 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q17 _ 7 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q17 _ 8 _ 27 rfl rfl)
       (@Tropic.Op.subRow q17 _ _))) _ (Tropic.Lin.rzPlus _ _ _ q36 _ q37)
     have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q17 q31 _ (@Tropic.Lin.radd q17 q31 _ _ (@Tropic.spot_intro q17 q31 13 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q17 q31 14 _ 27 rfl rfl) _ _
       (@Tropic.spot_intro q17 q31 11 _ 27 rfl rfl) (@Tropic.Op.subRow q17 _ _))) _ (@Tropic.Lin.rzPlus q17 q31 _ (@Tropic.Lin.radd q17 q31 _ _ (@Tropic.spot_intro q17 q31 13 _ 27 rfl rfl) _ _
       (@Tropic.spot_intro q17 q31 15 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q17 q31 16 _ 27 rfl rfl) rfl) _ (@Tropic.Lin.radd q17 q31 _ _ (@Tropic.spot_intro q17 q31 16 _ 27 rfl rfl) q20 _ (@Tropic.spot_intro q17 q31 5 q20 27 rfl rfl) q25 _
       (@Tropic.spot_intro q17 q31 2 q25 27 rfl rfl) rfl))
     have q40 := Tropic.Lin.ofZero _ _ false q25 _ (Tropic.Lin.rzPlus _ _ _ q38 _ q39)
     have q42 := Tropic.spot_intro q17 q31 20 (Q 509999990) 27 rfl rfl
     have q43 := @Nat.le_of_ble_eq_true (Nat.succ 509999960) 509999990 rfl
     have q44 := @Iff.mp _ (¬Tropic.Cmp q17 (Q 509999960) (Q 509999990) q19) (@Iff.refl _) (Q_gap q43)
     let q45 := Scale.v water
     have q46 := Tropic.Step.cmp_link q17 q45 (Q 509999990) q19 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q44)
     let q47 := Tropic.Mag.join q17 (Q 509999960) q45
     have q48 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q17 q47)
     have q49 := Tropic.Mag.weak _ _ _ _ _ _ q42 _ _ (Tropic.spot_intro q17 q31 1 q19 27 rfl rfl) (And.right (QS_cmp 509999990)) (Tropic.Step.cmp_z _ _ _ _ q44) q48
     have q50 := Tropic.checked q17 q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 27 20))))) 27 rfl rfl
     have q51 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q17 q31 1 q19 27 rfl rfl) _ _ q42 q44 q46 _ q49 q50
     have q52 := @Iff.mp _ (¬Tropic.Cmp q17 q45 q19 q29) (@Iff.refl _) (flat _ _ _ _ t)
     have q62 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q17 q31 1 q19 27 rfl rfl)
     have q63 := Tropic.Mag.ofUnit _ _ q47 _ (Tropic.Mag.negUnit _ _ _ q62)
     have q65 := Tropic.Mag.ofUnit _ _ q45 _ (Tropic.Mag.negUnit _ _ _ q62)
     have q68 := fun (q66 : Tropic.Good q17 false false q27) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q66)
     have q80 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzPlus q17 q31 _ (@Tropic.Lin.rscale q17 q31 _ _ (@Tropic.spot_intro q17 q31 21 _ 27 rfl rfl) q19 _ (Tropic.spot_intro q17 q31 1 q19 27 rfl rfl) 1 2
       (@Tropic.Op.castRow q17 2)) _ (@Tropic.Lin.radd q17 q31 _ _ (@Tropic.spot_intro q17 q31 22 _ 27 rfl rfl) q18 _ (Tropic.spot_intro q17 q31 19 q18 27 rfl rfl) _ _ (@Tropic.spot_intro q17 q31 21 _ 27 rfl rfl)
       (@Tropic.Op.subRow q17 _ q18)))
     have q82 := Tropic.spot_intro q17 q31 22 (Tropic.Op.sub q17 2 q18) 27 rfl rfl
     have q83 := @Iff.mp _ (Tropic.Good q17 true true (Tropic.Op.sub q17 2 q18)) (Tropic.Op.leSub q17 2 q18) (Scale.two_le (QS 509999960))
     have q86 := fun (q79 : ¬Tropic.Promo q17 true q19 q18) => have q81 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q17 q31 19 q18 27 rfl rfl) q79 :); have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 27 19))) q81 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 22))) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q82 q83) :);
       (Tropic.Lin.finish q17 q31 true q19 true (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.spot_intro q17 q31 1 q19 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 21)) 1)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 22)) (Tropic.Pack.spot (Nat.pow 27 19))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 27 21))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 22))))) (Tropic.Lin.plus _ _ _ _ _ q80 _ q84) 1 (@Tropic.checked q17 q31 _ 27 rfl rfl)
          (Tropic.Step.pos_one q17) :)
     have q87 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q86)
     have q88 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q17 q47)
     have q89 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q17 q31 19 q18 27 rfl rfl) _ _ (Tropic.spot_intro q17 q31 1 q19 27 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q24 _ _ q87 q46) q88
     have q103 := @Iff.mp _ (¬Tropic.Cmp q17 q18 q19 (Scale.R.val q9 / Scale.R.val m)) (@Iff.refl _) (loss a b)
     have q113 := @Iff.mp _ (¬Tropic.Cmp q17 q18 q19 (Scale.R.val q10 / Scale.R.val m)) (@Iff.refl _) (loss b c)
     have q123 := @Iff.mp _ (¬Tropic.Cmp q17 q18 q19 (Scale.R.val q11 / Scale.R.val m)) (@Iff.refl _) (loss c d)
     have q132 := @Iff.mp _ (¬Tropic.Cmp q17 q18 q19 (Scale.R.val q12 / Scale.R.val m)) (@Iff.refl _) (loss d a)
     have q142 := @Iff.mp _ (¬Tropic.Cmp q17 q18 q19 (Scale.R.val q13 / Scale.R.val m)) (@Iff.refl _) (loss a c)
     have q161 := fun (q1 : ¬Small wave m q15) => have q55 := (fun (q54 : ¬Tropic.Cmp q17 q18 q19 (Scale.R.val q15 / Scale.R.val m)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q54) :); have q57 := (fun (q53 : Tropic.Good q17 false false q25) =>
       Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q55) q46 (@Tropic.Step.prod_left q17 q25 _ _ (@Tropic.Op.divRow q17 q25 _) q53) :); have q60 := (fun (q58 : Tropic.Good q17 false false (Tropic.Op.inv q17 (Scale.R.val m))) =>
       Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q55) q46 (@Tropic.Step.prod_right q17 q25 _ _ (@Tropic.Op.divRow q17 q25 _) q58) :); have q99 := (fun (q41 : Tropic.Cmp q17 q24 q25 q26) =>
       have q61 := (Tropic.Step.prod_nz q17 q26 (Tropic.Op.inv q17 (Scale.R.val m)) q29 (Tropic.Op.divRow q17 q26 (Scale.R.val m)) (Tropic.Step.cmp_link _ _ _ _ q41 q57) q60 :); have q73 := (Tropic.Mag.ofUnit _ _ q45 _
       (@Tropic.Mag.negUnit q17 q31 _ (@Tropic.Mag.ofMul q17 q31 q26 _ (Tropic.spot_intro q17 q31 8 q26 27 rfl rfl) _ _ (@Tropic.spot_intro q17 q31 3 _ 27 rfl rfl) q29 _ (Tropic.spot_intro q17 q31 18 q29 27 rfl rfl)
       (Tropic.Op.divRow q17 q26 (Scale.R.val m)) q61)) :); have q74 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q17 q31 2 q25 27 rfl rfl) _ _ (Tropic.spot_intro q17 q31 8 q26 27 rfl rfl) q41 q57 (Tropic.Mag.twoMark q17 q45) :);
       have q77 := (fun (q64 : Tropic.Cmp q17 q24 q27 q19) => have q69 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q17 q31 17 q27 27 rfl rfl) _ _ (Tropic.spot_intro q17 q31 1 q19 27 rfl rfl) q64 q68 (Tropic.Mag.twoMark q17 q45) :);
       have q70 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q17 q31 17 q27 27 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q65 _ q69) (@Tropic.checked q17 q31 _ 27 rfl rfl) :); have q71 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q17 q31 1 q19 27 rfl rfl) _ _ (@Tropic.spot_intro q17 q31 4 _ 27 rfl rfl) (Classical.byContradiction q55) q46 q70 :); have q72 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q17 q31 q45 _
       (@Tropic.Mag.ofMul q17 q31 q25 _ (@Tropic.spot_intro q17 q31 2 q25 27 rfl rfl) _ _ (@Tropic.spot_intro q17 q31 3 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q17 q31 4 _ 27 rfl rfl) (@Tropic.Op.divRow q17 q25 _)
       (@Tropic.Step.cmp_link q17 q18 q19 _ (Classical.byContradiction q55) q46))) _ q71 :); have q75 := (Tropic.Mag.plus _ _ _ _ q72 _ (Tropic.Mag.plus _ _ _ _ q73 _ q74) :); have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q17 q31 18 q29 27 rfl rfl) _ _ (Tropic.spot_intro q17 q31 1 q19 27 rfl rfl) q52 q61 _ q75 (@Tropic.checked q17 q31 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q76 :) :); have q78 := (Tropic.Mag.weak _ _ _ q24 _ _
       (Tropic.spot_intro q17 q31 17 q27 27 rfl rfl) _ _ (Tropic.spot_intro q17 q31 19 q18 27 rfl rfl) (Tropic.Step.cost_ub _ _ q77) q68 (Tropic.Mag.twoMark q17 q47) :); have q90 := (Tropic.Mag.plus _ _ _ _ q63 _
       (Tropic.Mag.plus _ _ _ _ q78 _ q89) :); have q91 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q17 q31 17 q27 27 rfl rfl) _ q90 (@Tropic.checked q17 q31 _ 27 rfl rfl) :); have q92 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q17 q31 1 q19 27 rfl rfl) _ _ (@Tropic.spot_intro q17 q31 4 _ 27 rfl rfl) (Classical.byContradiction q55) q46 q91 :); have q93 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q17 q31 q47 _
       (@Tropic.Mag.ofMul q17 q31 q25 _ (@Tropic.spot_intro q17 q31 2 q25 27 rfl rfl) _ _ (@Tropic.spot_intro q17 q31 3 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q17 q31 4 _ 27 rfl rfl) (@Tropic.Op.divRow q17 q25 _)
       (@Tropic.Step.cmp_link q17 q18 q19 _ (Classical.byContradiction q55) q46))) _ q92 :); have q94 := (Tropic.Mag.ofUnit _ _ q47 _ (@Tropic.Mag.negUnit q17 q31 _ (@Tropic.Mag.ofMul q17 q31 q26 _
       (Tropic.spot_intro q17 q31 8 q26 27 rfl rfl) _ _ (@Tropic.spot_intro q17 q31 3 _ 27 rfl rfl) q29 _ (Tropic.spot_intro q17 q31 18 q29 27 rfl rfl) (Tropic.Op.divRow q17 q26 (Scale.R.val m)) q61)) :);
       have q95 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q17 q31 2 q25 27 rfl rfl) _ _ (Tropic.spot_intro q17 q31 8 q26 27 rfl rfl) q41 q57 (Tropic.Mag.twoMark q17 q47) :); have q96 := (Tropic.Mag.plus _ _ _ _ q93 _
       (Tropic.Mag.plus _ _ _ _ q94 _ q95) :); have q97 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q17 q31 18 q29 27 rfl rfl) _ _ (Tropic.spot_intro q17 q31 1 q19 27 rfl rfl) q52 q61 _ q96
       (@Tropic.checked q17 q31 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q51 q97) :) :); have q100 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q17 q31 8 q26 27 rfl rfl) q99 :);
       have q101 := (Tropic.Lin.plus _ _ _ _ _ q40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) q100 :); have q104 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q17 q31 q18 _ (@Tropic.Mag.ofMul q17 q31 q25 _
       (Tropic.spot_intro q17 q31 2 q25 27 rfl rfl) _ _ (@Tropic.spot_intro q17 q31 3 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q17 q31 4 _ 27 rfl rfl) (@Tropic.Op.divRow q17 q25 _) (@Tropic.Step.cmp_link q17 q18 q19 _
       (Classical.byContradiction q55) q46))) _ (@Tropic.Mag.weak q17 q31 q18 q18 q19 _ (Tropic.spot_intro q17 q31 1 q19 27 rfl rfl) _ _ (@Tropic.spot_intro q17 q31 4 _ 27 rfl rfl) (Classical.byContradiction q55) q46
       (@Tropic.Mag.rootMark q17 q18)) :); have q110 := (fun (q102 : Tropic.Cmp q17 q24 q25 (Scale.R.val q9)) => have q105 := (Tropic.Mag.negUnit _ _ _ (@Tropic.Mag.ofMul q17 q31 _ _ (@Tropic.spot_intro q17 q31 7 _ 27 rfl rfl) _ _
       (@Tropic.spot_intro q17 q31 3 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q17 q31 23 _ 27 rfl rfl) (@Tropic.Op.divRow q17 _ _) (@Tropic.Step.prod_nz q17 _ _ _ (@Tropic.Op.divRow q17 _ _)
       (@Tropic.Step.cmp_link q17 q24 q25 _ q102 q57) q60)) :); have q106 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q17 q31 2 q25 27 rfl rfl) _ _ (@Tropic.spot_intro q17 q31 7 _ 27 rfl rfl) q102 q57 (Tropic.Mag.twoMark q17 q18) :);
       have q107 := (Tropic.Mag.ofUnit _ _ q18 _ q105 :); have q108 := (Tropic.Mag.plus _ _ _ _ q104 _ (Tropic.Mag.plus _ _ _ _ q107 _ q106) :); have q109 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q17 q31 23 _ 27 rfl rfl) _ _
       (Tropic.spot_intro q17 q31 1 q19 27 rfl rfl) q103 (@Tropic.Step.prod_nz q17 _ _ _ (@Tropic.Op.divRow q17 _ _) (@Tropic.Step.cmp_link q17 q24 q25 _ q102 q57) q60) _ q108 (@Tropic.checked q17 q31 _ 27 rfl rfl) :);
       (Tropic.Mag.finish _ _ q109 :) :); have q111 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q17 q31 7 _ 27 rfl rfl) q110 :); have q119 := (fun (q112 : Tropic.Cmp q17 q24 q25 (Scale.R.val q10)) =>
       have q114 := (Tropic.Mag.negUnit _ _ _ (@Tropic.Mag.ofMul q17 q31 _ _ q33 _ _ (@Tropic.spot_intro q17 q31 3 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q17 q31 24 _ 27 rfl rfl) (@Tropic.Op.divRow q17 _ _) (@Tropic.Step.prod_nz q17 _ _ _
       (@Tropic.Op.divRow q17 _ _) (@Tropic.Step.cmp_link q17 q24 q25 _ q112 q57) q60)) :); have q115 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q17 q31 2 q25 27 rfl rfl) _ _ q33 q112 q57 (Tropic.Mag.twoMark q17 q18) :);
       have q116 := (Tropic.Mag.ofUnit _ _ q18 _ q114 :); have q117 := (Tropic.Mag.plus _ _ _ _ q104 _ (Tropic.Mag.plus _ _ _ _ q116 _ q115) :); have q118 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q17 q31 24 _ 27 rfl rfl) _ _
       (Tropic.spot_intro q17 q31 1 q19 27 rfl rfl) q113 (@Tropic.Step.prod_nz q17 _ _ _ (@Tropic.Op.divRow q17 _ _) (@Tropic.Step.cmp_link q17 q24 q25 _ q112 q57) q60) _ q117 (@Tropic.checked q17 q31 _ 27 rfl rfl) :);
       (Tropic.Mag.finish _ _ q118 :) :); have q120 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q33 q119 :); have q121 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 7)) q111 (Tropic.Pack.spot (Nat.pow 27 10)) q120 :);
       have q129 := (fun (q122 : Tropic.Cmp q17 q24 q25 (Scale.R.val q11)) => have q124 := (Tropic.Mag.negUnit _ _ _ (@Tropic.Mag.ofMul q17 q31 _ _ (@Tropic.spot_intro q17 q31 12 _ 27 rfl rfl) _ _
       (@Tropic.spot_intro q17 q31 3 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q17 q31 25 _ 27 rfl rfl) (@Tropic.Op.divRow q17 _ _) (@Tropic.Step.prod_nz q17 _ _ _ (@Tropic.Op.divRow q17 _ _)
       (@Tropic.Step.cmp_link q17 q24 q25 _ q122 q57) q60)) :); have q125 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q17 q31 2 q25 27 rfl rfl) _ _ (@Tropic.spot_intro q17 q31 12 _ 27 rfl rfl) q122 q57
       (Tropic.Mag.twoMark q17 q18) :); have q126 := (Tropic.Mag.ofUnit _ _ q18 _ q124 :); have q127 := (Tropic.Mag.plus _ _ _ _ q104 _ (Tropic.Mag.plus _ _ _ _ q126 _ q125) :); have q128 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q17 q31 25 _ 27 rfl rfl) _ _ (Tropic.spot_intro q17 q31 1 q19 27 rfl rfl) q123 (@Tropic.Step.prod_nz q17 _ _ _ (@Tropic.Op.divRow q17 _ _) (@Tropic.Step.cmp_link q17 q24 q25 _ q122 q57) q60) _ q127
       (@Tropic.checked q17 q31 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q128 :) :); have q130 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q17 q31 12 _ 27 rfl rfl) q129 :); have q138 := (fun
       (q131 : Tropic.Cmp q17 q24 q25 (Scale.R.val q12)) => have q133 := (Tropic.Mag.negUnit _ _ _ (@Tropic.Mag.ofMul q17 q31 _ _ (@Tropic.spot_intro q17 q31 14 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q17 q31 3 _ 27 rfl rfl) _ _
       (@Tropic.spot_intro q17 q31 26 _ 27 rfl rfl) (@Tropic.Op.divRow q17 _ _) (@Tropic.Step.prod_nz q17 _ _ _ (@Tropic.Op.divRow q17 _ _) (@Tropic.Step.cmp_link q17 q24 q25 _ q131 q57) q60)) :); have q134 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q17 q31 2 q25 27 rfl rfl) _ _ (@Tropic.spot_intro q17 q31 14 _ 27 rfl rfl) q131 q57 (Tropic.Mag.twoMark q17 q18) :); have q135 := (Tropic.Mag.ofUnit _ _ q18 _ q133 :); have q136 := (Tropic.Mag.plus _ _ _ _ q104 _
       (Tropic.Mag.plus _ _ _ _ q135 _ q134) :); have q137 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q17 q31 26 _ 27 rfl rfl) _ _ (Tropic.spot_intro q17 q31 1 q19 27 rfl rfl) q132 (@Tropic.Step.prod_nz q17 _ _ _
       (@Tropic.Op.divRow q17 _ _) (@Tropic.Step.cmp_link q17 q24 q25 _ q131 q57) q60) _ q136 (@Tropic.checked q17 q31 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q137 :) :); have q139 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (@Tropic.spot_intro q17 q31 14 _ 27 rfl rfl) q138 :); have q140 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 12)) q130 (Tropic.Pack.spot (Nat.pow 27 14)) q139 :); have q148 := (fun (q141 : Tropic.Cmp q17 q24 q25
       (Scale.R.val q13)) => have q143 := (Tropic.Mag.negUnit _ _ _ (@Tropic.Mag.ofMul q17 q31 _ _ (@Tropic.spot_intro q17 q31 15 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q17 q31 3 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q17 q31 27 _ 27 rfl rfl)
       (@Tropic.Op.divRow q17 _ _) (@Tropic.Step.prod_nz q17 _ _ _ (@Tropic.Op.divRow q17 _ _) (@Tropic.Step.cmp_link q17 q24 q25 _ q141 q57) q60)) :); have q144 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q17 q31 2 q25 27 rfl rfl) _ _ (@Tropic.spot_intro q17 q31 15 _ 27 rfl rfl) q141 q57 (Tropic.Mag.twoMark q17 q18) :); have q145 := (Tropic.Mag.ofUnit _ _ q18 _ q143 :); have q146 := (Tropic.Mag.plus _ _ _ _ q104 _
       (Tropic.Mag.plus _ _ _ _ q145 _ q144) :); have q147 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q17 q31 27 _ 27 rfl rfl) _ _ (Tropic.spot_intro q17 q31 1 q19 27 rfl rfl) q142 (@Tropic.Step.prod_nz q17 _ _ _
       (@Tropic.Op.divRow q17 _ _) (@Tropic.Step.cmp_link q17 q24 q25 _ q141 q57) q60) _ q146 (@Tropic.checked q17 q31 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q147 :) :); have q149 := (Tropic.Lin.ofSmall _ _ false _ true _ _
       (@Tropic.spot_intro q17 q31 15 _ 27 rfl rfl) q148 :); have q154 := (fun (q23 : ¬Tropic.Cmp q17 q24 q25 q20) => have q150 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q17 q31 5 q20 27 rfl rfl) q23 :);
       have q151 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))) q149 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) q150 :); have q152 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.plus _ _ _ _ _ q101 _ q121) _ (Tropic.Lin.plus _ _ _ _ _ q140 _ q151) :); (Tropic.Lin.finish q17 q31 false q25 true (Tropic.Pack.spot (Nat.pow 27 2)) (@Tropic.spot_intro q17 _ 2 q25 27 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 27 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13))
       (Tropic.Pack.spot (Nat.pow 27 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 16)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 27 2))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))))) q152 0
       (@Tropic.checked q17 q31 _ 27 rfl rfl) q57 :) :); have q155 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q154) q57 :); have q156 := (Tropic.Step.prod_nz _ q20 _ q21 (Tropic.Op.divRow q17 q20
       (Scale.R.val m)) q155 q60 :); have q157 := (Tropic.Mag.ofUnit _ _ q18 _ (@Tropic.Mag.negUnit q17 q31 _ (@Tropic.Mag.ofMul q17 q31 q20 _ (Tropic.spot_intro q17 q31 5 q20 27 rfl rfl) _ _
       (@Tropic.spot_intro q17 q31 3 _ 27 rfl rfl) q21 _ (@Tropic.spot_intro q17 q31 0 q21 27 rfl rfl) (Tropic.Op.divRow q17 q20 (Scale.R.val m)) q156)) :); have q158 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q17 q31 2 q25 27 rfl rfl) _ _ (Tropic.spot_intro q17 q31 5 q20 27 rfl rfl) (Classical.byContradiction q154) q57 (Tropic.Mag.twoMark q17 q18) :); have q159 := (Tropic.Mag.plus _ _ _ _ q104 _
       (Tropic.Mag.plus _ _ _ _ q157 _ q158) :); have q160 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 27 rfl rfl) q22 q156 _ q159 (@Tropic.checked q17 q31 _ 27 rfl rfl) :);
       (Tropic.Mag.finish _ _ q160 :)
     exact Classical.byContradiction q161)
  · intro i
    have z : ex (Y {i}) (Y ∅) (-1) ≤ prints g * ex (X {i}) (X ∅) (-1) := by
      unfold ex Y; (suffices q0 : ∀ (i_1 : NSA.Obj.El (Sea A)), Flag.excess (sewBox g p (X {i} i_1)) (sewBox g p (X ∅ i_1)) (-1) ≤ prints g * Flag.excess (X {i} i_1) (X ∅ i_1) (-1) from (by
                       set_option backward.isDefEq.respectTransparency false in
                       rename_i qi1
                       have q11 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (Sea A)) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) (Nest g p) q1 :); have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                         (HFinset A)) ({i}) q1 :); have q6 := (Plot.app (@legal_sewBox G κ C V g p q1) (Plot.app (Plot.app (lx q1) q5) q3) :); have q7 := (Plot.app (Plot.app (@Flag.legal_excess G κ C q1) q4) q6 :);
                         have q8 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) ∅ q1 :); have q9 := (Plot.app (@legal_sewBox G κ C V g p q1) (Plot.app (Plot.app (lx q1) q8) q3) :); have q10 := (@legal_auto _ _ _
                         (Scale.instAllLegalR G) (-1) q1 :); (Plot.app (Plot.app q7 q9) q10 :)
                       have q12 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G)
                         (fun i_1 => Flag.excess (sewBox g p (X {i} i_1)) (sewBox g p (X ∅ i_1)) (-1)) q11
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
                       have q28 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q20) (fun i_1 => Flag.excess (sewBox g p (X {i} i_1)) (sewBox g p (X ∅ i_1)) (-1)) q12
                       have q38 := fun (q29 : Probe) (q30 : NSA.Obj.El q29.obj → NSA.Obj.El (Sea A)) (q31 : Plot q30) => have q32 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q29 :); have q33 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                         (HFinset A)) ({i}) q29 :); have q34 := (Plot.app (Plot.app (@Flag.legal_excess G κ C q29) q32) (Plot.app (Plot.app (lx q29) q33) q31) :); have q35 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) ∅ q29 :);
                         have q36 := (Plot.app q34 (Plot.app (Plot.app (lx q29) q35) q31) :); have q37 := (@legal_auto _ _ _ (Scale.instAllLegalR G) (-1) q29 :); (Plot.app q36 q37 :)
                       have q39 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G)
                         (fun i_1 => Flag.excess (X {i} i_1) (X ∅ i_1) (-1)) q38
                       have q40 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q20) (fun i_1 => Flag.excess (X {i} i_1) (X ∅ i_1) (-1)) q39
                       have q41 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q26 q27 _ (@instSupportSupp (Sea A) q20)
                       have q42 := @Scale.instIsStrictOrderedRingR G
                       exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q28 (Sums.mul_left _ (prints g) q40) True.intro q0)); intro; exact fl.excess ..
    have e : prints g * (ex (X {i}) (X ∅) 1 - 2*bill g X ∅ {i} ∅) ≤ ex (Y {i}) (Y ∅) 1 := by
      have v := twins (lx := by exact fun I => Plot.app (ly I) (legal_auto {i} I)) (ly := by exact fun I => Plot.app (ly I) (legal_auto ∅ I)) (Y {i}) (Y ∅) 1
      rw [nest_dim,dist] at v
      linarith only [z,v,congrArg (prints g * ·) (twins (lx := by exact fun I => Plot.app (lx I) (legal_auto {i} I)) (ly := by exact fun I => Plot.app (lx I) (legal_auto ∅ I)) (X {i}) (X ∅) 1)]
    have n : 0 ≤ ex (X {i}) (X ∅) 1 := ex_nn (lx := by exact fun I => Plot.app (lx I) (legal_auto {i} I)) (ly := by exact fun I => Plot.app (lx I) (legal_auto ∅ I)) _
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _
     have q2 := @Loud._proof_1 _ qi1
     have q3 := @tape_nonempty A Reed
     let q4 : (NSA.Obj.El (HFinset A)) := {i}
     let q5 : (NSA.Obj.El (HFinset A)) := ∅
     let q6 := ex (Y q4) (Y q5) 1
     let q8 := Scale.v (QS 0)
     have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q11 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
     let q12 := Tropic.Step.one q11
     let q13 := Scale.R.val q6
     let q14 := q13 / Scale.R.val (prints g * m)
     let q16 := Scale.R.val (prints g)
     have q18 := @instHFiniteProdObj _ _ (instHFiniteHFin chunks) (instHFiniteHFin height)
     have q19 := @instHFiniteProdObj _ _ q18 (instHFiniteHFin extent)
     have q20 := @instAirOfSmallRoot _ (@instSmallRootOfLocTier _ qi1)
     have q21 := @instHFiniteOfTestable _ (@instTestableOfAir _ q20)
     have q22 := @instHFiniteArr _ _ q21 (@instHFiniteFixedOfFinite _ Bool.instFinite)
     have q23 := @instHFiniteArr _ _ q19 q22
     let q24 := ex (X q4) (X q5) 1
     have q25 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q26 := bill g X q5 q4 q5
     let q27 := 2 * q26
     let q28 := q16 * Scale.R.val (q24 - q27)
     let q29 := Tropic.Op.inv q11 (Scale.R.val m)
     let q30 := ex (X q4) (X q5) 1
     let q31 := Scale.R.val q30
     let q32 := q31 / Scale.R.val m
     let q33 := Scale.R.val q24 - Scale.R.val q27
     let q34 := Scale.R.val q26
     let q35 := Tropic.Step.cost q11 q8
     let q36 := q34 / Scale.R.val m
     let q37 := @Tropic.Basis.mk q11 (nat_lit 25) (@Tropic.fork q11 (nat_lit 10) (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q14) fun h => q12) (Tropic.fork q11 2 (fun h => q16) (Tropic.fork q11 3 (fun h =>
       Scale.R.val m) fun h => q16 * Scale.R.val m))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => Tropic.Op.inv q11 (q16 * Scale.R.val m)) (Tropic.fork q11 6 (fun h => q13) fun h => q29)) (Tropic.fork q11 8 (fun h => q31)
       (Tropic.fork q11 9 (fun h => q32) fun h => q33)))) (@Tropic.fork q11 (nat_lit 15) (@Tropic.fork q11 (nat_lit 12) (Tropic.fork q11 11 (fun h => q28) fun h => Tropic.Op.sub q11 q28 q13) (@Tropic.fork q11 (nat_lit 13) (fun h =>
       Tropic.Op.sub q11 q12 q16) (@Tropic.fork q11 (nat_lit 14) (fun (x73 : ℕ) => @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) q34) (fun h => q34)))) (Tropic.fork q11 18
       (Tropic.fork q11 16 (fun h => q35) (Tropic.fork q11 17 (fun h => q36) fun h => q8)) (Tropic.fork q11 19 (fun h => Q 509999960) (Tropic.fork q11 20 (fun h => 2) fun h => Tropic.Op.sub q11 2 q8)))))
     have q38 := Tropic.spot_intro q11 q37 12 (Tropic.Op.sub q11 q28 q13) 25 rfl rfl
     have q39 := @Iff.mp (Scale.R.val (prints g * (q24 - q27)) ≤ Scale.R.val (ex (Y q4) (Y q5) 1)) (Tropic.Good q11 true true (Tropic.Op.sub q11 q28 q13)) (Tropic.Op.leSub q11 q28 q13) (@Iff.mp _ _ (@RTrop.le G _ _) e)
     have q45 := Tropic.spot_intro q11 q37 13 (Tropic.Op.sub q11 q12 q16) 25 rfl rfl
     have q46 := @Iff.mp (@LE.le (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) q16) (Tropic.Good q11 true true (Tropic.Op.sub q11 q12 q16)) (Tropic.Op.leSub q11 q12 q16) (Iff.mp (@RTrop.le G 1 (prints g)) (Float.one fl))
     have q50 := fun (q43 : ¬Tropic.Promo q11 true q12 q16) => have q44 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q37 2 q16 25 rfl rfl) q43 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 25 2))) q44 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q45 q46) :); have q48 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q37 _ q12 _ (@Tropic.Lin.radd q11 q37 _ _
       (@Tropic.spot_intro q11 q37 13 _ 25 rfl rfl) q16 _ (@Tropic.spot_intro q11 q37 2 q16 25 rfl rfl) q12 _ (Tropic.spot_intro q11 q37 1 q12 25 rfl rfl) (@Tropic.Op.subRow q11 q12 q16))) _ q47 :);
       (Tropic.Lin.finish q11 q37 true q12 true (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.spot_intro q11 q37 1 q12 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.spot
          (Nat.pow 25 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13))))) q48 0
          (@Tropic.checked q11 q37 _ 25 rfl rfl) (Tropic.Step.pos_one q11) :)
     have q51 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q50)
     have q52 := @Nat.le_of_ble_eq_true (Nat.succ 0) 509999960 rfl
     have q53 := @Iff.mp _ (¬Tropic.Cmp q11 (Q 0) (Q 509999960) q12) (@Iff.refl _) (Q_gap q52)
     let q54 := Scale.v (QS 509999960)
     have q55 := Tropic.Step.cmp_link q11 q54 (Q 509999960) q12 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q53)
     let q56 := Tropic.Step.two q11
     have q58 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q11 q37 _ _ (@Tropic.spot_intro q11 q37 14 _ 25 rfl rfl) q34 _ (@Tropic.spot_intro q11 q37 15 q34 25 rfl rfl) 1 2 (@Tropic.Op.scaleMul q11 _ q34 _ 1 2 rfl
       (@Tropic.Op.castRow q11 2)))
     have q59 := Tropic.Lin.rzPlus _ _ _ q58 _ (@Tropic.Lin.radd q11 q37 q33 _ (@Tropic.spot_intro q11 q37 10 q33 25 rfl rfl) _ _ (@Tropic.spot_intro q11 q37 14 _ 25 rfl rfl) q31 _ (Tropic.spot_intro q11 q37 8 q31 25 rfl rfl)
       (@Tropic.Op.subRow q11 q31 _))
     have q61 := Tropic.spot_intro q11 q37 19 (Q 509999960) 25 rfl rfl
     let q62 := Tropic.Mag.join q11 (Q 0) q54
     have q63 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q11 q62)
     have q64 := Tropic.Mag.weak _ _ _ _ _ _ q61 _ _ (Tropic.spot_intro q11 q37 1 q12 25 rfl rfl) (And.right (QS_cmp 509999960)) (Tropic.Step.cmp_z _ _ _ _ q53) q63
     have q65 := Tropic.checked q11 q37 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 25 19))))) 25 rfl rfl
     have q66 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q37 1 q12 25 rfl rfl) _ _ q61 q53 q55 _ q64 q65
     have q67 := @Iff.mp _ (¬Tropic.Cmp q11 q54 q12 q36) (@Iff.refl _) (loss q4 q5)
     have q71 := fun (q69 : ¬Tropic.Cmp q11 q8 q12 q32) => @Iff.mp _ (¬¬Grow q8 1 (Scale.R.val (q30 / m))) (@Iff.refl _) (loud i) (@Iff.mpr _ _ (@Iff.refl _) q69)
     have q74 := fun (q68 : Tropic.Good q11 false false q31) => have q72 := (Tropic.Step.prod_left q11 q31 q29 q32 (Tropic.Op.divRow q11 q31 (Scale.R.val m)) q68 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q71) q55 q72 :)
     have q77 := Tropic.Op.ltNot q11 (Tropic.Step.zero q11) (Scale.R.val m)
     have q78 := Iff.mp (@RTrop.lt G 0 m) (@Surf.pos _ _ _ _ _ qi1 _ _ _ _ h)
     have q80 := fun (q76 : Tropic.Good q11 false false q29) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val m)) (¬Tropic.Good q11 true true (Scale.R.val m)) q77 q78 (@Iff.mp _ _
       (@Tropic.Step.inv_good q11 _ q29 rfl _ _) (@Tropic.Step.of_zero q11 q29 _ q76))
     have q82 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q11 q37 1 q12 25 rfl rfl)
     have q83 := Tropic.Mag.ofUnit _ _ q62 _ (Tropic.Mag.negUnit _ _ _ q82)
     have q85 := Tropic.Mag.ofUnit _ _ q54 _ (Tropic.Mag.negUnit _ _ _ q82)
     have q88 := fun (q86 : Tropic.Good q11 false false q35) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q86)
     have q100 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzPlus q11 q37 _ (@Tropic.Lin.rscale q11 q37 _ _ (@Tropic.spot_intro q11 q37 20 _ 25 rfl rfl) q12 _ (Tropic.spot_intro q11 q37 1 q12 25 rfl rfl) 1 2
       (@Tropic.Op.castRow q11 2)) _ (@Tropic.Lin.radd q11 q37 _ _ (@Tropic.spot_intro q11 q37 21 _ 25 rfl rfl) q8 _ (Tropic.spot_intro q11 q37 18 q8 25 rfl rfl) _ _ (@Tropic.spot_intro q11 q37 20 _ 25 rfl rfl)
       (@Tropic.Op.subRow q11 _ q8)))
     have q102 := Tropic.spot_intro q11 q37 21 (Tropic.Op.sub q11 2 q8) 25 rfl rfl
     have q103 := @Iff.mp _ (Tropic.Good q11 true true (Tropic.Op.sub q11 2 q8)) (Tropic.Op.leSub q11 2 q8) (Scale.two_le (QS 0))
     have q106 := fun (q99 : ¬Tropic.Promo q11 true q12 q8) => have q101 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q37 18 q8 25 rfl rfl) q99 :); have q104 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 25 18))) q101 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 21))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q102 q103) :);
       (Tropic.Lin.finish q11 q37 true q12 true (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.spot_intro q11 q37 1 q12 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 20)) 1)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 21)) (Tropic.Pack.spot (Nat.pow 25 18))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 25 20))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 21))))) (Tropic.Lin.plus _ _ _ _ _ q100 _ q104) 1 (@Tropic.checked q11 q37 _ 25 rfl rfl)
          (Tropic.Step.pos_one q11) :)
     have q107 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q106)
     have q108 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q11 q62)
     have q109 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q37 18 q8 25 rfl rfl) _ _ (Tropic.spot_intro q11 q37 1 q12 25 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q56 _ _ q107 q55) q108
     have q119 := fun (q60 : Tropic.Promo q11 true q31 q34) => have q75 := (Tropic.Step.cmp_link _ q56 _ _ (Tropic.Step.promo_cmp _ _ _ _ q60) q74 :); have q81 := (Tropic.Step.prod_nz _ q34 _ q36 (Tropic.Op.divRow q11 q34
       (Scale.R.val m)) q75 q80 :); have q93 := (Tropic.Mag.ofUnit _ _ q54 _ (@Tropic.Mag.negUnit q11 q37 _ (@Tropic.Mag.ofMul q11 q37 q34 _ (Tropic.spot_intro q11 q37 15 q34 25 rfl rfl) q29 _
       (@Tropic.spot_intro q11 q37 7 q29 25 rfl rfl) q36 _ (Tropic.spot_intro q11 q37 17 q36 25 rfl rfl) (Tropic.Op.divRow q11 q34 (Scale.R.val m)) q81)) :); have q94 := (Tropic.Mag.weak _ _ _ q56 _ _
       (Tropic.spot_intro q11 q37 8 q31 25 rfl rfl) _ _ (Tropic.spot_intro q11 q37 15 q34 25 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q60) q74 (Tropic.Mag.twoMark q11 q54) :); have q97 := (fun (q84 : Tropic.Cmp q11 q56 q35 q12) =>
       have q89 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q37 16 q35 25 rfl rfl) _ _ (Tropic.spot_intro q11 q37 1 q12 25 rfl rfl) q84 q88 (Tropic.Mag.twoMark q11 q54) :); have q90 := (Tropic.Mag.forceMark _ _ _ _ _
       (Tropic.spot_intro q11 q37 16 q35 25 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q85 _ q89) (@Tropic.checked q11 q37 _ 25 rfl rfl) :); have q91 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q37 1 q12 25 rfl rfl) _ _
       (Tropic.spot_intro q11 q37 9 q32 25 rfl rfl) (Classical.byContradiction q71) q55 q90 :); have q92 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q37 q54 _ (@Tropic.Mag.ofMul q11 q37 q31 _
       (Tropic.spot_intro q11 q37 8 q31 25 rfl rfl) q29 _ (@Tropic.spot_intro q11 q37 7 q29 25 rfl rfl) q32 _ (Tropic.spot_intro q11 q37 9 q32 25 rfl rfl) (Tropic.Op.divRow q11 q31 (Scale.R.val m)) (@Tropic.Step.cmp_link q11 q8 q12 q32
       (Classical.byContradiction q71) q55))) _ q91 :); have q95 := (Tropic.Mag.plus _ _ _ _ q92 _ (Tropic.Mag.plus _ _ _ _ q93 _ q94) :); have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q37 17 q36 25 rfl rfl) _ _
       (Tropic.spot_intro q11 q37 1 q12 25 rfl rfl) q67 q81 _ q95 (@Tropic.checked q11 q37 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q96 :) :); have q98 := (Tropic.Mag.weak _ _ _ q56 _ _ (Tropic.spot_intro q11 q37 16 q35 25 rfl rfl) _ _
       (Tropic.spot_intro q11 q37 18 q8 25 rfl rfl) (Tropic.Step.cost_ub _ _ q97) q88 (Tropic.Mag.twoMark q11 q62) :); have q110 := (Tropic.Mag.plus _ _ _ _ q83 _ (Tropic.Mag.plus _ _ _ _ q98 _ q109) :);
       have q111 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q11 q37 16 q35 25 rfl rfl) _ q110 (@Tropic.checked q11 q37 _ 25 rfl rfl) :); have q112 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q37 1 q12 25 rfl rfl) _ _
       (Tropic.spot_intro q11 q37 9 q32 25 rfl rfl) (Classical.byContradiction q71) q55 q111 :); have q113 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q37 q62 _ (@Tropic.Mag.ofMul q11 q37 q31 _
       (Tropic.spot_intro q11 q37 8 q31 25 rfl rfl) q29 _ (@Tropic.spot_intro q11 q37 7 q29 25 rfl rfl) q32 _ (@Tropic.spot_intro q11 q37 9 q32 25 rfl rfl) (Tropic.Op.divRow q11 q31 (Scale.R.val m)) (@Tropic.Step.cmp_link q11 q8 q12 q32
       (Classical.byContradiction q71) q55))) _ q112 :); have q114 := (Tropic.Mag.ofUnit _ _ q62 _ (@Tropic.Mag.negUnit q11 q37 _ (@Tropic.Mag.ofMul q11 q37 q34 _ (Tropic.spot_intro q11 q37 15 q34 25 rfl rfl) q29 _
       (@Tropic.spot_intro q11 q37 7 q29 25 rfl rfl) q36 _ (Tropic.spot_intro q11 q37 17 q36 25 rfl rfl) (Tropic.Op.divRow q11 q34 (Scale.R.val m)) q81)) :); have q115 := (Tropic.Mag.weak _ _ _ q56 _ _
       (Tropic.spot_intro q11 q37 8 q31 25 rfl rfl) _ _ (Tropic.spot_intro q11 q37 15 q34 25 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q60) q74 (Tropic.Mag.twoMark q11 q62) :); have q116 := (Tropic.Mag.plus _ _ _ _ q113 _
       (Tropic.Mag.plus _ _ _ _ q114 _ q115) :); have q117 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q37 17 q36 25 rfl rfl) _ _ (Tropic.spot_intro q11 q37 1 q12 25 rfl rfl) q67 q81 _ q116
       (@Tropic.checked q11 q37 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q66 q117) :)
     have q120 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q37 15 q34 25 rfl rfl) q119
     have q121 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 15))) q120 2
     have q126 := @Iff.mp _ (Tropic.Good q11 true false q31) (@RTrop.le G 0 q24) n
     have q129 := fun (q125 : Tropic.Good q11 true true q31) => have q127 := (Tropic.Step.prod_left q11 q31 q29 q32 (Tropic.Op.divRow q11 q31 (Scale.R.val m)) (Tropic.Step.sign_zero _ _ q126 q125) :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q71) q55 q127 :)
     have q131 := fun (q57 : ¬Tropic.Promo q11 true q31 q33) => have q122 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q37 10 q33 25 rfl rfl) q57 :); have q123 := (Tropic.Lin.plus _ _ _ _ _ q121 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 25 10))) q122 :); have q124 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q31 _ q59) _ q123 :);
       (Tropic.Lin.finish q11 q37 true q31 true (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.spot_intro q11 q37 8 q31 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
          (Nat.pow 25 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 15)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 14))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 25 8))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 15))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))) q124 0
          (@Tropic.checked q11 q37 _ 25 rfl rfl) q129 :)
     have q132 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q131)
     have q135 := fun (q133 : ¬Tropic.Good q11 true false q16) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q50) (Tropic.Step.sign_cover _ _ q133)
     have q138 := fun (q136 : ¬Tropic.Good q11 true false q33) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q131) (Tropic.Step.sign_cover _ _ q136)
     have q139 := Tropic.Step.prod_sign q11 q16 q33 q28 rfl false false (Classical.byContradiction q135) (Classical.byContradiction q138)
     have q141 := fun (q42 : Tropic.Good q11 true true q28) => Tropic.Step.prod_nz q11 q16 q33 q28 rfl (Tropic.Step.cmp_link _ q56 _ _ q51 q55) (Tropic.Step.cmp_link _ q56 _ _ q132 q74) (Tropic.Step.sign_zero _ _ q139 q42)
     have q143 := fun (q17 : ¬Tropic.Promo q11 true q28 q13) => have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) (@Tropic.Lin.ofNotPromo q11 _ q28 _ q13 _
       (@Tropic.spot_intro q11 _ 6 q13 25 rfl rfl) q17) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Lin.ofGood _ _ _ q28 _ _ _ q38 q39) :); have q41 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 _ _ q28 _
       (@Tropic.Lin.radd q11 _ _ _ (@Tropic.spot_intro q11 _ 12 _ 25 rfl rfl) q13 _ (@Tropic.spot_intro q11 _ 6 q13 25 rfl rfl) q28 _ (@Tropic.spot_intro q11 _ 11 q28 25 rfl rfl) (@Tropic.Op.subRow q11 q28 q13))) _ q40 :);
       (Tropic.Lin.finish q11 q37 true q28 true (Tropic.Pack.spot (Nat.pow 25 11)) (@Tropic.spot_intro q11 _ 11 q28 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot
          (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))))) q41 0
          (@Tropic.checked q11 q37 _ 25 rfl rfl) q141 :)
     have q144 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q143)
     have q145 := Tropic.Step.prod_nz q11 q16 q33 q28 rfl (Tropic.Step.cmp_link _ q56 _ _ q51 q55) (Tropic.Step.cmp_link _ q56 _ _ q132 q74)
     have q148 := Tropic.Step.inv_good q11 (Scale.R.val m) q29 rfl true true
     have q149 := Tropic.Step.inv_good q11 (Scale.R.val m) q29 rfl false false
     have q152 := fun (q147 : Tropic.Good q11 false false (Scale.R.val m)) => have q150 := (Iff.mp q148 (Tropic.Step.of_zero _ _ true (Iff.mpr q149 q147)) :);
       (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val m)) (¬Tropic.Good q11 true true (Scale.R.val m)) q77 q78 q150 :)
     have q154 := fun (q146 : Tropic.Good q11 false false (Tropic.Op.inv q11 (q16 * Scale.R.val m))) => Tropic.Step.prod_nz q11 q16 (Scale.R.val m) (q16 * Scale.R.val m) rfl (Tropic.Step.cmp_link _ q56 _ _ q51 q55) q152 (@Iff.mp _ _
       (@Tropic.Step.inv_good q11 _ _ rfl _ _) q146)
     have q155 := Tropic.Step.prod_nz q11 q13 (Tropic.Op.inv q11 (q16 * Scale.R.val m)) q14 (Tropic.Op.divRow q11 q13 (q16 * Scale.R.val m)) (Tropic.Step.cmp_link _ q56 _ _ q144 q145) q154
     have q156 := Tropic.Mag.ofUnit _ _ q8 _ (@Tropic.Mag.ofInv q11 q37 _ _ (@Tropic.spot_intro q11 q37 4 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q11 q37 5 _ 25 rfl rfl) rfl (@Tropic.Step.prod_nz q11 q16 _ _ rfl
       (Tropic.Step.cmp_link _ q56 _ _ q51 q55) q152))
     have q157 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q37 q8 _ (@Tropic.Mag.ofMul q11 q37 q16 _ (Tropic.spot_intro q11 q37 2 q16 25 rfl rfl) _ _ (@Tropic.spot_intro q11 q37 3 _ 25 rfl rfl) _ _
       (@Tropic.spot_intro q11 q37 4 _ 25 rfl rfl) rfl (@Tropic.Step.prod_nz q11 q16 _ _ rfl (Tropic.Step.cmp_link _ q56 _ _ q51 q55) q152))) _ q156
     have q158 := Tropic.Mag.ofUnit _ _ q8 _ (@Tropic.Mag.negUnit q11 q37 _ (@Tropic.Mag.ofMul q11 q37 q13 _ (@Tropic.spot_intro q11 q37 6 q13 25 rfl rfl) _ _ (@Tropic.spot_intro q11 q37 5 _ 25 rfl rfl) q14 _
       (@Tropic.spot_intro q11 q37 0 q14 25 rfl rfl) (Tropic.Op.divRow q11 q13 (q16 * Scale.R.val m)) q155))
     have q159 := Tropic.spot_intro q11 q37 3 (Scale.R.val m) 25 rfl rfl
     have q160 := Tropic.Mag.ofInv _ _ _ _ q159 _ _ (Tropic.spot_intro q11 q37 7 q29 25 rfl rfl) rfl q152
     have q161 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q160)
     have q162 := Tropic.Mag.plus _ _ _ _ q157 _ (Tropic.Mag.plus _ _ _ _ q158 _ q161)
     have q163 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q37 1 q12 25 rfl rfl) _ _ (Tropic.spot_intro q11 q37 9 q32 25 rfl rfl) (Classical.byContradiction q71) q55 (Tropic.Mag.rootMark q11 q8)
     have q164 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q37 q8 _ (@Tropic.Mag.ofMul q11 q37 q31 _ (Tropic.spot_intro q11 q37 8 q31 25 rfl rfl) q29 _ (Tropic.spot_intro q11 q37 7 q29 25 rfl rfl) q32 _
       (Tropic.spot_intro q11 q37 9 q32 25 rfl rfl) (Tropic.Op.divRow q11 q31 (Scale.R.val m)) (@Tropic.Step.cmp_link q11 q8 q12 q32 (Classical.byContradiction q71) q55))) _ q163
     have q165 := Tropic.Mag.ofUnit _ _ q8 _ (@Tropic.Mag.negUnit q11 q37 _ (@Tropic.Mag.ofMul q11 q37 q16 _ (Tropic.spot_intro q11 q37 2 q16 25 rfl rfl) q33 _ (Tropic.spot_intro q11 q37 10 q33 25 rfl rfl) q28 _
       (@Tropic.spot_intro q11 q37 11 q28 25 rfl rfl) rfl q145))
     have q166 := Tropic.Mag.plus _ _ _ _ q165 _ (@Tropic.Mag.plus q11 q37 q8 _ (@Tropic.Mag.weak q11 q37 q8 q56 q31 _ (Tropic.spot_intro q11 q37 8 q31 25 rfl rfl) q33 _ (Tropic.spot_intro q11 q37 10 q33 25 rfl rfl) q132 q74
       (@Tropic.Mag.twoMark q11 q8)) _ (@Tropic.Mag.weak q11 q37 q8 q56 q28 _ (@Tropic.spot_intro q11 q37 11 q28 25 rfl rfl) q13 _ (@Tropic.spot_intro q11 q37 6 q13 25 rfl rfl) q144 q145 (@Tropic.Mag.twoMark q11 q8)))
     have q167 := Tropic.Mag.plus _ _ _ _ q162 _ (Tropic.Mag.plus _ _ _ _ q164 _ q166)
     have q169 := fun (q1 : ¬¬Small (QS 0) (prints g * m) q6) => have q9 := (fun (q7 : ¬¬Grow q8 1 (Scale.R.val (q6 / (prints g * m)))) => q1 (@Iff.mpr _ _ (@Iff.refl _) q7) :); have q15 := (@Iff.mp _ (¬Tropic.Cmp q11 q8 q12 q14)
       (@Iff.refl _) (Classical.byContradiction q9) :); have q168 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 25 rfl rfl) q15 q155 _ q167
       (@Tropic.checked q11 q37 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q168 :)
     exact Classical.byContradiction q169)
  · intro x; unfold Y; rw [hp,← gh]; exact nest_pivot _ _ d
