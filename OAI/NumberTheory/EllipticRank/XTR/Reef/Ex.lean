-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Surf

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

variable {I : NSA.Obj.{0}} [Testable I] [Nonempty I]

theorem legal_ex : Legal (fun V : C.Obj => @ex G κ C V I _ _) := by unfold ex; exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app
                                                                      (Plot.app (Plot.app (legal_ravg J_3) (legal_auto I J_3)) (plot_proof fun i => ‹Testable I›)) (plot_proof fun i => instHFiniteOfTestable)) (plot_proof fun i => ‹Nonempty
                                                                      (NSA.Obj.El I)›)) (plot_fun fun J_4 r_3 x_4 a => Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_excess J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app
  (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app
  (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) ‹Plot x_4›)) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
  (legal_ieval_const r_3 J_4) (plot_id J_4)))) ‹Plot x_4›)) (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))

theorem excess_zero (X Y : V.Flag) : X.excess Y 0 = e X Y := by
  unfold Flag.excess e; (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → max (x + -0 - y) 0 ^ 2 + max (y + -0 - x) 0 ^ 2 = (x - y) ^ 2 from (by
                            set_option backward.isDefEq.respectTransparency false in
                            have q1 := Stage.Eval.tail (@Stage.Eval.x G κ C V X Y (stageOf X Y)) (@Stage.Eval.y G κ C V X Y (stageOf X Y)) (Stage.Scalar.neg (@Stage.scalar_default G 0))
                            have q2 := Stage.Eval.tail (@Stage.Eval.y G κ C V X Y (stageOf X Y)) (@Stage.Eval.x G κ C V X Y (stageOf X Y)) (Stage.Scalar.neg (@Stage.scalar_default G 0))
                            have q3 := Stage.Eval.d (@Stage.Eval.x G κ C V X Y (stageOf X Y)) (@Stage.Eval.y G κ C V X Y (stageOf X Y))
                            have q4 := @id (∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → @Eq (NSA.Obj.El (fixed ℝ)) (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
                              (fixed ℝ)) _ (@HPow.hPow (NSA.Obj.El (fixed ℝ)) ℕ (NSA.Obj.El (fixed ℝ)) _ (@max (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd
                              (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ x (@Neg.neg (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0))) y) 0) 2) (@HPow.hPow (NSA.Obj.El (fixed ℝ)) ℕ (NSA.Obj.El (fixed ℝ)) _ (@max
                              (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ y (@Neg.neg
                              (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0))) x) 0) 2)) ((x - y) ^ 2) :) q0
                            exact Stage.finish _ (Stage.eq (Stage.Val.add q1 q2) q3) q4)); intro; intros; rw [neg_zero]; (set_option backward.isDefEq.respectTransparency false in
                                                                                                                          rename_i qi1 qi2 _ _
                                                                                                                          let q2 := fixed ℝ
                                                                                                                          let q3 := qi1 + 0 - qi2
                                                                                                                          let q4 := max q3 0
                                                                                                                          let q5 := qi2 + 0 - qi1
                                                                                                                          let q6 := max q5 0
                                                                                                                          let q7 := q4 ^ 2 + q6 ^ 2
                                                                                                                          let q8 := (qi1 - qi2) ^ 2
                                                                                                                          have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                                          let q11 : (Cash.Proof.Setup (NSA.Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q10 }
                                                                                                                          let q12 := Cash.Proof.pre qi2 1 Cash.Proof.eps
                                                                                                                          have q13 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q11 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                          have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q11 qi2) q13
                                                                                                                          let q15 := Cash.Proof.pre qi1 1 Cash.Proof.eps
                                                                                                                          let q16 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
                                                                                                                          let q17 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                                                                                                                          have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q11 qi1) q14 (@Cash.Proof.aj
                                                                                                                            (NSA.Obj.El q2) q11 q16 q17)
                                                                                                                          have q19 := @Cash.Proof.epsL (NSA.Obj.El q2) q11 Cash.Proof.eps
                                                                                                                          have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB qi1 _ _ _ 1 1 q19) rfl
                                                                                                                          have q21 := Cash.Proof.preL qi1 _ _ _ 1 (@Cash.Proof.epsL (NSA.Obj.El q2) q11 q12)
                                                                                                                          have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q21 rfl
                                                                                                                          have q23 := Cash.Proof.mulR _ _ _ _ _ _ q20 q22 (@Cash.Proof.aj _ _ _ _)
                                                                                                                          have q24 := Cash.Proof.preR qi1 _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El q2) q11 q12)
                                                                                                                          have q25 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q24 rfl
                                                                                                                          have q26 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB qi2 _ _ _ 1 1 q19) rfl
                                                                                                                          have q27 := Cash.Proof.mulR _ _ _ _ _ _ q25 q26 (@Cash.Proof.ajs _ _ _ _)
                                                                                                                          let q28 := Cash.Proof.pre qi1 2 Cash.Proof.eps
                                                                                                                          let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
                                                                                                                          let q30 := Cash.Proof.pre qi2 2 Cash.Proof.eps
                                                                                                                          let q31 := Cash.Proof.leaf ⟨1, 0, 0⟩ q30
                                                                                                                          let q32 := Cash.Proof.pre qi1 1 q12
                                                                                                                          have q33 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q11 q32 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                                                          have q34 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q11 q29 q31) q33 (@Cash.Proof.aj _ _ _ _)
                                                                                                                          have q35 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ q11 _ _ q18)
                                                                                                                            (Cash.Proof.mulL _ _ _ _ _ _ q23 q27 q34)
                                                                                                                          have q36 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q11 q4)
                                                                                                                          have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q4 _ _ _ 1 1 q19) rfl
                                                                                                                          have q38 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q11 q6)
                                                                                                                          have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q6 _ _ _ 1 1 q19) rfl
                                                                                                                          let q40 := Cash.Proof.pre q4 2 Cash.Proof.eps
                                                                                                                          let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ q40
                                                                                                                          let q42 := Cash.Proof.pre q6 2 Cash.Proof.eps
                                                                                                                          let q43 := Cash.Proof.leaf ⟨1, 0, 0⟩ q42
                                                                                                                          have q44 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q36 q37) (Cash.Proof.powDouble _ _ _ _ q38 q39)
                                                                                                                            (@Cash.Proof.ajs (NSA.Obj.El q2) q11 q41 q43)
                                                                                                                          have q45 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q11 q42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                          have q46 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q11 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                          have q47 := Cash.Proof.both _ _ _ _ _ _ _ q45 q46 (@Cash.Proof.azl (NSA.Obj.El q2) q11 Cash.Proof.z)
                                                                                                                          have q48 := Cash.Proof.normSub _ _ _ _ _ q35 (Cash.Proof.normNeg _ _ _ q44 q47) (@Cash.Proof.left0 _ _ _ _ _ _ _
                                                                                                                            (@Cash.Proof.both _ _ q29 q31 _ _ _ _ _ (@Cash.Proof.aj _ _ q29 _) (@Cash.Proof.ajs _ _ q31 _)
                                                                                                                            (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ _))
                                                                                                                          have q49 := fun (q9 : Cash.Proof.cmp Cash.Proof.Kind.gt q7 q8) => Cash.Proof.certify _ _ _ _ q48 q9
                                                                                                                          have q51 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q11 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                          have q52 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q11 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                          have q53 := Cash.Proof.both _ _ _ _ _ _ _ q51 q52 (@Cash.Proof.azl (NSA.Obj.El q2) q11 Cash.Proof.z)
                                                                                                                          have q54 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q11 q32 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                                                          have q55 := Cash.Proof.both _ _ _ _ _ _ _ q53 q54 (@Cash.Proof.azl (NSA.Obj.El q2) q11 Cash.Proof.z)
                                                                                                                          have q56 := Cash.Proof.normSub _ _ _ _ _ q44 (Cash.Proof.normNeg _ _ _ q35 q55) (@Cash.Proof.right0 _ _ _ _ _ _ _
                                                                                                                            (@Cash.Proof.both _ _ q43 q41 _ _ _ _ _ (@Cash.Proof.ajs _ _ q43 _) (@Cash.Proof.aj _ _ q41 _)
                                                                                                                            (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ _))
                                                                                                                          have q57 := fun (q50 : Cash.Proof.cmp Cash.Proof.Kind.gt q8 q7) => Cash.Proof.certify _ _ _ _ q56 q50
                                                                                                                          let q59 := Cash.Proof.leaf ⟨0, 1, 0⟩ q42
                                                                                                                          let q60 := Cash.Proof.node q29 q59
                                                                                                                          let q61 := Cash.Proof.leaf ⟨0, 1, 0⟩ q40
                                                                                                                          let q62 := Cash.Proof.leaf ⟨0, 2, 0⟩ q32
                                                                                                                          have q64 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q11 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                          have q65 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q11 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                                          have q66 := Cash.Proof.both _ _ _ _ _ _ _ q64 q65 (@Cash.Proof.azl (NSA.Obj.El q2) q11 Cash.Proof.z)
                                                                                                                          have q67 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub _ _ _ qi2 q16 q17 _ (@Cash.Proof.normAdd _ _ qi1 _ q16 _ q16
                                                                                                                            (@Cash.Proof.normAtom (NSA.Obj.El q2) q11 qi1) (@Cash.Proof.normZero _ _) (@Cash.Proof.azr _ _ q16)) q14
                                                                                                                            (@Cash.Proof.aj (NSA.Obj.El q2) q11 q16 q17)) q66
                                                                                                                          have q68 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q11 q4) q67
                                                                                                                            (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                                                                                                                          have q69 := And.left (@Cash.Rules.max_rule (NSA.Obj.El q2) q11 q3 0)
                                                                                                                          have q70 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q68 q69
                                                                                                                          have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preB qi1 _ _ _ 1 1 q19) rfl
                                                                                                                          have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
                                                                                                                          have q73 := Cash.Proof.preR q4 _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El q2) q11 q15)
                                                                                                                          have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q73 rfl
                                                                                                                          let q75 := Cash.Proof.pre q4 1 q15
                                                                                                                          let q76 := Cash.Proof.leaf ⟨1, 0, 0⟩ q75
                                                                                                                          let q77 := Cash.Proof.leaf ⟨1, 0, 0⟩ q32
                                                                                                                          have q78 := Cash.Proof.mulR _ _ _ _ _ _ q74 q72 (@Cash.Proof.ajs (NSA.Obj.El q2) q11 q76 q77)
                                                                                                                          have q79 := Cash.Proof.mulR _ _ _ _ _ _ q71 q78 (@Cash.Proof.aj _ _ _ _)
                                                                                                                          have q80 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q24 rfl
                                                                                                                          have q81 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preB qi2 _ _ _ 1 1 q19) rfl
                                                                                                                          have q82 := Cash.Proof.preR q4 _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El q2) q11 q12)
                                                                                                                          have q83 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q82 rfl
                                                                                                                          let q84 := Cash.Proof.pre q4 1 q12
                                                                                                                          let q85 := Cash.Proof.leaf ⟨0, 1, 0⟩ q84
                                                                                                                          let q86 := Cash.Proof.leaf ⟨0, 1, 0⟩ q30
                                                                                                                          have q87 := Cash.Proof.mulR _ _ _ _ _ _ q83 q81 (@Cash.Proof.ajs (NSA.Obj.El q2) q11 q85 q86)
                                                                                                                          let q88 := Cash.Proof.node q86 q85
                                                                                                                          have q89 := Cash.Proof.mulR _ _ _ _ _ _ q80 q87 (@Cash.Proof.ajs (NSA.Obj.El q2) q11 q77 q88)
                                                                                                                          let q90 := Cash.Proof.leaf ⟨0, 1, 0⟩ q28
                                                                                                                          have q91 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q11 q32 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                                                          let q92 := Cash.Proof.leaf ⟨2, 0, 0⟩ q32
                                                                                                                          have q93 := Cash.Proof.left0 _ _ _ _ _ q91 (@Cash.Proof.aj (NSA.Obj.El q2) q11 q92 q76)
                                                                                                                          have q94 := @Cash.Proof.aj (NSA.Obj.El q2) q11 (Cash.Proof.node q90 q88) (Cash.Proof.node q92 q76)
                                                                                                                          have q95 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q11 q90 q88) q93 q94
                                                                                                                          have q97 := And.right (@Cash.Rules.max_rule (NSA.Obj.El q2) q11 q3 0)
                                                                                                                          have q98 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q4 _ _ _ _ (@Cash.Proof.normAtom
                                                                                                                            (NSA.Obj.El q2) q11 q4) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl
                                                                                                                            (NSA.Obj.El q2) q11 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) (And.left q97)
                                                                                                                          have q99 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL (NSA.Obj.El q2) q11 q15)
                                                                                                                          have q100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q99 rfl
                                                                                                                          have q101 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL (NSA.Obj.El q2) q11 q12)
                                                                                                                          have q102 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q101 rfl
                                                                                                                          let q103 := Cash.Proof.leaf ⟨1, 0, 0⟩ q84
                                                                                                                          have q104 := Cash.Proof.mulR _ _ _ _ _ _ q37 q102 (@Cash.Proof.aj (NSA.Obj.El q2) q11 q41 q103)
                                                                                                                          let q105 := Cash.Proof.leaf ⟨0, 1, 0⟩ q75
                                                                                                                          have q106 := @Cash.Proof.ajs (NSA.Obj.El q2) q11 q105 (Cash.Proof.node q41 q103)
                                                                                                                          have q107 := Cash.Proof.hmul _ _ _ _ _ q98 q70 (Cash.Proof.mulR _ _ _ _ _ _ q100 q104 q106)
                                                                                                                          have q108 := Cash.Proof.right0 _ _ _ _ _ q46 (@Cash.Proof.azl (NSA.Obj.El q2) q11 q31)
                                                                                                                          let q109 := Cash.Proof.node q31 q103
                                                                                                                          have q110 := @Cash.Proof.left0 (NSA.Obj.El q2) _ q41 q103 (Cash.Proof.node q61 q31) q31 q109 q108 (@Cash.Proof.aj
                                                                                                                            (NSA.Obj.El q2) q11 q31 q103)
                                                                                                                          have q111 := Cash.Proof.right1 _ _ _ _ _ q110 (@Cash.Proof.aj (NSA.Obj.El q2) q11 q60 q109)
                                                                                                                          let q112 := Cash.Proof.node q62 q105
                                                                                                                          have q113 := @Cash.Proof.aj (NSA.Obj.El q2) q11 (Cash.Proof.node q60 q109) q112
                                                                                                                          have q114 := Cash.Proof.both _ _ _ _ _ _ _ q111 (@Cash.Proof.ajs (NSA.Obj.El q2) q11 q105 q62) q113
                                                                                                                          have q116 := Cash.Proof.right1 _ _ _ _ _ q45 (@Cash.Proof.azr (NSA.Obj.El q2) q11 q29)
                                                                                                                          have q117 := @Cash.Proof.right0 (NSA.Obj.El q2) _ q60 q109 q43 q29 (Cash.Proof.node q29 q109) q116 (@Cash.Proof.aj
                                                                                                                            (NSA.Obj.El q2) q11 q29 q109)
                                                                                                                          have q118 := @Cash.Proof.aj (NSA.Obj.El q2) q11 (Cash.Proof.node q29 q109) q112
                                                                                                                          have q120 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q11 q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                                          have q121 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q11 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                                          have q122 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q11 q84 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                                          have q123 := @Cash.Proof.both (NSA.Obj.El q2) _ q86 q85 q31 q103 Cash.Proof.z Cash.Proof.z Cash.Proof.z q121 q122
                                                                                                                            (@Cash.Proof.azl (NSA.Obj.El q2) q11 Cash.Proof.z)
                                                                                                                          have q124 := @Cash.Proof.both (NSA.Obj.El q2) _ q90 q88 q29 q109 Cash.Proof.z Cash.Proof.z Cash.Proof.z q120 q123
                                                                                                                            (@Cash.Proof.azl (NSA.Obj.El q2) q11 Cash.Proof.z)
                                                                                                                          have q125 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q11 q32 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                                                          have q126 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q11 q75 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                          have q127 := @Cash.Proof.both (NSA.Obj.El q2) _ q92 q76 q62 q105 Cash.Proof.z Cash.Proof.z Cash.Proof.z q125 q126
                                                                                                                            (@Cash.Proof.azl (NSA.Obj.El q2) q11 Cash.Proof.z)
                                                                                                                          have q128 := @Cash.Proof.both (NSA.Obj.El q2) _ (Cash.Proof.node q90 q88) (Cash.Proof.node q92 q76)
                                                                                                                            (Cash.Proof.node q29 q109) q112 Cash.Proof.z Cash.Proof.z Cash.Proof.z q124 q127 (@Cash.Proof.azl
                                                                                                                            (NSA.Obj.El q2) q11 Cash.Proof.z)
                                                                                                                          have q132 := Cash.Proof.preR q6 _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El q2) q11 q15)
                                                                                                                          have q133 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q132 rfl
                                                                                                                          let q134 := Cash.Proof.pre q6 1 q15
                                                                                                                          let q135 := Cash.Proof.leaf ⟨1, 0, 0⟩ q134
                                                                                                                          have q136 := Cash.Proof.mulR _ _ _ _ _ _ q20 q133 (@Cash.Proof.aj (NSA.Obj.El q2) q11 q29 q135)
                                                                                                                          have q137 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL (NSA.Obj.El q2) q11 q15)
                                                                                                                          have q138 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q137 rfl
                                                                                                                          have q139 := Cash.Proof.mulR _ _ _ _ _ _ q138 q39 (@Cash.Proof.ajs (NSA.Obj.El q2) q11 q135 q43)
                                                                                                                          have q140 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q11 q134 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                                                          let q141 := Cash.Proof.node q29 q43
                                                                                                                          let q142 := Cash.Proof.leaf ⟨2, 0, 0⟩ q134
                                                                                                                          have q143 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q11 q29 q43) q140 (@Cash.Proof.aj
                                                                                                                            (NSA.Obj.El q2) q11 q141 q142)
                                                                                                                          have q144 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL (NSA.Obj.El q2) q11 q12)
                                                                                                                          have q145 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q144 rfl
                                                                                                                          let q146 := Cash.Proof.leaf ⟨0, 1, 0⟩ q32
                                                                                                                          let q147 := Cash.Proof.pre q6 1 q12
                                                                                                                          let q148 := Cash.Proof.leaf ⟨0, 1, 0⟩ q147
                                                                                                                          have q149 := Cash.Proof.mulL _ _ _ _ _ _ q22 q145 (@Cash.Proof.ajs (NSA.Obj.El q2) q11 q146 q148)
                                                                                                                          let q150 := Cash.Proof.node q148 q146
                                                                                                                          have q151 := @Cash.Proof.aj (NSA.Obj.El q2) q11 (Cash.Proof.node q141 q142) q150
                                                                                                                          have q152 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q136 q139 q143) q149 q151
                                                                                                                          have q153 := Cash.Proof.preR q6 _ _ _ 1 (@Cash.Proof.epsR (NSA.Obj.El q2) q11 q12)
                                                                                                                          have q154 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q153 rfl
                                                                                                                          have q155 := Cash.Proof.mulR _ _ _ _ _ _ q25 q154 (@Cash.Proof.ajs (NSA.Obj.El q2) q11 q146 q148)
                                                                                                                          have q156 := Cash.Proof.mulR _ _ _ _ _ _ q155 q26 (@Cash.Proof.ajs (NSA.Obj.El q2) q11 q150 q31)
                                                                                                                          let q157 := Cash.Proof.node q142 q31
                                                                                                                          have q158 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q11 q142 q31) (@Cash.Proof.aj
                                                                                                                            (NSA.Obj.El q2) q11 q141 q157)
                                                                                                                          have q159 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q11 q147 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                                                          let q160 := Cash.Proof.leaf ⟨0, 2, 0⟩ q147
                                                                                                                          have q161 := Cash.Proof.both _ _ _ _ _ _ _ q159 q33 (@Cash.Proof.aj (NSA.Obj.El q2) q11 q160 q62)
                                                                                                                          have q162 := @Cash.Proof.aj (NSA.Obj.El q2) q11 (Cash.Proof.node q141 q157) (Cash.Proof.node q160 q62)
                                                                                                                          have q163 := Cash.Proof.mulL _ _ _ _ _ _ q152 q156 (Cash.Proof.both _ _ _ _ _ _ _ q158 q161 q162)
                                                                                                                          have q164 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q11 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                                          have q165 := Cash.Proof.both _ _ _ _ _ _ _ q164 q13 (@Cash.Proof.azl (NSA.Obj.El q2) q11 Cash.Proof.z)
                                                                                                                          have q166 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub _ _ _ qi1 _ _ _ (@Cash.Proof.normAdd _ _ qi2 _ _ _ _
                                                                                                                            (@Cash.Proof.normAtom (NSA.Obj.El q2) q11 qi2) (@Cash.Proof.normZero _ _) (@Cash.Proof.azr _ _ _))
                                                                                                                            (@Cash.Proof.normNeg _ _ qi1 q16 _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q11 qi1) q64)
                                                                                                                            (@Cash.Proof.ajs _ _ _ _)) q165
                                                                                                                          have q167 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q11 q6) q166
                                                                                                                            (@Cash.Proof.right0 _ _ q16 q17 _ _ _ (@Cash.Proof.ajs _ _ _ q16) (@Cash.Proof.aj _ _ _ q17))
                                                                                                                          have q168 := And.left (@Cash.Rules.max_rule (NSA.Obj.El q2) q11 q5 0)
                                                                                                                          have q169 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q167 q168
                                                                                                                          have q170 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q21 rfl
                                                                                                                          have q171 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preB qi1 _ _ _ 1 1 q19) rfl
                                                                                                                          have q172 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q132 rfl
                                                                                                                          let q173 := Cash.Proof.leaf ⟨0, 1, 0⟩ q134
                                                                                                                          have q174 := Cash.Proof.mulR _ _ _ _ _ _ q171 q172 (@Cash.Proof.aj (NSA.Obj.El q2) q11 q90 q173)
                                                                                                                          have q175 := @Cash.Proof.aj (NSA.Obj.El q2) q11 (Cash.Proof.node q90 q173) q77
                                                                                                                          have q176 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preB qi2 _ _ _ 1 1 q19) rfl
                                                                                                                          have q177 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
                                                                                                                          have q178 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q153 rfl
                                                                                                                          let q179 := Cash.Proof.leaf ⟨1, 0, 0⟩ q147
                                                                                                                          have q180 := Cash.Proof.mulR _ _ _ _ _ _ q177 q178 (@Cash.Proof.ajs (NSA.Obj.El q2) q11 q77 q179)
                                                                                                                          have q181 := @Cash.Proof.ajs (NSA.Obj.El q2) q11 (Cash.Proof.node q179 q77) q86
                                                                                                                          let q182 := Cash.Proof.node q173 q86
                                                                                                                          have q183 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q11 q173 q86) (@Cash.Proof.aj
                                                                                                                            (NSA.Obj.El q2) q11 q90 q182)
                                                                                                                          have q184 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q179 q77 q77 q92 (Cash.Proof.node q179 q92) q91 (@Cash.Proof.aj
                                                                                                                            (NSA.Obj.El q2) q11 q179 q92)
                                                                                                                          have q185 := @Cash.Proof.aj (NSA.Obj.El q2) q11 (Cash.Proof.node q90 q182) (Cash.Proof.node q179 q92)
                                                                                                                          have q186 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q174 q170 q175)
                                                                                                                            (Cash.Proof.mulR _ _ _ _ _ _ q180 q176 q181) (Cash.Proof.both _ _ _ _ _ _ _ q183 q184 q185)
                                                                                                                          have q187 := @Cash.Proof.hpos (NSA.Obj.El q2) q11 (⟨2, 0, 0⟩) rfl
                                                                                                                          have q188 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q11 q28) rfl
                                                                                                                          have q189 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q11 q134)
                                                                                                                            (@Eq.refl Bool true)
                                                                                                                          have q190 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q11 q30) rfl
                                                                                                                          let q191 := Cash.Proof.leaf ⟨0, 2, 0⟩ q134
                                                                                                                          let q192 := Cash.Proof.leaf ⟨0, 2, 0⟩ q30
                                                                                                                          have q193 := Cash.Proof.mulL _ _ _ _ _ _ q189 q190 (@Cash.Proof.aj (NSA.Obj.El q2) q11 q191 q192)
                                                                                                                          let q194 := Cash.Proof.leaf ⟨0, 2, 0⟩ q28
                                                                                                                          let q195 := Cash.Proof.node q191 q192
                                                                                                                          have q196 := Cash.Proof.mulL _ _ _ _ _ _ q188 q193 (@Cash.Proof.aj (NSA.Obj.El q2) q11 q194 q195)
                                                                                                                          have q197 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q11 q147)
                                                                                                                            (@Eq.refl Bool true)
                                                                                                                          have q198 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q11 q32) rfl
                                                                                                                          let q199 := Cash.Proof.leaf ⟨2, 0, 0⟩ q147
                                                                                                                          have q200 := @Cash.Proof.aj (NSA.Obj.El q2) q11 q199 (Cash.Proof.leaf ⟨4, 0, 0⟩ q32)
                                                                                                                          let q201 := Cash.Proof.node q199 (Cash.Proof.leaf ⟨4, 0, 0⟩ q32)
                                                                                                                          have q202 := @Cash.Proof.aj (NSA.Obj.El q2) q11 (Cash.Proof.node q194 q195) q201
                                                                                                                          have q203 := Cash.Proof.mulL _ _ _ _ _ _ q196 (Cash.Proof.mulL _ _ _ _ _ _ q197 q198 q200) q202
                                                                                                                          let q205 := Cash.Proof.node q41 q192
                                                                                                                          have q206 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs (NSA.Obj.El q2) q11 q192 q41) (@Cash.Proof.aj
                                                                                                                            (NSA.Obj.El q2) q11 q191 q205)
                                                                                                                          let q207 := Cash.Proof.node q191 q205
                                                                                                                          have q208 := Cash.Proof.left1 _ _ _ _ _ q206 (@Cash.Proof.aj (NSA.Obj.El q2) q11 q194 q207)
                                                                                                                          have q209 := @Cash.Proof.aj (NSA.Obj.El q2) q11 (Cash.Proof.node q194 q207) q201
                                                                                                                          have q211 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q11 q28 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                          let q212 := Cash.Proof.node q90 q59
                                                                                                                          have q213 := @Cash.Proof.right0 (NSA.Obj.El q2) _ q29 q59 q194 q90 q212 q211 (@Cash.Proof.aj
                                                                                                                            (NSA.Obj.El q2) q11 q90 q59)
                                                                                                                          have q214 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q11 q30 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                          have q215 := Cash.Proof.both _ _ _ _ _ _ _ q46 q214 (@Cash.Proof.azl (NSA.Obj.El q2) q11 q86)
                                                                                                                          let q216 := Cash.Proof.node q191 q86
                                                                                                                          have q217 := @Cash.Proof.left1 (NSA.Obj.El q2) _ q191 q205 (Cash.Proof.node q61 q31) q86 q216 q215 (@Cash.Proof.aj
                                                                                                                            (NSA.Obj.El q2) q11 q191 q86)
                                                                                                                          have q218 := Cash.Proof.both _ _ _ _ _ _ _ q213 q217 (@Cash.Proof.aj (NSA.Obj.El q2) q11 q212 q216)
                                                                                                                          have q219 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q11 q32 (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                                                          have q220 := @Cash.Proof.left1 (NSA.Obj.El q2) _ q199 (Cash.Proof.leaf ⟨4, 0, 0⟩ q32) q62 q92
                                                                                                                            (Cash.Proof.node q199 q92) q219 (@Cash.Proof.aj (NSA.Obj.El q2) q11 q199 q92)
                                                                                                                          have q221 := @Cash.Proof.aj (NSA.Obj.El q2) q11 (Cash.Proof.node q212 q216) (Cash.Proof.node q199 q92)
                                                                                                                          have q223 := Cash.Proof.both _ _ _ _ _ _ _ q51 q45 (@Cash.Proof.azl (NSA.Obj.El q2) q11 Cash.Proof.z)
                                                                                                                          have q224 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q11 q134 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                                                          have q225 := @Cash.Proof.both (NSA.Obj.El q2) _ q142 q31 q191 q86 Cash.Proof.z Cash.Proof.z Cash.Proof.z q224 q52
                                                                                                                            (@Cash.Proof.azl (NSA.Obj.El q2) q11 Cash.Proof.z)
                                                                                                                          have q226 := @Cash.Proof.both (NSA.Obj.El q2) _ q141 q157 q212 q216 Cash.Proof.z Cash.Proof.z Cash.Proof.z q223 q225
                                                                                                                            (@Cash.Proof.azl (NSA.Obj.El q2) q11 Cash.Proof.z)
                                                                                                                          have q227 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q11 q147 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                                                          have q228 := @Cash.Proof.both (NSA.Obj.El q2) _ q160 q62 q199 q92 Cash.Proof.z Cash.Proof.z Cash.Proof.z q227 q54
                                                                                                                            (@Cash.Proof.azl (NSA.Obj.El q2) q11 Cash.Proof.z)
                                                                                                                          have q229 := @Cash.Proof.both (NSA.Obj.El q2) _ (Cash.Proof.node q141 q157) (Cash.Proof.node q160 q62)
                                                                                                                            (Cash.Proof.node q212 q216) (Cash.Proof.node q199 q92) Cash.Proof.z Cash.Proof.z Cash.Proof.z q226 q228
                                                                                                                            (@Cash.Proof.azl (NSA.Obj.El q2) q11 Cash.Proof.z)
                                                                                                                          have q233 := fun (q58 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.node q60
                                                                                                                            (Cash.Proof.node q61 q31)) q62)) => have q115 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q107 q58 q114 :);
                                                                                                                            have q119 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.hsq _ _ _ q43 q39) q115
                                                                                                                            (Cash.Proof.right0 _ _ _ _ _ q117 q118) :); have q130 := (fun (q63 : Cash.Proof.Holds Cash.Proof.Kind.ge
                                                                                                                            (Cash.Proof.node q16 q17)) => have q96 := (Cash.Proof.hmul _ _ _ _ _ q63 q70
                                                                                                                            (Cash.Proof.mulL _ _ _ _ _ _ q79 q89 q95) :);
                                                                                                                            have q129 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q96 q119 q128 :);
                                                                                                                            (Cash.Proof.hfalse q129 :) :); have q231 := (fun (q131 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node
                                                                                                                            (Cash.Proof.leaf ⟨0, 1, 0⟩ q15) (Cash.Proof.leaf ⟨1, 0, 0⟩ q12))) =>
                                                                                                                            have q204 := (Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q131 q169 q186) q187 q203 :);
                                                                                                                            have q210 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q204 (@Cash.Proof.hsq _ _ _ q41 q37)
                                                                                                                            (Cash.Proof.left0 _ _ _ _ _ q208 q209) :); have q222 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q210 q58
                                                                                                                            (Cash.Proof.both _ _ _ _ _ _ _ q218 q220 q221) :); have q230 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
                                                                                                                            (Cash.Proof.hsq _ _ q163) q222 q229 :); (Cash.Proof.hfalse q230 :) :);
                                                                                                                            (Or.elim (@Cash.Proof.branchWeak _ _ _ _ (@Cash.Proof.both _ _ q16 q17 _ _ _ _ _ (@Cash.Proof.cLeaf _ _ q15 _ _ rfl)
                                                                                                                               (@Cash.Proof.cLeaf _ _ q12 _ _ rfl) (@Cash.Proof.azl (NSA.Obj.El q2) q11 Cash.Proof.z))) q130 q231 :)
                                                                                                                          let q235 := Cash.Proof.node q41 q86
                                                                                                                          let q237 := Cash.Proof.pre q6 1 Cash.Proof.eps
                                                                                                                          let q238 := Cash.Proof.leaf ⟨0, 1, 0⟩ q237
                                                                                                                          let q240 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                                                                                                          let q241 := Cash.Proof.leaf ⟨0, 1, 0⟩ q240
                                                                                                                          have q242 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q11 q40) rfl
                                                                                                                          have q244 := And.right (@Cash.Rules.max_rule (NSA.Obj.El q2) q11 q5 0)
                                                                                                                          have q245 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q6 _ _ _ _ (@Cash.Proof.normAtom
                                                                                                                            (NSA.Obj.El q2) q11 q6) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl
                                                                                                                            (NSA.Obj.El q2) q11 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) (And.left q244)
                                                                                                                          have q246 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q11 q237 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                          have q248 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q11 q42) rfl
                                                                                                                          have q249 := Cash.Proof.left1 _ _ _ _ _ q45 (@Cash.Proof.azr (NSA.Obj.El q2) q11 q90)
                                                                                                                          have q250 := @Cash.Proof.left0 (NSA.Obj.El q2) _ (Cash.Proof.node q90 q43) q235 q59 q90
                                                                                                                            (Cash.Proof.node q90 q235) q249 (@Cash.Proof.aj (NSA.Obj.El q2) q11 q90 q235)
                                                                                                                          have q251 := @Cash.Proof.aj (NSA.Obj.El q2) q11 (Cash.Proof.node q90 q235) q92
                                                                                                                          have q253 := @Cash.Proof.left1 (NSA.Obj.El q2) _ q41 q86 q31 Cash.Proof.z q41 q121 (@Cash.Proof.azr
                                                                                                                            (NSA.Obj.El q2) q11 q41)
                                                                                                                          have q254 := @Cash.Proof.both (NSA.Obj.El q2) _ q90 q235 q29 q31 Cash.Proof.z q41 q41 q120 q253 (@Cash.Proof.azl
                                                                                                                            (NSA.Obj.El q2) q11 q41)
                                                                                                                          have q255 := @Cash.Proof.both (NSA.Obj.El q2) _ (Cash.Proof.node q90 q235) q92
                                                                                                                            (Cash.Proof.node q29 q31) q62 q41 Cash.Proof.z q41 q254 q125 (@Cash.Proof.azr (NSA.Obj.El q2) q11 q41)
                                                                                                                          have q257 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q11 q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                                          have q262 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normSub _ _ _ qi2 q16 q17 _
                                                                                                                            (@Cash.Proof.normAdd _ _ qi1 _ q16 _ q16 (@Cash.Proof.normAtom (NSA.Obj.El q2) q11 qi1) (@Cash.Proof.normZero _ _)
                                                                                                                            (@Cash.Proof.azr _ _ q16)) q14 (@Cash.Proof.aj (NSA.Obj.El q2) q11 q16 q17)) (@Cash.Proof.normNeg _ _ q4 _ q241
                                                                                                                            (@Cash.Proof.normAtom (NSA.Obj.El q2) q11 q4) (@Cash.Proof.cLeaf _ _ q240 _ _ (@Eq.refl Bool true)))
                                                                                                                            (@Cash.Proof.left1 _ _ q16 q17 q241 _ _ (@Cash.Proof.ajs _ _ q17 q241) (@Cash.Proof.aj _ _ q16 _))
                                                                                                                          have q264 := fun (q261 : max q3 0 = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q262 q261
                                                                                                                          have q266 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (NSA.Obj.El q2) q11)
                                                                                                                            (@Cash.Proof.normNeg _ _ q4 _ q241 (@Cash.Proof.normAtom (NSA.Obj.El q2) q11 q4) (@Cash.Proof.cLeaf _ _ q240 _ _
                                                                                                                            (@Eq.refl Bool true))) (@Cash.Proof.azl (NSA.Obj.El q2) q11 q241)
                                                                                                                          have q268 := fun (q265 : max q3 0 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q266 q265
                                                                                                                          have q273 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q99 rfl
                                                                                                                          let q274 := Cash.Proof.node q146 q105
                                                                                                                          have q275 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q241 q17 q16 q105 q146 q274 q273 q25 (@Cash.Proof.ajs
                                                                                                                            (NSA.Obj.El q2) q11 q105 q146)
                                                                                                                          have q276 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q82 rfl
                                                                                                                          have q277 := @Cash.Proof.mulR (NSA.Obj.El q2) _ q241 q17 q17 q103 q31 q109 q276 q26 (@Cash.Proof.ajs
                                                                                                                            (NSA.Obj.El q2) q11 q103 q31)
                                                                                                                          have q278 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q4 _ _ _ 1 1 q19) rfl
                                                                                                                          have q279 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q101 rfl
                                                                                                                          have q280 := @Cash.Proof.mulR (NSA.Obj.El q2) _ q241 q17 q241 q41 q103 (Cash.Proof.node q41 q103) q278 q279
                                                                                                                            (@Cash.Proof.aj (NSA.Obj.El q2) q11 q41 q103)
                                                                                                                          have q281 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q11 q84 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                                                          let q282 := Cash.Proof.node q41 q31
                                                                                                                          let q283 := Cash.Proof.leaf ⟨2, 0, 0⟩ q84
                                                                                                                          have q284 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q11 q41 q31) q281 (@Cash.Proof.aj
                                                                                                                            (NSA.Obj.El q2) q11 q282 q283)
                                                                                                                          let q285 := Cash.Proof.node q282 q283
                                                                                                                          have q286 := Cash.Proof.mulR _ _ _ _ _ _ q275 (Cash.Proof.mulL _ _ _ _ _ _ q280 q277 q284) (@Cash.Proof.ajs
                                                                                                                            (NSA.Obj.El q2) q11 q274 q285)
                                                                                                                          have q287 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q73 rfl
                                                                                                                          have q288 := @Cash.Proof.mulR (NSA.Obj.El q2) _ q241 q17 q16 q105 q146 q274 q287 q22 (@Cash.Proof.ajs
                                                                                                                            (NSA.Obj.El q2) q11 q105 q146)
                                                                                                                          have q289 := @Cash.Proof.mulR (NSA.Obj.El q2) _ q16 (Cash.Proof.node q241 q17) q16 q29 q274
                                                                                                                            (Cash.Proof.node q29 q274) q20 q288 (@Cash.Proof.aj (NSA.Obj.El q2) q11 q29 q274)
                                                                                                                          have q290 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q11 q75 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                                                          let q291 := Cash.Proof.leaf ⟨0, 2, 0⟩ q75
                                                                                                                          have q292 := Cash.Proof.both _ _ _ _ _ _ _ q33 q290 (@Cash.Proof.aj (NSA.Obj.El q2) q11 q62 q291)
                                                                                                                          have q293 := @Cash.Proof.aj (NSA.Obj.El q2) q11 (Cash.Proof.node q29 q285) (Cash.Proof.node q62 q291)
                                                                                                                          have q294 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q11 q29 q285) q292 q293
                                                                                                                          have q296 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q11 q28) rfl
                                                                                                                          have q297 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q11 q84)
                                                                                                                            (@Eq.refl Bool true)
                                                                                                                          have q298 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q11 q30) rfl
                                                                                                                          have q299 := Cash.Proof.mulL _ _ _ _ _ _ q242 q298 (@Cash.Proof.aj (NSA.Obj.El q2) q11 q61 q86)
                                                                                                                          let q300 := Cash.Proof.node q61 q86
                                                                                                                          let q301 := Cash.Proof.leaf ⟨0, 2, 0⟩ q84
                                                                                                                          have q302 := Cash.Proof.mulL _ _ _ _ _ _ q299 q297 (@Cash.Proof.aj (NSA.Obj.El q2) q11 q300 q301)
                                                                                                                          let q303 := Cash.Proof.node q300 q301
                                                                                                                          have q304 := Cash.Proof.mulL _ _ _ _ _ _ q296 q302 (@Cash.Proof.aj (NSA.Obj.El q2) q11 q90 q303)
                                                                                                                          have q305 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q11 q32) rfl
                                                                                                                          have q306 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q11 q75)
                                                                                                                            (@Eq.refl Bool true)
                                                                                                                          let q307 := Cash.Proof.leaf ⟨2, 0, 0⟩ q75
                                                                                                                          have q308 := Cash.Proof.mulL _ _ _ _ _ _ q305 q306 (@Cash.Proof.aj (NSA.Obj.El q2) q11 q92 q307)
                                                                                                                          have q309 := @Cash.Proof.aj (NSA.Obj.El q2) q11 (Cash.Proof.node q90 q303) (Cash.Proof.node q92 q307)
                                                                                                                          have q311 := Cash.Proof.mulL _ _ _ _ _ _ q23 (@Cash.Proof.mulR _ _ q16 q17 _ q274 q109 _ q275
                                                                                                                            (@Cash.Proof.mulL _ _ q241 q17 q17 q103 q31 q109 q279 q26 (@Cash.Proof.ajs (NSA.Obj.El q2) q11 q103 q31))
                                                                                                                            (@Cash.Proof.ajs _ _ q274 q109)) (@Cash.Proof.both _ _ q29 q146 q109 q274 _ q112 _ (@Cash.Proof.aj
                                                                                                                            (NSA.Obj.El q2) q11 q29 q109) (@Cash.Proof.right0 _ _ q146 q105 q146 q62 q112 q33
                                                                                                                            (@Cash.Proof.aj _ _ q62 q105)) q118)
                                                                                                                          have q312 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q11 q28) rfl
                                                                                                                          have q313 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q11 q30) rfl
                                                                                                                          have q314 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q11 q84) rfl
                                                                                                                          let q315 := Cash.Proof.leaf ⟨2, 0, 0⟩ q30
                                                                                                                          let q316 := Cash.Proof.node q315 q283
                                                                                                                          have q317 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q31 q103 (Cash.Proof.leaf
                                                                                                                            ⟨2, 0, 0⟩ Cash.Proof.eps) q315 q283 q316 q313 q314 (@Cash.Proof.aj (NSA.Obj.El q2) q11 q315 q283)
                                                                                                                          let q318 := Cash.Proof.leaf ⟨2, 0, 0⟩ q28
                                                                                                                          have q319 := Cash.Proof.mulL _ _ _ _ _ _ q312 q317 (@Cash.Proof.aj (NSA.Obj.El q2) q11 q318 q316)
                                                                                                                          have q320 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q11 q32) rfl
                                                                                                                          have q321 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q11 q75) rfl
                                                                                                                          let q322 := Cash.Proof.leaf ⟨0, 4, 0⟩ q32
                                                                                                                          have q323 := Cash.Proof.mulL _ _ _ _ _ _ q320 q321 (@Cash.Proof.aj (NSA.Obj.El q2) q11 q322 q291)
                                                                                                                          have q324 := @Cash.Proof.aj (NSA.Obj.El q2) q11 (Cash.Proof.node q318 q316) (Cash.Proof.node q322 q291)
                                                                                                                          have q326 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q11 q28 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                                          have q327 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q11 q30 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                                          have q328 := Cash.Proof.left1 _ _ _ _ _ q327 (@Cash.Proof.aj (NSA.Obj.El q2) q11 q41 q31)
                                                                                                                          have q329 := @Cash.Proof.right0 (NSA.Obj.El q2) _ q315 q283 q235 q282 q285 q328 (@Cash.Proof.aj
                                                                                                                            (NSA.Obj.El q2) q11 q282 q283)
                                                                                                                          have q330 := @Cash.Proof.both (NSA.Obj.El q2) _ q90 q235 q318 q316 q29 q285 (Cash.Proof.node q29 q285) q326 q329
                                                                                                                            (@Cash.Proof.aj (NSA.Obj.El q2) q11 q29 q285)
                                                                                                                          have q331 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q11 q32 (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                                                          have q332 := Cash.Proof.right0 _ _ _ _ _ q331 (@Cash.Proof.aj (NSA.Obj.El q2) q11 q62 q291)
                                                                                                                          have q334 := Cash.Proof.both _ _ _ _ _ _ _ q257 q121 (@Cash.Proof.azl (NSA.Obj.El q2) q11 Cash.Proof.z)
                                                                                                                          have q335 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q11 q84 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                                                          have q336 := @Cash.Proof.both (NSA.Obj.El q2) _ q300 q301 q282 q283 Cash.Proof.z Cash.Proof.z Cash.Proof.z q334 q335
                                                                                                                            (@Cash.Proof.azl (NSA.Obj.El q2) q11 Cash.Proof.z)
                                                                                                                          have q337 := @Cash.Proof.both (NSA.Obj.El q2) _ q90 q303 q29 q285 Cash.Proof.z Cash.Proof.z Cash.Proof.z q120 q336
                                                                                                                            (@Cash.Proof.azl (NSA.Obj.El q2) q11 Cash.Proof.z)
                                                                                                                          have q338 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q11 q75 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                                                          have q339 := @Cash.Proof.both (NSA.Obj.El q2) _ q92 q307 q62 q291 Cash.Proof.z Cash.Proof.z Cash.Proof.z q125 q338
                                                                                                                            (@Cash.Proof.azl (NSA.Obj.El q2) q11 Cash.Proof.z)
                                                                                                                          have q340 := @Cash.Proof.both (NSA.Obj.El q2) _ (Cash.Proof.node q90 q303) (Cash.Proof.node q92 q307)
                                                                                                                            (Cash.Proof.node q29 q285) (Cash.Proof.node q62 q291) Cash.Proof.z Cash.Proof.z Cash.Proof.z q337 q339
                                                                                                                            (@Cash.Proof.azl (NSA.Obj.El q2) q11 Cash.Proof.z)
                                                                                                                          have q343 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q11 q240 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                                          let q347 := Cash.Proof.leaf ⟨1, 0, 0⟩ q237
                                                                                                                          have q350 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q11 q6) q246
                                                                                                                          have q351 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normSub _ _ _ qi1 _ _ _ (@Cash.Proof.normAdd _ _ qi2 _ _ _ _
                                                                                                                            (@Cash.Proof.normAtom (NSA.Obj.El q2) q11 qi2) (@Cash.Proof.normZero (NSA.Obj.El q2) q11) (@Cash.Proof.azr _ _ _))
                                                                                                                            (@Cash.Proof.normNeg _ _ qi1 q16 _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q11 qi1) q64)
                                                                                                                            (@Cash.Proof.ajs _ _ _ _)) q350 (@Cash.Proof.left0 _ _ _ _ q238 _ _ (@Cash.Proof.aj _ _ _ q238)
                                                                                                                            (@Cash.Proof.aj _ _ _ _))
                                                                                                                          have q353 := fun (q349 : max q5 0 = q5) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q351 q349
                                                                                                                          have q355 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (NSA.Obj.El q2) q11) q350 (@Cash.Proof.azl
                                                                                                                            (NSA.Obj.El q2) q11 q238)
                                                                                                                          have q357 := fun (q354 : max q5 0 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q355 q354
                                                                                                                          have q359 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q11 q237 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                                          have q368 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR
                                                                                                                            (NSA.Obj.El q2) q11 q240) rfl
                                                                                                                          have q370 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q11 q12) rfl
                                                                                                                          have q371 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q11 q15) rfl
                                                                                                                          have q372 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR
                                                                                                                            (NSA.Obj.El q2) q11 q237) rfl
                                                                                                                          have q373 := Cash.Proof.mulL _ _ _ _ _ _ q371 q372 (@Cash.Proof.aj (NSA.Obj.El q2) q11 q16 q347)
                                                                                                                          have q374 := @Cash.Proof.aj (NSA.Obj.El q2) q11 (Cash.Proof.node q16 q347) q17
                                                                                                                          have q376 := Cash.Proof.mulL _ _ _ _ _ _ q296 q248 (@Cash.Proof.aj (NSA.Obj.El q2) q11 q90 q59)
                                                                                                                          have q377 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR
                                                                                                                            (NSA.Obj.El q2) q11 q134) rfl
                                                                                                                          have q378 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q142 q31 (Cash.Proof.leaf
                                                                                                                            ⟨0, 1, 0⟩ Cash.Proof.eps) q191 q86 q216 q377 q298 (@Cash.Proof.aj (NSA.Obj.El q2) q11 q191 q86)
                                                                                                                          have q379 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q141 q157 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q212 q216
                                                                                                                            (Cash.Proof.node q212 q216) q376 q378 (@Cash.Proof.aj (NSA.Obj.El q2) q11 q212 q216)
                                                                                                                          have q380 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR
                                                                                                                            (NSA.Obj.El q2) q11 q147) rfl
                                                                                                                          have q381 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q160 q62 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q199 q92
                                                                                                                            (Cash.Proof.node q199 q92) q380 q305 (@Cash.Proof.aj (NSA.Obj.El q2) q11 q199 q92)
                                                                                                                          have q383 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q11 q28 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                                                          have q384 := Cash.Proof.both _ _ _ _ _ _ _ q383 q45 (@Cash.Proof.azr (NSA.Obj.El q2) q11 q194)
                                                                                                                          have q385 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q11 q30 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                                                          have q386 := @Cash.Proof.left1 (NSA.Obj.El q2) _ q41 q86 q86 q192 q205 q385 (@Cash.Proof.aj
                                                                                                                            (NSA.Obj.El q2) q11 q41 q192)
                                                                                                                          have q387 := @Cash.Proof.right1 (NSA.Obj.El q2) _ q191 q86 q235 q205 q207 q386 (@Cash.Proof.aj
                                                                                                                            (NSA.Obj.El q2) q11 q191 q205)
                                                                                                                          have q388 := @Cash.Proof.both (NSA.Obj.El q2) _ (Cash.Proof.node q90 q43) q235 q212 q216 q194 q207
                                                                                                                            (Cash.Proof.node q194 q207) q384 q387 (@Cash.Proof.aj (NSA.Obj.El q2) q11 q194 q207)
                                                                                                                          have q389 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q11 q32 (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                                                                                                          have q390 := Cash.Proof.both _ _ _ _ _ _ _ q388 (Cash.Proof.right1 _ _ _ _ _ q389 q200) q209
                                                                                                                          have q391 := Cash.Proof.mulL _ _ _ _ _ _ (@Cash.Proof.mulR _ _ q16 q17 _ _ q150 _
                                                                                                                            (@Cash.Proof.mulL _ _ q16 q347 q16 q29 q135 _ q20 q138 (@Cash.Proof.aj (NSA.Obj.El q2) q11 q29 q135)) q149
                                                                                                                            (@Cash.Proof.aj _ _ _ q150)) q27 (@Cash.Proof.both _ _ _ q150 q31 q146 _ _ _ (@Cash.Proof.left1 _ _ q29 q135 q31 _ _
                                                                                                                            (@Cash.Proof.aj _ _ q135 q31) (@Cash.Proof.aj _ _ q29 _)) (@Cash.Proof.left1 _ _ q148 q146 q146 q62 _ q33
                                                                                                                            (@Cash.Proof.aj _ _ q148 q62)) (@Cash.Proof.aj _ _ _ _))
                                                                                                                          have q392 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR
                                                                                                                            (NSA.Obj.El q2) q11 q134) rfl
                                                                                                                          let q393 := Cash.Proof.node q142 q315
                                                                                                                          have q394 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q135 q31 (Cash.Proof.leaf
                                                                                                                            ⟨2, 0, 0⟩ Cash.Proof.eps) q142 q315 q393 q392 q313 (@Cash.Proof.aj (NSA.Obj.El q2) q11 q142 q315)
                                                                                                                          have q395 := Cash.Proof.mulL _ _ _ _ _ _ q312 q394 (@Cash.Proof.aj (NSA.Obj.El q2) q11 q318 q393)
                                                                                                                          have q396 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR
                                                                                                                            (NSA.Obj.El q2) q11 q147) rfl
                                                                                                                          have q397 := @Cash.Proof.mulL (NSA.Obj.El q2) _ q148 q62 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q160 q322
                                                                                                                            (Cash.Proof.node q160 q322) q396 q320 (@Cash.Proof.aj (NSA.Obj.El q2) q11 q160 q322)
                                                                                                                          have q398 := @Cash.Proof.aj (NSA.Obj.El q2) q11 (Cash.Proof.node q318 q393) (Cash.Proof.node q160 q322)
                                                                                                                          have q400 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q11 q28 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                                                          have q401 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q11 q134 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                                                          have q402 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q11 q30 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                                                          have q403 := Cash.Proof.left1 _ _ _ _ _ q402 (@Cash.Proof.azr (NSA.Obj.El q2) q11 q41)
                                                                                                                          have q404 := @Cash.Proof.both (NSA.Obj.El q2) _ q191 q205 q142 q315 Cash.Proof.z q41 q41 q401 q403 (@Cash.Proof.azl
                                                                                                                            (NSA.Obj.El q2) q11 q41)
                                                                                                                          have q405 := @Cash.Proof.both (NSA.Obj.El q2) _ q194 q207 q318 q393 Cash.Proof.z q41 q41 q400 q404 (@Cash.Proof.azl
                                                                                                                            (NSA.Obj.El q2) q11 q41)
                                                                                                                          have q406 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q11 q147 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                                                          have q407 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q11 q32 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                                                                                          have q408 := @Cash.Proof.both (NSA.Obj.El q2) _ q199 (Cash.Proof.leaf
                                                                                                                            ⟨4, 0, 0⟩ q32) q160 q322 Cash.Proof.z Cash.Proof.z Cash.Proof.z q406 q407 (@Cash.Proof.azl
                                                                                                                            (NSA.Obj.El q2) q11 Cash.Proof.z)
                                                                                                                          have q409 := Cash.Proof.both _ _ _ _ _ _ _ q405 q408 (@Cash.Proof.azr (NSA.Obj.El q2) q11 q41)
                                                                                                                          have q414 := fun (q234 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.node
                                                                                                                            (Cash.Proof.node q90 q43) q235) q92)) => have q345 := (fun (q236 : Cash.Proof.Holds Cash.Proof.Kind.ge q238) =>
                                                                                                                            have q247 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q245 q236 q246) q39 :);
                                                                                                                            have q252 := (Cash.Proof.hadd _ _ _ _ _ q234 (Cash.Proof.heqMul _ _ _ q247 q248)
                                                                                                                            (Cash.Proof.left0 _ _ _ _ _ q250 q251) :); have q256 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q252
                                                                                                                            (@Cash.Proof.hsq _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q23 q27 q34)) q255 :); have q259 := (fun
                                                                                                                            (q239 : Cash.Proof.Holds Cash.Proof.Kind.ge q241) => have q243 := (Cash.Proof.heqMul _ _ _
                                                                                                                            (@Cash.Proof.heqMul _ _ _ _ q41 (@Cash.Proof.heq _ _ _ q241 q98 q239 (@Cash.Proof.cLeaf _ _ q240 _ _
                                                                                                                            (@Eq.refl Bool true))) q37) q242 :); have q258 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q243 q256 q257 :);
                                                                                                                            (Cash.Proof.hfalse q258 :) :); have q342 := (fun (q260 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf
                                                                                                                            ⟨1, 0, 0⟩ q240)) => have q271 := (fun (q269 : Cash.Proof.Holds Cash.Proof.Kind.eq q241) => Cash.Proof.hfalse
                                                                                                                            (@Cash.Proof.hadd _ _ _ _ q241 _ _ q269 q260 (@Cash.Proof.cLeaf _ _ q240 _ _ (@Eq.refl Bool true))) :);
                                                                                                                            have q272 := (Or.resolve_right (Or.imp q264 q268 (And.right q97)) q271 :);
                                                                                                                            have q295 := (Cash.Proof.heqMul _ _ _ q272 (Cash.Proof.mulL _ _ _ _ _ _ q289 q286 q294) :);
                                                                                                                            have q310 := (Cash.Proof.heqMul _ _ _ q295 (Cash.Proof.mulL _ _ _ _ _ _ q304 q308 q309) :);
                                                                                                                            have q325 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q272 q311)
                                                                                                                            (Cash.Proof.mulL _ _ _ _ _ _ q319 q323 q324) :); have q333 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q252 q325
                                                                                                                            (Cash.Proof.both _ _ _ _ _ _ _ q330 q332 q293) :);
                                                                                                                            have q341 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q310 q333 q340 :); (Cash.Proof.hfalse q341 :) :); (Or.elim
                                                                                                                            (Cash.Proof.branchWeak _ _ q343) q259 q342 :) :); have q412 := (fun
                                                                                                                            (q346 : Cash.Proof.Holds Cash.Proof.Kind.gt q347) => have q361 := (fun
                                                                                                                            (q358 : Cash.Proof.Holds Cash.Proof.Kind.eq q238) => Cash.Proof.hfalse
                                                                                                                            (Cash.Proof.hadd _ _ _ _ _ q358 q346 q359) :); have q362 := (Or.resolve_right (Or.imp q353 q357
                                                                                                                            (And.right q244)) q361 :); have q363 := (Cash.Proof.hadd _ _ _ _ _ q362 q98 (@Cash.Proof.left1 _ _ _ _ _ _ _
                                                                                                                            (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _)) :);
                                                                                                                            have q364 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q363 q346 (@Cash.Proof.left0 _ _ _ _ q347 _ _
                                                                                                                            (@Cash.Proof.left1 _ _ _ q238 q347 _ _ q359 (@Cash.Proof.azr _ _ _)) (@Cash.Proof.aj _ _ _ _)) :); have q366 := (fun
                                                                                                                            (q348 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q16 (Cash.Proof.node q241 q17))) =>
                                                                                                                            have q365 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q348 q364 (@Cash.Proof.both _ _ q16 _ _ _ _ _ _ q64
                                                                                                                            (@Cash.Proof.both _ _ q241 q17 _ _ _ _ _ q343 q65 (@Cash.Proof.azl (NSA.Obj.El q2) q11 Cash.Proof.z))
                                                                                                                            (@Cash.Proof.azl (NSA.Obj.El q2) q11 Cash.Proof.z)) :); (Cash.Proof.hfalse q365 :) :); have q367 := (Or.resolve_left
                                                                                                                            (Or.imp q264 q268 (And.right q97)) q366 :); have q369 := (Cash.Proof.heqMul _ _ _
                                                                                                                            (Cash.Proof.heqMul _ _ _ q367 q368) q37 :); have q375 := (Cash.Proof.heqMul _ _ _ q362
                                                                                                                            (Cash.Proof.mulL _ _ _ _ _ _ q373 q370 q374) :); have q382 := (Cash.Proof.heqMul _ _ _
                                                                                                                            (Cash.Proof.heqMul _ _ _ q375 q163) (Cash.Proof.mulL _ _ _ _ _ _ q379 q381 q221) :);
                                                                                                                            have q399 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q375 q391)
                                                                                                                            (Cash.Proof.mulL _ _ _ _ _ _ q395 q397 q398) :); have q410 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _
                                                                                                                            (Cash.Proof.hadd _ _ _ _ _ q234 q382 q390) q399 q409 :); have q411 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
                                                                                                                            (Cash.Proof.heqMul _ _ _ q369 q242) q410 q257 :); (Cash.Proof.hfalse q411 :) :);
                                                                                                                            (Or.elim (Cash.Proof.branchWeak _ _ q359) q345 q412 :)
                                                                                                                          have q416 := fun (q1 : ¬q7 = q8) => Or.elim (Or.imp q49 q57 (Cash.Proof.neCases _ _ _ q1)) q233 q414
                                                                                                                          exact Classical.byContradiction q416)



variable {X Y Z : I → V.Flag}

@[simp] theorem ex_zero : ex X Y 0 = d2 X Y := by simp [ex,d2,excess_zero]

theorem ex_nn (r : G.R) (lx : Legal X) (ly : Legal Y) :
    0 ≤ ex X Y r := by unfold ex; (suffices q0 : ∀ (i : NSA.Obj.El I), 0 ≤ Flag.excess (X i) (Y i) r from (by
                                      set_option backward.isDefEq.respectTransparency false in
                                      rename_i qi1 qi2
                                      have q1 := @instHFiniteOfTestable _ qi1
                                      have q2 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif I)) qi1
                                      have q3 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q2) 0 rfl
                                      have q10 := fun (q4 : Probe) (q5 : NSA.Obj.El q4.obj → NSA.Obj.El I) (q6 : Plot q5) => have q7 := (Plot.app (@Flag.legal_excess G κ C q4) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q4) :);
                                        have q8 := (Plot.app (Plot.app q7 (Plot.app (lx q4) q6)) (Plot.app (ly q4) q6) :); (Plot.app q8 (@legal_auto _ _ _ (Scale.instAllLegalR G) r q4) :)
                                      have q11 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G)
                                        (fun i => Flag.excess (X i) (Y i) r) q10
                                      have q12 := @instModMassMeasure I G (HDist.unif I)
                                      have q13 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval (HDist.measure (HDist.unif I))) (fun i => Flag.excess (X i) (Y i) r) q11
                                      have q14 := @instSupportSupp I (HDist.measure (HDist.unif I))
                                      have q15 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q2 q12 _ q14
                                      have q16 := @Scale.instIsStrictOrderedRingR G
                                      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q3 q13 True.intro q0)); intro; exact Flag.excess_nonneg ..

theorem excess_down {r s : G.R} (h : s ≤ r) (X Y : V.Flag) :
    X.excess Y r ≤ X.excess Y s := by
  unfold Flag.excess; (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → max (x + -Scale.R.val r - y) 0 ^ 2 + max (y + -Scale.R.val r - x) 0 ^ 2 ≤ max (x + -Scale.R.val s - y) 0 ^ 2 + max
                         (y + -Scale.R.val s - x) 0 ^ 2 from (by
                          set_option backward.isDefEq.respectTransparency false in
                          have q1 := Stage.Eval.tail (@Stage.Eval.x G κ C V X Y (stageOf X Y)) (@Stage.Eval.y G κ C V X Y (stageOf X Y)) (Stage.Scalar.neg (@Stage.scalar_default G r))
                          have q2 := Stage.Eval.tail (@Stage.Eval.y G κ C V X Y (stageOf X Y)) (@Stage.Eval.x G κ C V X Y (stageOf X Y)) (Stage.Scalar.neg (@Stage.scalar_default G r))
                          have q3 := Stage.Eval.tail (@Stage.Eval.x G κ C V X Y (stageOf X Y)) (@Stage.Eval.y G κ C V X Y (stageOf X Y)) (Stage.Scalar.neg (@Stage.scalar_default G s))
                          have q4 := Stage.Eval.tail (@Stage.Eval.y G κ C V X Y (stageOf X Y)) (@Stage.Eval.x G κ C V X Y (stageOf X Y)) (Stage.Scalar.neg (@Stage.scalar_default G s))
                          have q5 := Stage.le (Stage.Val.add q1 q2) (Stage.Val.add q3 q4)
                          exact Stage.finish _ q5 q0)); intro x y _ _
  apply add_le_add
  all_goals apply pow_le_pow_left₀ (le_max_right ..) (max_le_max (by (first
                                                                      | (set_option backward.isDefEq.respectTransparency false in
                                                                         have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                         let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                         let q4 := Tropic.Op.sub q3 (x + -Scale.R.val r - y) (x + -Scale.R.val s - y)
                                                                         have q5 := Tropic.spot_intro q3 ({ base := 27, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => -Scale.R.val r) (Tropic.fork q3 1 (fun h =>
                                                                                                              Scale.R.val r) fun h => Tropic.Step.zero q3)) (Tropic.fork q3 3 (fun h => x) (Tropic.fork q3 4 (fun h => x + -Scale.R.val r)
                                                                                                              fun h => x + -Scale.R.val r - y))) (Tropic.fork q3 8 (Tropic.fork q3 6 (fun h => y) (Tropic.fork q3 7 (fun h => -Scale.R.val s)
                                                                           fun h => Scale.R.val s)) (Tropic.fork q3 10 (Tropic.fork q3 9 (fun h => x + -Scale.R.val s) fun h => x + -Scale.R.val s - y) (Tropic.fork q3 11 (fun h => q4)
                                                                           fun h => Tropic.Op.sub q3 (Scale.R.val s) (Scale.R.val r)))) }) 0 (-Scale.R.val r) 27 rfl rfl
                                                                         have q6 := Tropic.spot_intro q3 ({ base := 27, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => -Scale.R.val r) (Tropic.fork q3 1 (fun h =>
                                                                                                              Scale.R.val r) fun h => Tropic.Step.zero q3)) (Tropic.fork q3 3 (fun h => x) (Tropic.fork q3 4 (fun h => x + -Scale.R.val r)
                                                                                                              fun h => x + -Scale.R.val r - y))) (Tropic.fork q3 8 (Tropic.fork q3 6 (fun h => y) (Tropic.fork q3 7 (fun h => -Scale.R.val s)
                                                                           fun h => Scale.R.val s)) (Tropic.fork q3 10 (Tropic.fork q3 9 (fun h => x + -Scale.R.val s) fun h => x + -Scale.R.val s - y) (Tropic.fork q3 11 (fun h => q4)
                                                                           fun h => Tropic.Op.sub q3 (Scale.R.val s) (Scale.R.val r)))) }) 1 (Scale.R.val r) 27 rfl rfl
                                                                         have q7 := Tropic.spot_intro q3 ({ base := 27, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => -Scale.R.val r) (Tropic.fork q3 1 (fun h =>
                                                                                                              Scale.R.val r) fun h => Tropic.Step.zero q3)) (Tropic.fork q3 3 (fun h => x) (Tropic.fork q3 4 (fun h => x + -Scale.R.val r)
                                                                                                              fun h => x + -Scale.R.val r - y))) (Tropic.fork q3 8 (Tropic.fork q3 6 (fun h => y) (Tropic.fork q3 7 (fun h => -Scale.R.val s)
                                                                           fun h => Scale.R.val s)) (Tropic.fork q3 10 (Tropic.fork q3 9 (fun h => x + -Scale.R.val s) fun h => x + -Scale.R.val s - y) (Tropic.fork q3 11 (fun h => q4)
                                                                           fun h => Tropic.Op.sub q3 (Scale.R.val s) (Scale.R.val r)))) }) 2 (Tropic.Step.zero q3) 27 rfl rfl
                                                                         have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.negRow q3 (Scale.R.val r))
                                                                         have q9 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 3 x 27 rfl rfl) _ _ q5 _ _ (@Tropic.spot_intro q3 _ 4 _ 27 rfl rfl) rfl
                                                                         have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ q9
                                                                         have q11 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 5 _ 27 rfl rfl) y _
                                                                           (@Tropic.spot_intro q3 _ 6 y 27 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 4 _ 27 rfl rfl) (@Tropic.Op.subRow q3 _ y))) _ (@Tropic.Lin.radd q3 _ _ _
                                                                           (@Tropic.spot_intro q3 _ 7 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 8 _ 27 rfl rfl) _ _ q7 (@Tropic.Op.negRow q3 _))
                                                                         have q12 := Tropic.spot_intro q3 ({ base := 27, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => -Scale.R.val r) (Tropic.fork q3 1 (fun h =>
                                                                                                               Scale.R.val r) fun h => Tropic.Step.zero q3)) (Tropic.fork q3 3 (fun h => x) (Tropic.fork q3 4 (fun h => x + -Scale.R.val r)
                                                                                                               fun h => x + -Scale.R.val r - y))) (Tropic.fork q3 8 (Tropic.fork q3 6 (fun h => y) (Tropic.fork q3 7 (fun h => -Scale.R.val s)
                                                                           fun h => Scale.R.val s)) (Tropic.fork q3 10 (Tropic.fork q3 9 (fun h => x + -Scale.R.val s) fun h => x + -Scale.R.val s - y) (Tropic.fork q3 11 (fun h => q4)
                                                                           fun h => Tropic.Op.sub q3 (Scale.R.val s) (Scale.R.val r)))) }) 3 x 27 rfl rfl
                                                                         have q13 := Tropic.spot_intro q3 ({ base := 27, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => -Scale.R.val r) (Tropic.fork q3 1 (fun h =>
                                                                                                               Scale.R.val r) fun h => Tropic.Step.zero q3)) (Tropic.fork q3 3 (fun h => x) (Tropic.fork q3 4 (fun h => x + -Scale.R.val r)
                                                                                                               fun h => x + -Scale.R.val r - y))) (Tropic.fork q3 8 (Tropic.fork q3 6 (fun h => y) (Tropic.fork q3 7 (fun h => -Scale.R.val s)
                                                                           fun h => Scale.R.val s)) (Tropic.fork q3 10 (Tropic.fork q3 9 (fun h => x + -Scale.R.val s) fun h => x + -Scale.R.val s - y) (Tropic.fork q3 11 (fun h => q4)
                                                                           fun h => Tropic.Op.sub q3 (Scale.R.val s) (Scale.R.val r)))) }) 7 (-Scale.R.val s) 27 rfl rfl
                                                                         have q14 := Tropic.spot_intro q3 ({ base := 27, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => -Scale.R.val r) (Tropic.fork q3 1 (fun h =>
                                                                                                               Scale.R.val r) fun h => Tropic.Step.zero q3)) (Tropic.fork q3 3 (fun h => x) (Tropic.fork q3 4 (fun h => x + -Scale.R.val r)
                                                                                                               fun h => x + -Scale.R.val r - y))) (Tropic.fork q3 8 (Tropic.fork q3 6 (fun h => y) (Tropic.fork q3 7 (fun h => -Scale.R.val s)
                                                                           fun h => Scale.R.val s)) (Tropic.fork q3 10 (Tropic.fork q3 9 (fun h => x + -Scale.R.val s) fun h => x + -Scale.R.val s - y) (Tropic.fork q3 11 (fun h => q4)
                                                                           fun h => Tropic.Op.sub q3 (Scale.R.val s) (Scale.R.val r)))) }) 9 (x + -Scale.R.val s) 27 rfl rfl
                                                                         have q15 := Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 (@Eq.refl (Hy ℝ) (x + -Scale.R.val s))
                                                                         have q16 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 10 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 6 y 27 rfl rfl) _ _ q14 (Tropic.Op.subRow q3
                                                                           (x + -Scale.R.val s) y)
                                                                         have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q16
                                                                         have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 _ _ (@Tropic.Lin.radd q3 _ q4 _ (@Tropic.spot_intro q3 _ 11 q4 27 rfl rfl) _ _
                                                                           (@Tropic.spot_intro q3 _ 10 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 5 _ 27 rfl rfl) (@Tropic.Op.subRow q3 _ _))) _ (@Tropic.Lin.radd q3 _ _ _
                                                                           (@Tropic.spot_intro q3 _ 12 _ 27 rfl rfl) _ _ q6 _ _ (@Tropic.spot_intro q3 _ 8 _ 27 rfl rfl) (@Tropic.Op.subRow q3 _ _))
                                                                         have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q10 _ q11) _ (Tropic.Lin.rzPlus _ _ _ q17 _ q18)
                                                                         have q20 := Tropic.spot_intro q3 ({ base := 27, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => -Scale.R.val r) (Tropic.fork q3 1 (fun h =>
                                                                                                               Scale.R.val r) fun h => Tropic.Step.zero q3)) (Tropic.fork q3 3 (fun h => x) (Tropic.fork q3 4 (fun h => x + -Scale.R.val r)
                                                                                                               fun h => x + -Scale.R.val r - y))) (Tropic.fork q3 8 (Tropic.fork q3 6 (fun h => y) (Tropic.fork q3 7 (fun h => -Scale.R.val s)
                                                                           fun h => Scale.R.val s)) (Tropic.fork q3 10 (Tropic.fork q3 9 (fun h => x + -Scale.R.val s) fun h => x + -Scale.R.val s - y) (Tropic.fork q3 11 (fun h => q4)
                                                                           fun h => Tropic.Op.sub q3 (Scale.R.val s) (Scale.R.val r)))) }) 12 (Tropic.Op.sub q3 (Scale.R.val s) (Scale.R.val r)) 27 rfl rfl
                                                                         have q21 := Tropic.Op.leSub q3 (Scale.R.val s) (Scale.R.val r)
                                                                         have q22 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (Scale.R.val s) (Scale.R.val r))) q21 (Iff.mp (@RTrop.le G s r) h)
                                                                         have q23 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q19) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))
                                                                           (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q20 q22)
                                                                         have q27 := fun (q1 : ¬x + -Scale.R.val r - y ≤ x + -Scale.R.val s - y) => have q25 := (fun (q24 : Tropic.Good q3 true true q4) => q1 (@Iff.mpr _ _
                                                                           (@Tropic.Op.leSub q3 _ _) q24) :); (Tropic.Lin.finish q3 ({ base := 27, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => -Scale.R.val r)
                                                                                                                                         (Tropic.fork q3 1 (fun h => Scale.R.val r) fun h => Tropic.Step.zero q3)) (Tropic.fork q3 3 (fun h =>
                                                                                                                                         x) (Tropic.fork q3 4 (fun h => x + -Scale.R.val r) fun h => x + -Scale.R.val r - y))) (Tropic.fork q3 8
                                                                                                                 (Tropic.fork q3 6 (fun h => y) (Tropic.fork q3 7 (fun h => -Scale.R.val s) fun h => Scale.R.val s)) (Tropic.fork q3 10
                                                                                                                 (Tropic.fork q3 9 (fun h => x + -Scale.R.val s) fun h => x + -Scale.R.val s - y) (Tropic.fork q3 11 (fun h => q4) fun h =>
                                                                                                                 Tropic.Op.sub q3 (Scale.R.val s) (Scale.R.val r)))) }) true q4 true (Tropic.Pack.spot (Nat.pow 27 11))
                                                                                                                 (@Tropic.spot_intro _ _ 11 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1)))
                                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3))
                                                                                                                 (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap
                                                                                                                 (Tropic.Pack.spot (Nat.pow 27 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot
                                                                                                                 (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap
                                                                                                                 (Tropic.Pack.spot (Nat.pow 27 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot
                                                                                                                 (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                 (Nat.pow 27 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 1)))
                                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))) q23 0
                                                                                                                 (@Tropic.checked q3 _ _ 27 rfl rfl) q25 :)
                                                                         exact Classical.byContradiction q27)
                                                                      | (set_option backward.isDefEq.respectTransparency false in
                                                                         have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                         let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                         let q4 := Tropic.Op.sub q3 (y + -Scale.R.val r - x) (y + -Scale.R.val s - x)
                                                                         have q5 := Tropic.spot_intro q3 ({ base := 27, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => -Scale.R.val r) (Tropic.fork q3 1 (fun h =>
                                                                                                              Scale.R.val r) fun h => Tropic.Step.zero q3)) (Tropic.fork q3 3 (fun h => y) (Tropic.fork q3 4 (fun h => y + -Scale.R.val r)
                                                                                                              fun h => y + -Scale.R.val r - x))) (Tropic.fork q3 8 (Tropic.fork q3 6 (fun h => x) (Tropic.fork q3 7 (fun h => -Scale.R.val s)
                                                                           fun h => Scale.R.val s)) (Tropic.fork q3 10 (Tropic.fork q3 9 (fun h => y + -Scale.R.val s) fun h => y + -Scale.R.val s - x) (Tropic.fork q3 11 (fun h => q4)
                                                                           fun h => Tropic.Op.sub q3 (Scale.R.val s) (Scale.R.val r)))) }) 0 (-Scale.R.val r) 27 rfl rfl
                                                                         have q6 := Tropic.spot_intro q3 ({ base := 27, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => -Scale.R.val r) (Tropic.fork q3 1 (fun h =>
                                                                                                              Scale.R.val r) fun h => Tropic.Step.zero q3)) (Tropic.fork q3 3 (fun h => y) (Tropic.fork q3 4 (fun h => y + -Scale.R.val r)
                                                                                                              fun h => y + -Scale.R.val r - x))) (Tropic.fork q3 8 (Tropic.fork q3 6 (fun h => x) (Tropic.fork q3 7 (fun h => -Scale.R.val s)
                                                                           fun h => Scale.R.val s)) (Tropic.fork q3 10 (Tropic.fork q3 9 (fun h => y + -Scale.R.val s) fun h => y + -Scale.R.val s - x) (Tropic.fork q3 11 (fun h => q4)
                                                                           fun h => Tropic.Op.sub q3 (Scale.R.val s) (Scale.R.val r)))) }) 1 (Scale.R.val r) 27 rfl rfl
                                                                         have q7 := Tropic.spot_intro q3 ({ base := 27, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => -Scale.R.val r) (Tropic.fork q3 1 (fun h =>
                                                                                                              Scale.R.val r) fun h => Tropic.Step.zero q3)) (Tropic.fork q3 3 (fun h => y) (Tropic.fork q3 4 (fun h => y + -Scale.R.val r)
                                                                                                              fun h => y + -Scale.R.val r - x))) (Tropic.fork q3 8 (Tropic.fork q3 6 (fun h => x) (Tropic.fork q3 7 (fun h => -Scale.R.val s)
                                                                           fun h => Scale.R.val s)) (Tropic.fork q3 10 (Tropic.fork q3 9 (fun h => y + -Scale.R.val s) fun h => y + -Scale.R.val s - x) (Tropic.fork q3 11 (fun h => q4)
                                                                           fun h => Tropic.Op.sub q3 (Scale.R.val s) (Scale.R.val r)))) }) 2 (Tropic.Step.zero q3) 27 rfl rfl
                                                                         have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.negRow q3 (Scale.R.val r))
                                                                         have q9 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 3 y 27 rfl rfl) _ _ q5 _ _ (@Tropic.spot_intro q3 _ 4 _ 27 rfl rfl) rfl
                                                                         have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ q9
                                                                         have q11 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 5 _ 27 rfl rfl) x _
                                                                           (@Tropic.spot_intro q3 _ 6 x 27 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 4 _ 27 rfl rfl) (@Tropic.Op.subRow q3 _ x))) _ (@Tropic.Lin.radd q3 _ _ _
                                                                           (@Tropic.spot_intro q3 _ 7 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 8 _ 27 rfl rfl) _ _ q7 (@Tropic.Op.negRow q3 _))
                                                                         have q12 := Tropic.spot_intro q3 ({ base := 27, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => -Scale.R.val r) (Tropic.fork q3 1 (fun h =>
                                                                                                               Scale.R.val r) fun h => Tropic.Step.zero q3)) (Tropic.fork q3 3 (fun h => y) (Tropic.fork q3 4 (fun h => y + -Scale.R.val r)
                                                                                                               fun h => y + -Scale.R.val r - x))) (Tropic.fork q3 8 (Tropic.fork q3 6 (fun h => x) (Tropic.fork q3 7 (fun h => -Scale.R.val s)
                                                                           fun h => Scale.R.val s)) (Tropic.fork q3 10 (Tropic.fork q3 9 (fun h => y + -Scale.R.val s) fun h => y + -Scale.R.val s - x) (Tropic.fork q3 11 (fun h => q4)
                                                                           fun h => Tropic.Op.sub q3 (Scale.R.val s) (Scale.R.val r)))) }) 3 y 27 rfl rfl
                                                                         have q13 := Tropic.spot_intro q3 ({ base := 27, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => -Scale.R.val r) (Tropic.fork q3 1 (fun h =>
                                                                                                               Scale.R.val r) fun h => Tropic.Step.zero q3)) (Tropic.fork q3 3 (fun h => y) (Tropic.fork q3 4 (fun h => y + -Scale.R.val r)
                                                                                                               fun h => y + -Scale.R.val r - x))) (Tropic.fork q3 8 (Tropic.fork q3 6 (fun h => x) (Tropic.fork q3 7 (fun h => -Scale.R.val s)
                                                                           fun h => Scale.R.val s)) (Tropic.fork q3 10 (Tropic.fork q3 9 (fun h => y + -Scale.R.val s) fun h => y + -Scale.R.val s - x) (Tropic.fork q3 11 (fun h => q4)
                                                                           fun h => Tropic.Op.sub q3 (Scale.R.val s) (Scale.R.val r)))) }) 7 (-Scale.R.val s) 27 rfl rfl
                                                                         have q14 := Tropic.spot_intro q3 ({ base := 27, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => -Scale.R.val r) (Tropic.fork q3 1 (fun h =>
                                                                                                               Scale.R.val r) fun h => Tropic.Step.zero q3)) (Tropic.fork q3 3 (fun h => y) (Tropic.fork q3 4 (fun h => y + -Scale.R.val r)
                                                                                                               fun h => y + -Scale.R.val r - x))) (Tropic.fork q3 8 (Tropic.fork q3 6 (fun h => x) (Tropic.fork q3 7 (fun h => -Scale.R.val s)
                                                                           fun h => Scale.R.val s)) (Tropic.fork q3 10 (Tropic.fork q3 9 (fun h => y + -Scale.R.val s) fun h => y + -Scale.R.val s - x) (Tropic.fork q3 11 (fun h => q4)
                                                                           fun h => Tropic.Op.sub q3 (Scale.R.val s) (Scale.R.val r)))) }) 9 (y + -Scale.R.val s) 27 rfl rfl
                                                                         have q15 := Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 (@Eq.refl (Hy ℝ) (y + -Scale.R.val s))
                                                                         have q16 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 10 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 6 x 27 rfl rfl) _ _ q14 (Tropic.Op.subRow q3
                                                                           (y + -Scale.R.val s) x)
                                                                         have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q16
                                                                         have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 _ _ (@Tropic.Lin.radd q3 _ q4 _ (@Tropic.spot_intro q3 _ 11 q4 27 rfl rfl) _ _
                                                                           (@Tropic.spot_intro q3 _ 10 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 5 _ 27 rfl rfl) (@Tropic.Op.subRow q3 _ _))) _ (@Tropic.Lin.radd q3 _ _ _
                                                                           (@Tropic.spot_intro q3 _ 12 _ 27 rfl rfl) _ _ q6 _ _ (@Tropic.spot_intro q3 _ 8 _ 27 rfl rfl) (@Tropic.Op.subRow q3 _ _))
                                                                         have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q10 _ q11) _ (Tropic.Lin.rzPlus _ _ _ q17 _ q18)
                                                                         have q20 := Tropic.spot_intro q3 ({ base := 27, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => -Scale.R.val r) (Tropic.fork q3 1 (fun h =>
                                                                                                               Scale.R.val r) fun h => Tropic.Step.zero q3)) (Tropic.fork q3 3 (fun h => y) (Tropic.fork q3 4 (fun h => y + -Scale.R.val r)
                                                                                                               fun h => y + -Scale.R.val r - x))) (Tropic.fork q3 8 (Tropic.fork q3 6 (fun h => x) (Tropic.fork q3 7 (fun h => -Scale.R.val s)
                                                                           fun h => Scale.R.val s)) (Tropic.fork q3 10 (Tropic.fork q3 9 (fun h => y + -Scale.R.val s) fun h => y + -Scale.R.val s - x) (Tropic.fork q3 11 (fun h => q4)
                                                                           fun h => Tropic.Op.sub q3 (Scale.R.val s) (Scale.R.val r)))) }) 12 (Tropic.Op.sub q3 (Scale.R.val s) (Scale.R.val r)) 27 rfl rfl
                                                                         have q21 := Tropic.Op.leSub q3 (Scale.R.val s) (Scale.R.val r)
                                                                         have q22 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (Scale.R.val s) (Scale.R.val r))) q21 (Iff.mp (@RTrop.le G s r) h)
                                                                         have q23 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q19) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))
                                                                           (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q20 q22)
                                                                         have q27 := fun (q1 : ¬y + -Scale.R.val r - x ≤ y + -Scale.R.val s - x) => have q25 := (fun (q24 : Tropic.Good q3 true true q4) => q1 (@Iff.mpr _ _
                                                                           (@Tropic.Op.leSub q3 _ _) q24) :); (Tropic.Lin.finish q3 ({ base := 27, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => -Scale.R.val r)
                                                                                                                                         (Tropic.fork q3 1 (fun h => Scale.R.val r) fun h => Tropic.Step.zero q3)) (Tropic.fork q3 3 (fun h =>
                                                                                                                                         y) (Tropic.fork q3 4 (fun h => y + -Scale.R.val r) fun h => y + -Scale.R.val r - x))) (Tropic.fork q3 8
                                                                                                                 (Tropic.fork q3 6 (fun h => x) (Tropic.fork q3 7 (fun h => -Scale.R.val s) fun h => Scale.R.val s)) (Tropic.fork q3 10
                                                                                                                 (Tropic.fork q3 9 (fun h => y + -Scale.R.val s) fun h => y + -Scale.R.val s - x) (Tropic.fork q3 11 (fun h => q4) fun h =>
                                                                                                                 Tropic.Op.sub q3 (Scale.R.val s) (Scale.R.val r)))) }) true q4 true (Tropic.Pack.spot (Nat.pow 27 11))
                                                                                                                 (@Tropic.spot_intro _ _ 11 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1)))
                                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3))
                                                                                                                 (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap
                                                                                                                 (Tropic.Pack.spot (Nat.pow 27 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot
                                                                                                                 (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap
                                                                                                                 (Tropic.Pack.spot (Nat.pow 27 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot
                                                                                                                 (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                 (Nat.pow 27 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 1)))
                                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))) q23 0
                                                                                                                 (@Tropic.checked q3 _ _ 27 rfl rfl) q25 :)
                                                                         exact Classical.byContradiction q27))) le_rfl)

theorem ex_down {r s : G.R} (h : s ≤ r)
    (lx : Legal X) (ly : Legal Y) :
    ex X Y r ≤ ex X Y s := by unfold ex; (suffices q0 : ∀ (i : NSA.Obj.El I), Flag.excess (X i) (Y i) r ≤ Flag.excess (X i) (Y i) s from (by
                                             set_option backward.isDefEq.respectTransparency false in
                                             rename_i qi1 qi2
                                             have q7 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q4 := (Plot.app (@Flag.legal_excess G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :);
                                               have q5 := (Plot.app (Plot.app q4 (Plot.app (lx q1) q3)) (Plot.app (ly q1) q3) :); (Plot.app q5 (@legal_auto _ _ _ (Scale.instAllLegalR G) r q1) :)
                                             have q8 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G)
                                               (fun i => Flag.excess (X i) (Y i) r) q7
                                             have q9 := @instHFiniteOfTestable _ qi1
                                             let q10 := HDist.measure (HDist.unif I)
                                             have q11 := @HMeasure.slim_of_testable _ q10 qi1
                                             have q12 := @instModMassMeasure I G (HDist.unif I)
                                             have q13 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q10) (fun i => Flag.excess (X i) (Y i) r) q8
                                             have q20 := fun (q14 : Probe) (q15 : NSA.Obj.El q14.obj → NSA.Obj.El I) (q16 : Plot q15) => have q17 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q14 :); have q18 := (Plot.app (Plot.app
                                               (@Flag.legal_excess G κ C q14) q17) (Plot.app (lx q14) q16) :); (Plot.app (Plot.app q18 (Plot.app (ly q14) q16)) (@legal_auto _ _ _ (Scale.instAllLegalR G) s q14) :)
                                             have q21 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G)
                                               (fun i => Flag.excess (X i) (Y i) s) q20
                                             have q22 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q10) (fun i => Flag.excess (X i) (Y i) s) q21
                                             have q23 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q11 q12 _ (@instSupportSupp I q10)
                                             have q24 := @Scale.instIsStrictOrderedRingR G
                                             exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q13 q22 True.intro q0)); intro; exact excess_down h ..

theorem ex_tri (X Y Z : I → V.Flag) (a b : G.R)
    (lx : Legal X) (ly : Legal Y) (lz : Legal Z) :
    ex X Z (a+b) ≤ 2*ex X Y a + 2*ex Y Z b := by
  unfold ex; (suffices q0 : ∀ (i : NSA.Obj.El I), Flag.excess (X i) (Z i) (a + b) ≤ 2 * Flag.excess (X i) (Y i) a + 2 * Flag.excess (Y i) (Z i) b from (by
                 set_option backward.isDefEq.respectTransparency false in
                 rename_i qi1 qi2
                 have q7 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q4 := (Plot.app (@Flag.legal_excess G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q5 := (Plot.app
                   (Plot.app q4 (Plot.app (lx q1) q3)) (Plot.app (lz q1) q3) :); have q6 := (@legal_auto _ _ _ (Scale.instAllLegalR G) (a + b) q1 :); (Plot.app q5 q6 :)
                 let q8 := Space.witness (internalSpace Dyn)
                 have q9 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.excess (X i) (Z i) (a + b)) q7
                 have q10 := @instHFiniteOfTestable _ qi1
                 let q11 := HDist.measure (HDist.unif I)
                 have q12 := @HMeasure.slim_of_testable _ q11 qi1
                 have q13 := @instModMassMeasure I G (HDist.unif I)
                 have q14 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => Flag.excess (X i) (Z i) (a + b)) q9
                 have q21 := fun (q15 : Probe) (q16 : NSA.Obj.El q15.obj → NSA.Obj.El I) (q17 : Plot q16) => have q18 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q15 :); have q19 := (Plot.app (Plot.app
                   (@Flag.legal_excess G κ C q15) q18) (Plot.app (lx q15) q17) :); (Plot.app (Plot.app q19 (Plot.app (ly q15) q17)) (@legal_auto _ _ _ (Scale.instAllLegalR G) a q15) :)
                 have q22 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.excess (X i) (Y i) a) q21
                 have q23 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => Flag.excess (X i) (Y i) a) q22
                 have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                 have q31 := fun (q25 : Probe) (q26 : NSA.Obj.El q25.obj → NSA.Obj.El I) (q27 : Plot q26) => have q28 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q25 :); have q29 := (Plot.app (Plot.app
                   (@Flag.legal_excess G κ C q25) q28) (Plot.app (ly q25) q27) :); (Plot.app (Plot.app q29 (Plot.app (lz q25) q27)) (@legal_auto _ _ _ (Scale.instAllLegalR G) b q25) :)
                 have q32 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.excess (Y i) (Z i) b) q31
                 have q33 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => Flag.excess (Y i) (Z i) b) q32
                 have q34 := Sums.add _ (Sums.mul_left _ 2 q23) (Sums.mul_left _ 2 q33)
                 have q35 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q12 q13 _ (@instSupportSupp I q11)
                 have q36 := @Scale.instIsStrictOrderedRingR G
                 exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q14 q34 True.intro q0)); intro i
  unfold Flag.excess
  rw [mul_add,mul_add,add_add_add_comm,neg_add_rev]
  have sq {x y z : G.R} (n : 0 ≤ x) (h : x ≤ y+z) : x^2 ≤ 2*y^2+2*z^2 := by
    linarith only [pow_le_pow_left₀ n h 2,sq_nonneg (y-z)]
  apply add_le_add
  · rw [add_comm (-b)]
    exact sq (Arena.Pt.tail_nonneg ..) (Arena.Pt.tail_triangle ..)
  · rw [add_comm (2*_)]
    exact sq (Arena.Pt.tail_nonneg ..) (Arena.Pt.tail_triangle ..)

theorem ex_fee (X Y : I → V.Flag) (r : G.R)
    (lx : Legal X) (ly : Legal Y) :
    d2 X Y ≤ 2 * ex X Y r + 2*r^2*V.dim := by
  unfold d2 ex; (suffices q0 : ∀ (i : NSA.Obj.El I), e (X i) (Y i) ≤ 2 * Flag.excess (X i) (Y i) r + 2 * r ^ 2 * dim V from (by
                    set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1 qi2
                    have q6 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q4 := (Plot.app (@legal_e G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :);
                      (Plot.app (Plot.app q4 (Plot.app (lx q1) q3)) (Plot.app (ly q1) q3) :)
                    have q7 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X i)
                      (Y i)) q6
                    have q8 := @instHFiniteOfTestable _ qi1
                    let q9 := HDist.measure (HDist.unif I)
                    have q10 := @HMeasure.slim_of_testable _ q9 qi1
                    have q11 := @instModMassMeasure I G (HDist.unif I)
                    have q12 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q9) (fun i => e (X i) (Y i)) q7
                    have q19 := fun (q13 : Probe) (q14 : NSA.Obj.El q13.obj → NSA.Obj.El I) (q15 : Plot q14) => have q16 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q13 :); have q17 := (Plot.app (Plot.app
                      (@Flag.legal_excess G κ C q13) q16) (Plot.app (lx q13) q15) :); (Plot.app (Plot.app q17 (Plot.app (ly q13) q15)) (@legal_auto _ _ _ (Scale.instAllLegalR G) r q13) :)
                    have q20 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.excess
                      (X i) (Y i) r) q19
                    have q21 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q9) (fun i => Flag.excess (X i) (Y i) r) q20
                    have q22 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    have q23 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q10) (2 * r ^ 2 * dim V :) rfl
                    have q24 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q10 q11 _ (@instSupportSupp I q9)
                    have q25 := @Scale.instIsStrictOrderedRingR G
                    exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q12 (Sums.add _ (Sums.mul_left _ 2 q21) q23) True.intro q0)); intro i
  unfold e Flag.excess; (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → (x - y) ^ 2 ≤ 2 * (max (x + -Scale.R.val r - y) 0 ^ 2 + max (y + -Scale.R.val r - x) 0 ^ 2) + 2 * Scale.R.val r ^ 2 * 1 from (by
                            set_option backward.isDefEq.respectTransparency false in
                            have q1 := @Stage.Eval.x G κ C V (X i) (Y i) (stageOf (X i) (Y i))
                            have q2 := @Stage.Eval.y G κ C V (X i) (Y i) (stageOf (X i) (Y i))
                            have q3 := Stage.Eval.tail q1 q2 (Stage.Scalar.neg (@Stage.scalar_default G r))
                            have q4 := Stage.Eval.tail q2 q1 (Stage.Scalar.neg (@Stage.scalar_default G r))
                            have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                            have q6 := Stage.Val.mul_l (Stage.Val.add q3 q4) (@Stage.scalar_default G 2)
                            have q7 := @Stage.dim G κ C V (X i) (Y i) (stageOf (X i) (Y i))
                            have q8 := Stage.Scalar.mul (@Stage.scalar_default G 2) (Stage.Scalar.pow (@Stage.scalar_default G r) 2)
                            have q9 := Stage.le (Stage.Eval.d q1 q2) (Stage.Val.add q6 (Stage.Val.mul_l q7 q8))
                            have q10 := @id (∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → @LE.le (NSA.Obj.El (fixed ℝ)) _ ((x - y) ^ 2) (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
                              (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (max (x + -Scale.R.val r - y) 0 ^ 2 + max
                              (y + -Scale.R.val r - x) 0 ^ 2)) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
                              (@Scale.R.val G 2) (Scale.R.val r ^ 2)) 1)) :) q0
                            exact Stage.finish _ q9 q10))
  intros x y _ _
  have f (x y : ℝˢ) (l : y ≤ x) :
      (x-y)^2 ≤ 2*(max (x + -r.val - y) 0)^2 + 2*r.val^2 := by
    linarith only [pow_le_pow_left₀ (sub_nonneg.mpr l)
      (show x-y ≤ max (x + -r.val - y) 0 + r.val by (set_option backward.isDefEq.respectTransparency false in
                                                     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     have q3 := @Cash.Rules.max_rule (NSA.Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q2 }) (x + -Scale.R.val r - y) 0
                                                     have q7 := fun (q1 : ¬x - y ≤ max (x + -Scale.R.val r - y) 0 + Scale.R.val r) =>
                                                       have q4 : ((x + -Scale.R.val r - y) : (NSA.Obj.El (fixed ℝ))) ≤ (max (x + -Scale.R.val r - y) 0) := ((And.left q3) :);
                                                       have q5 : ((max (x + -Scale.R.val r - y) 0 + Scale.R.val r) : (NSA.Obj.El (fixed ℝ))) < (x - y) := ((not_le.mp q1) :);
                                                       (lt_irrefl _ (by linear_combination q4 + q5 : (0 : (NSA.Obj.El (fixed ℝ))) < 0) :)
                                                     exact Classical.byContradiction q7)) 2,
      sq_nonneg (max (x + -r.val - y) 0 - r.val)]
  rcases le_total x y with l|l
  · linarith only [f y x l,sq_nonneg (max (x + -r.val - y) 0)]
  · linarith only [f x y l,sq_nonneg (max (y + -r.val - x) 0)]
