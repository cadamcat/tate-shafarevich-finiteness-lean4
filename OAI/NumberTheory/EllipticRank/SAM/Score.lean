-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Reverb
public import OAI.NumberTheory.EllipticRank.SAM.Transfer
public import OAI.NumberTheory.EllipticRank.SAM.Bits

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open scoped Clock
variable {c : Clock G} {P p B : ℝˢ} {I D J : NSA.Obj.{0}}
variable {X Z : C.Obj} {h : G.R}

/-- Slim stream of internal data. -/
structure Draw (c : Clock G) (J : NSA.Obj.{0}) where
  U : NSA.Obj.{0}
  slim : Slim c U
  read : U ⟶ᵢ J

instance (d : Draw c J) : Testable d.U := d.slim.testable
instance (d : Draw c J) : Nonempty d.U := d.slim.ne

namespace Rig
variable (r : Rig I D c X Z)

/-- Score: fill shortfall against fraction p of trace. -/
def mark (T : Draw c (Play I D)) (p : ℝˢ) (F : X.Flag) :=
  G.res p * F.tr - ravg fun z => fill (r.eval (T.read z)) F

def effort (R : Draw c (Ray I)) (F : X.Flag) :=
  ravg fun i => r.work (R.read i) F

theorem legal_mark (T p) : Legal (r.mark T p) := by unfold mark; (set_option backward.isDefEq.respectTransparency false in
                                                                           have q15 := @instHFiniteOfTestable _ (@instTestableU G c (Play I D) T)
                                                                           have q36 := @instNonemptyElU G c (Play I D) T
                                                                           exact fun (q1 : Probe) => have q35 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Obj.Flag X) (q5 : Plot q4) =>
                                                                             have q6 := (@legal_auto _ _ _ (Scale.instAllLegalR G) (Scale.res G p) q2 :); have q7 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) X q2 :); have q8 := (Plot.app
                                                                             (Plot.app (@Flag.legal_tr G kx C q2) q7) q5 :); have q9 := (Plot.app (Plot.app (@Scale.legal_mul G q2) q6) q8 :); have q10 := (@legal_auto _ _ _
                                                                             (NSA.instAllLegalEl (GermKit.U.standard Type)) T.U q2 :); have q12 := (fun (q11 : NSA.Obj.El q2.obj) => @instTestableU G c (Play I D) T :);
                                                                             have q13 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg G q2) q10) q12 (plot_proof q12) :); have q16 := (plot_proof (fun (q14 : NSA.Obj.El q2.obj) =>
                                                                             q15) :); have q17 := (@Plot.app _ _ _ _ _ _ _ _ q13 (fun (q14 : NSA.Obj.El q2.obj) => q15) q16 :); have q19 := (fun (q18 : NSA.Obj.El q2.obj) =>
                                                                             @instNonemptyElU G c (Play I D) T :); have q20 := (@Plot.app _ _ _ _ _ _ _ _ q17 q19 (plot_proof q19) :); have q32 := (fun (q21 : Probe) (q22 : NSA.Obj.El
                                                                             (Arr q21.obj q2.obj)) (q23 : NSA.Obj.El q21.obj → NSA.Obj.El T.U) (q24 : Plot q23) => have q25 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) X q21 :);
                                                                             have q26 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) Z q21 :); have q27 := (Plot.app (Plot.app (@legal_fill G kx C q21) q25) q26 :); have q28 := (Plot.app
                                                                             (@legal_ieval_const T.U (Play I D) T.read q21) q24 :); have q29 := (Plot.app (@legal_eval G kx C c X Z I D r q21) q28 :); have q30 := (Plot.app
                                                                             (@legal_ieval_const q21.obj q2.obj q22 q21) (plot_id q21) :); (Plot.app (Plot.app q27 q29) (Plot.app (Plot.asLegal q5 q21) q30) :) :); have q33 := (@plot_fun q2
                                                                             (fun i => NSA.Obj.El T.U) (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn T.U) (fun i x =>
                                                                             Scale.instLawRWitnessInternalSpaceDyn G) (fun i z => fill (eval r (ieval T.read z)) (q4 i)) q32 :); (Plot.app (Plot.app (@Scale.legal_sub G q2) q9)
                                                                             (Plot.app q20 q33) :) :); (@plot_fun q1 (fun i => Obj.Flag X) (fun i x => Scale.R G) (Flag.space C) (Space.witness (internalSpace Dyn)) (fun i =>
                                                                                                          Flag.instLawSpace) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i F => Scale.res G p * Flag.tr F - ravg fun z => fill
                                                                                                          (eval r (ieval T.read z)) F) q35 :))
theorem legal_effort (R) : Legal (r.effort R) := by unfold effort; (set_option backward.isDefEq.respectTransparency false in
                                                                             have q11 := @instHFiniteOfTestable _ (@instTestableU G c (Ray I) R)
                                                                             have q28 := @instNonemptyElU G c (Ray I) R
                                                                             exact fun (q1 : Probe) => have q27 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Obj.Flag X) (q5 : Plot q4) =>
                                                                               have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) R.U q2 :); have q8 := (fun (q7 : NSA.Obj.El q2.obj) => @instTestableU G c
                                                                               (Ray I) R :); have q9 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg G q2) q6) q8 (plot_proof q8) :); have q12 := (plot_proof (fun
                                                                               (q10 : NSA.Obj.El q2.obj) => q11) :); have q13 := (@Plot.app _ _ _ _ _ _ _ _ q9 (fun (q10 : NSA.Obj.El q2.obj) => q11) q12 :); have q15 := (fun
                                                                               (q14 : NSA.Obj.El q2.obj) => @instNonemptyElU G c (Ray I) R :); have q16 := (@Plot.app _ _ _ _ _ _ _ _ q13 q15 (plot_proof q15) :); have q25 := (fun
                                                                               (q17 : Probe) (q18 : NSA.Obj.El (Arr q17.obj q2.obj)) (q19 : NSA.Obj.El q17.obj → NSA.Obj.El R.U) (q20 : Plot q19) => have q21 := (Plot.app
                                                                               (@legal_ieval_const R.U (Ray I) R.read q17) q20 :); have q22 := (Plot.app (@legal_work G kx C I D X Z c r q17) q21 :); have q23 := (Plot.app
                                                                               (@legal_ieval_const q17.obj q2.obj q18 q17) (plot_id q17) :); (Plot.app q22 (Plot.app (Plot.asLegal q5 q17) q23) :) :); have q26 := (@plot_fun q2 (fun i =>
                                                                               NSA.Obj.El R.U) (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn R.U) (fun i x =>
                                                                               Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => work r (ieval R.read i_1) (q4 i)) q25 :); (Plot.app q16 q26 :) :);
                                                                               (@plot_fun q1 (fun i => Obj.Flag X) (fun i x => Scale.R G) (Flag.space C) (Space.witness (internalSpace Dyn)) (fun i => Flag.instLawSpace) (fun i x =>
                                                                                  Scale.instLawRWitnessInternalSpaceDyn G) (fun i F => ravg fun i => work r (ieval R.read i) F) q27 :))

open Flag

theorem effort_le (R) {F : X.Flag} (w : F.Within 0 1) : r.effort R F ≤ X.dim := by
  unfold effort; (suffices q0 : ∀ (i : NSA.Obj.El R.U), work r (ieval R.read i) F ≤ dim X from (by
                     set_option backward.isDefEq.respectTransparency false in
                     have q7 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El R.U) (q3 : Plot q2) => have q4 := (Plot.app (@legal_ieval_const R.U (Ray I) R.read q1) q3 :); have q5 := (@legal_auto _ _ _
                       (@Flag.instAllLegal G kx C X) F q1 :); (Plot.app (Plot.app (@legal_work G kx C I D X Z c r q1) q4) q5 :)
                     have q8 := @legal_fun (NSA.Obj.El R.U) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn R.U) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => work r
                       (ieval R.read i) F) q7
                     have q9 := @instHFiniteOfTestable _ (@instTestableU G c (Ray I) R)
                     have q10 := @instNonemptyElU G c (Ray I) R
                     have q11 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif R.U)) (@instTestableU G c (Ray I) R)
                     have q12 := @instModMassMeasure R.U G (HDist.unif R.U)
                     have q13 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El R.U) ravg (instSummatorRElReval (HDist.measure (HDist.unif R.U))) (fun i => work r (ieval R.read i) F) q8
                     have q14 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q11) (dim X) rfl
                     have q15 := @instSupportSupp R.U (HDist.measure (HDist.unif R.U))
                     have q16 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q11 q12 _ q15
                     have q17 := @Scale.instIsStrictOrderedRingR G
                     exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q13 q14 True.intro q0)); intro
  exact d_sq_unit w ((r.axis _).within w)

variable {r}

namespace Laser
variable (L : r.Laser P p h)
include L

theorem vol (mod : P ≼ₐ[(c.q:ℝˢ)] 1) : X.dim ≼ₐ[c.d] 1 := by
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Tropic.Step.one q4
   let q7 : (Hy ℝ) := hnatCast (Clock.q c)
   let q8 := Scale.R.val (Scale.res G q7)
   let q9 := Scale.R.val (dim X)
   have q12 := @Iff.mp _ (¬Tropic.Cmp q4 q7 (Scale.v G) q5) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
   let q13 := Tropic.Step.two q4
   let q14 := q7 - q8
   let q15 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => P - Scale.R.val (Scale.res G P)) (Tropic.fork q4 1 (fun h => q5) fun h => q9)) (Tropic.fork q4 3 (fun h => Scale.v G)
                                      (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (Scale.v G)) fun h => P))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 q9 (Scale.R.val (Scale.res G P))) (Tropic.fork q4 7 (fun h =>
     Scale.R.val (Scale.res G P)) fun h => Tropic.Step.cost q4 q7)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => Tropic.Step.cost q4 q8) fun h => q8) (Tropic.fork q4 11 (fun h => q7) fun h => q14))) }
   have q16 := Tropic.spot_intro q4 q15 3 (Scale.v G) 11 rfl rfl
   have q17 := Tropic.spot_intro q4 q15 4 (Tropic.Step.cost q4 (Scale.v G)) 11 rfl rfl
   have q18 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 q7 (Scale.v G))
   have q19 := Tropic.Mag.weak _ _ _ q13 _ _ q16 _ _ q17 (Tropic.Step.cost_lb q4 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q12) q18
   have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) (@Tropic.Mag.rightMark q4 _ q7 _ (@Tropic.Mag.rootMark q4 _))) _ q19
   have q21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 1 q5 11 rfl rfl))) _ q20
   have q22 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
   have q24 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 q7 (Scale.v G))
   have q26 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 5))))) 11 rfl rfl
   have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q15 _ _ (@Tropic.spot_intro q4 q15 6 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q4 q15 7 _ 11 rfl rfl) q9 _ (Tropic.spot_intro q4 q15 2 q9 11 rfl rfl) (@Tropic.Op.subRow q4 q9 _)) _
     (@Tropic.Lin.rzNeg q4 q15 _ (@Tropic.Lin.radd q4 q15 _ _ (@Tropic.spot_intro q4 q15 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q4 q15 7 _ 11 rfl rfl) P _ (Tropic.spot_intro q4 q15 5 P 11 rfl rfl) (@Tropic.Op.subRow q4 P _)))
   have q34 := Tropic.spot_intro q4 q15 6 (Tropic.Op.sub q4 q9 (Scale.R.val (Scale.res G P))) 11 rfl rfl
   have q35 := Tropic.Op.leSub q4 q9 (Scale.R.val (Scale.res G P))
   have q36 := Iff.mp (@RTrop.le G (dim X) (Scale.res G P)) (@dim_x G kx C c X Z I D r P p h L)
   have q37 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q9 (Scale.R.val (Scale.res G P)))) q35 q36
   have q38 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q33) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q34 q37)
   have q41 := Tropic.spot_intro q4 q15 8 (Tropic.Step.cost q4 q7) 11 rfl rfl
   have q42 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q15 9 _ 11 rfl rfl) (Tropic.Mag.rootMark q4 q8)
   have q47 := @Iff.mp _ (¬Tropic.Cmp q4 q13 q7 q5) (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))
   have q48 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q4 q15 11 q7 11 rfl rfl) _ _ q41 (Tropic.Step.cost_lb q4 q7) (Tropic.Step.cmp_z _ _ _ _ q47) q18
   have q49 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 q15 _ q7 _ q41 (Tropic.Mag.leftMark _ _ _ _ q24)) _ q48
   have q50 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q15 _ _ (@Tropic.Mag.ofOne q4 q15 _ (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl))) _ q49
   have q59 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 11))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11)))))) 11 rfl rfl
   have q67 := fun (q65 : Tropic.Good q4 true true q7) => have q66 := (Tropic.Step.sign_zero q4 q7 (trop_hnatCast (Clock.q c)) q65 :); (Tropic.Step.cmp_z _ _ _ _ q47 q66 :)
   have q74 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl)
   have q75 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q74)
   have q76 := Tropic.Step.cmp_link _ q13 _ _ (Tropic.Step.cost_lb q4 q7) (Tropic.Step.cmp_z _ _ _ _ q47)
   have q91 := Tropic.spot_intro q4 q15 0 (P - Scale.R.val (Scale.res G P)) 11 rfl rfl
   have q94 := @Iff.mp _ (Tropic.Good q4 true false q9) (@RTrop.le G 0 (dim X)) (@dim_nonneg G kx C X)
   have q102 := fun (q1 : ¬Grow (Clock.d c) (dim X) 1) => have q10 := (fun (q6 : Tropic.Cmp q4 q8 q9 q5) => q1 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q6) :); have q11 := (Tropic.Step.cmp_link q4 (Scale.v G) q9 q5 (@Scale.R.mod G (dim X))
     (Tropic.Step.cmp_z _ _ _ _ q10) :); have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl) _ _ q16 q12 q11 _ q21 q22 :); have q29 := (fun (q2 : ¬Tropic.Cmp q4 (Scale.v G) P q5) =>
     have q25 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 5 P 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl) mod (Tropic.Step.cmp_z _ _ _ _ q2) (Tropic.Mag.leftMark _ _ _ _ q24) :);
     have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 5 P 11 rfl rfl) q2 q11 _ q25 q26 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q23 q27) :) :);
     have q30 := (Tropic.Op.impApp _ _ (@Scale.res_approx G P) (Classical.byContradiction q29) :); have q31 := (@Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 (P - Scale.R.val (Scale.res G P))) (@Iff.refl _) q30 :); have q53 := (fun
     (q46 : ¬Tropic.Cmp q4 (Scale.v G) q7 q5) => have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 11 q7 11 rfl rfl) q46 q11 _ q50 (@Tropic.checked q4 q15 _ 11 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q23 q51) :) :); have q54 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q7) (Classical.byContradiction q53) :); have q55 := (@Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 q14)
     (@Iff.refl _) q54 :); have q57 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 11 q7 11 rfl rfl) q47 q11 :); have q61 := (fun (q45 : Tropic.Promo q4 true q7 q14) =>
     have q56 := (Tropic.Step.cmp_link _ q13 _ _ (Tropic.Step.promo_cmp _ _ _ _ q45) (Tropic.Step.cmp_z _ _ _ _ q47) :); have q58 := (Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q4 q15 11 q7 11 rfl rfl) _ _
     (Tropic.spot_intro q4 q15 12 q14 11 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q45) (Tropic.Step.cmp_z _ _ _ _ q47) (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q15 12 q14 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl) q55 q56 _ (Tropic.Mag.plus _ _ _ _ q57 _ q58) q59 :); (Tropic.Mag.finish _ _ q60 :) :); have q62 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q4 q15 12 q14 11 rfl rfl) q61 :); have q69 := (fun (q43 : ¬Tropic.Promo q4 true q7 q8) => have q44 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q15 10 q8 11 rfl rfl) q43 :);
     have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))) q44 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 12))) q62 :); have q64 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q15 _ q7 _
     (@Tropic.Lin.radd q4 q15 q14 _ (@Tropic.spot_intro q4 q15 12 q14 11 rfl rfl) q8 _ (Tropic.spot_intro q4 q15 10 q8 11 rfl rfl) q7 _ (Tropic.spot_intro q4 q15 11 q7 11 rfl rfl) (@Tropic.Op.subRow q4 q7 q8))) _ q63 :);
     (Tropic.Lin.finish q4 q15 true q7 true (Tropic.Pack.spot (Nat.pow 11 11)) (Tropic.spot_intro q4 q15 11 q7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 12)) (Tropic.Pack.spot
     (Nat.pow 11 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 12))))) q64 0
     (@Tropic.checked q4 q15 _ 11 rfl rfl) q67 :) :); have q70 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q69) :); have q71 := (Tropic.Step.cmp_link _ q13 _ _ q70 (Tropic.Step.cmp_z _ _ _ _ q47) :);
     have q72 := (Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q4 q15 10 q8 11 rfl rfl) _ _ (@Tropic.spot_intro q4 q15 9 _ 11 rfl rfl) (Tropic.Step.cost_lb q4 q8) q71 (Tropic.Mag.twoMark q4 q8) :);
     have q84 := (Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q4 q15 11 q7 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 10 q8 11 rfl rfl) q70 (Tropic.Step.cmp_z _ _ _ _ q47) (Tropic.Mag.twoMark q4 q8) :); have q89 := (fun
     (q39 : Tropic.Promo q4 true q9 P) => have q40 := (Tropic.Step.cmp_link _ q13 _ _ (Tropic.Step.promo_cmp _ _ _ _ q39) (Tropic.Step.cmp_z _ _ _ _ q10) :); have q80 := (Tropic.Mag.weak _ _ _ q13 _ _
     (Tropic.spot_intro q4 q15 2 q9 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 5 P 11 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q39) (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.twoMark q4 q8) :); have q82 := (fun (q73 : Tropic.Cmp q4 q13
     (Tropic.Step.cost q4 q7) q5) => have q77 := (Tropic.Mag.weak _ _ _ _ _ _ q41 _ _ (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl) q73 q76 (Tropic.Mag.twoMark q4 q8) :); have q78 := (Tropic.Mag.forceMark _ _ _ _ _ q41 _
     (Tropic.Mag.plus _ _ _ _ q75 _ q77) (@Tropic.checked q4 q15 _ 11 rfl rfl) :); have q79 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 5 P 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl) mod q40 q78 :);
     have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 2 q9 11 rfl rfl) q10 q11 _ (Tropic.Mag.plus _ _ _ _ q79 _ q80) (@Tropic.checked q4 q15 _ 11 rfl rfl) :);
     (Tropic.Mag.finish _ _ q81 :) :); have q83 := (Tropic.Mag.weak _ _ _ q13 _ _ q41 _ _ (Tropic.spot_intro q4 q15 11 q7 11 rfl rfl) (Tropic.Step.cost_ub _ _ q82) q76 (Tropic.Mag.twoMark q4 q8) :); have q85 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q42 _ q72) _ (Tropic.Mag.plus _ _ _ _ q83 _ q84) :); have q86 := (Tropic.Mag.forceMark _ _ _ _ _ q41 _ q85 (@Tropic.checked q4 q15 _ 11 rfl rfl) :); have q87 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q15 5 P 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl) mod q40 q86 :); have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl) _ _
     (Tropic.spot_intro q4 q15 2 q9 11 rfl rfl) q10 q11 _ (Tropic.Mag.plus _ _ _ _ q87 _ q80) (@Tropic.checked q4 q15 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q88 :) :); have q90 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q4 q15 5 P 11 rfl rfl) q89 :); have q96 := (fun (q93 : Tropic.Good q4 true true q9) => Tropic.Step.cmp_z _ _ _ _ q10 (Tropic.Step.sign_zero _ _ q94 q93) :); have q98 := (fun (q32 : ¬Tropic.Promo q4 false q9
     (P - Scale.R.val (Scale.res G P))) => have q92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q90 (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q91 q32) :);
     (Tropic.Lin.finish q4 q15 true q9 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q4 q15 2 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 7)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.spot (Nat.pow 11 0))))
     (Tropic.Lin.plus _ _ _ _ _ q38 _ q92) 0 (@Tropic.checked q4 q15 _ 11 rfl rfl) q96 :) :); have q99 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q98) :); have q100 := (Tropic.Step.cmp_link _ q13 _ _ q99
     (Tropic.Step.cmp_z _ _ _ _ q10) :); have q101 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q31 q100 _ (@Tropic.Mag.plus q4 q15 _ _
     (@Tropic.Mag.strong q4 q15 _ q8 q5 _ (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl) q9 _ (Tropic.spot_intro q4 q15 2 q9 11 rfl rfl) q10 q11) _ (@Tropic.Mag.weak q4 q15 _ q13 q9 _ (Tropic.spot_intro q4 q15 2 q9 11 rfl rfl) _ _ q91 q99
     (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.twoMark q4 (Scale.v G)))) (@Tropic.checked q4 q15 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q101 :)
   exact Classical.byContradiction q102)

set_option maxHeartbeats 4000000 in
theorem mark_elastic (mod : P ≼ₐ[(c.q:ℝˢ)] 1) (T) : Elastic c (r.mark T p) where
  mid F H := by
    unfold mark
    (suffices q0 : ∀ (i : NSA.Obj.El T.U), (Scale.res G p * tr F - fill (eval r (ieval T.read i)) F + (Scale.res G p * tr H - fill (eval r (ieval T.read i)) H)) / 2 ≤ Scale.res G p * tr (mid F H) - fill (eval r (ieval T.read i))
       (mid F H) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @instHFiniteOfTestable _ (@instTestableU G c (Play I D) T)
        have q2 := @instNonemptyElU G c (Play I D) T
        let q3 := HDist.measure (HDist.unif T.U)
        have q4 := @HMeasure.slim_of_testable _ q3 (@instTestableU G c (Play I D) T)
        have q5 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q4) (Scale.res G p * tr F) rfl
        have q15 := fun (q6 : Probe) (q7 : NSA.Obj.El q6.obj → NSA.Obj.El T.U) (q8 : Plot q7) => have q9 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) X q6 :); have q10 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) Z q6 :);
          have q11 := (Plot.app (Plot.app (@legal_fill G kx C q6) q9) q10 :); have q12 := (Plot.app (@legal_ieval_const T.U (Play I D) T.read q6) q8 :); have q13 := (Plot.app q11 (Plot.app (@legal_eval G kx C c X Z I D r q6) q12) :);
          have q14 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C X) F q6 :); (Plot.app q13 q14 :)
        let q16 : (Space.{1}) := Space.witness (internalSpace Dyn)
        have q17 := @legal_fun (NSA.Obj.El T.U) (fun x => Scale.R G) (internalSpace Dyn) q16 (instLawElInternalSpaceDyn T.U) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => fill (eval r (ieval T.read i)) F) q15
        have q18 := @instModMassMeasure T.U G (HDist.unif T.U)
        have q19 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El T.U) ravg (instSummatorRElReval q3) (fun i => fill (eval r (ieval T.read i)) F) q17
        have q20 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q4) (Scale.res G p * tr H) rfl
        have q30 := fun (q21 : Probe) (q22 : NSA.Obj.El q21.obj → NSA.Obj.El T.U) (q23 : Plot q22) => have q24 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) X q21 :); have q25 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) Z q21 :);
          have q26 := (Plot.app (Plot.app (@legal_fill G kx C q21) q24) q25 :); have q27 := (Plot.app (@legal_ieval_const T.U (Play I D) T.read q21) q23 :); have q28 := (Plot.app (@legal_eval G kx C c X Z I D r q21) q27 :);
          have q29 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C X) H q21 :); (Plot.app (Plot.app q26 q28) q29 :)
        have q31 := @legal_fun (NSA.Obj.El T.U) (fun x => Scale.R G) (internalSpace Dyn) q16 (instLawElInternalSpaceDyn T.U) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => fill (eval r (ieval T.read i)) H) q30
        have q32 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El T.U) ravg (instSummatorRElReval q3) (fun i => fill (eval r (ieval T.read i)) H) q31
        have q33 := Sums.add _ (Sums.sub _ q5 q19) (Sums.sub _ q20 q32)
        have q34 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q35 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q4) (Scale.res G p * tr (mid F H)) rfl
        have q45 := fun (q36 : Probe) (q37 : NSA.Obj.El q36.obj → NSA.Obj.El T.U) (q38 : Plot q37) => have q39 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) X q36 :); have q40 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) Z q36 :);
          have q41 := (Plot.app (Plot.app (@legal_fill G kx C q36) q39) q40 :); have q42 := (Plot.app (@legal_ieval_const T.U (Play I D) T.read q36) q38 :); have q43 := (Plot.app (@legal_eval G kx C c X Z I D r q36) q42 :);
          have q44 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C X) (mid F H) q36 :); (Plot.app (Plot.app q41 q43) q44 :)
        have q46 := @legal_fun (NSA.Obj.El T.U) (fun x => Scale.R G) (internalSpace Dyn) q16 (instLawElInternalSpaceDyn T.U) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => fill (eval r (ieval T.read i)) (mid F H)) q45
        have q47 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El T.U) ravg (instSummatorRElReval q3) (fun i => fill (eval r (ieval T.read i)) (mid F H)) q46
        have q48 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q4 q18 _ (@instSupportSupp T.U q3)
        have q49 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ (Sums.div _ 2 q33) (Sums.sub _ q35 q47) True.intro q0)); intro i; rw [tr_mid]
    linarith only [fill_mid (r.eval (T.read i)) F H]
  near {F H} e := by
    have t : G.res p * F.tr =ₐ[c.d] G.res p * H.tr := by
      rw [←moment_top,←moment_top]
      change G.res p * _ - G.res p * _ ≺ₐ[c.d] 1
      rw [←mul_sub]
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := Scale.res G p * (moment F ⊤ - moment H ⊤)
       let q3 : (Hy ℝ) := hnatCast (Clock.q c)
       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
       let q7 := Tropic.Step.one q6
       let q9 : (Hy ℝ) := hnatCast (Clock.S c)
       let q10 := Scale.R.val (Scale.res G q9)
       let q11 := Scale.R.val (d F H) ^ 2
       have q13 := fun (q8 : Tropic.Cmp q6 q10 q7 q11) => Iff.mp (@Iff.refl _) e (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q8)
       have q14 := @Iff.mp _ (¬Tropic.Cmp q6 q9 (Scale.v G) q7) (@Iff.refl _) (@And.left _ _ (@Clock.S_trigger G c))
       let q15 := Tropic.Step.two q6
       let q16 := Scale.R.val (Scale.res G q3)
       let q17 := q3 - q16
       let q18 := Tropic.Step.cost q6 q16
       let q19 := Scale.R.val (moment F ⊤) - Scale.R.val (moment H ⊤)
       let q20 := |Scale.R.val (moment F ⊤ - moment H ⊤)|
       let q21 := Tropic.Op.sub q6 q20 q19
       let q22 := Scale.R.val (d F H) * Scale.R.val (1 + dim X)
       let q23 := Scale.R.val (Scale.res G p)
       let q24 := Scale.R.val (Arena.Pt.d (finePt F) (finePt H))
       let q25 := Scale.R.val (dim X)
       let q26 := @HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) q25
       let q27 := q9 - q10
       let q28 : (Tropic.Basis q6) := { base := 53, env := Tropic.fork q6 14 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q17) (Tropic.fork q6 1 (fun h => q7) fun h => q18)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
                                          q16) fun h => Scale.v G) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (Scale.v G)) fun h => q3))) (Tropic.fork q6 10 (Tropic.fork q6 8 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 q3) fun h =>
                                          Tropic.Op.sub q6 p q7) (Tropic.fork q6 9 (fun h => p) fun h => Tropic.Op.neg q6 q19)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => q19) fun h => Tropic.Step.zero q6) (Tropic.fork q6 13 (fun h =>
                                          q21) fun h => q20)))) (Tropic.fork q6 21 (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => Tropic.Op.sub q6 q20 (Tropic.Op.neg q6 q19)) (Tropic.fork q6 16 (fun h => Tropic.Op.sub q6 q20 q22) fun h =>
         q22)) (Tropic.fork q6 19 (Tropic.fork q6 18 (fun h => q11) fun h => q23) (Tropic.fork q6 20 (fun h => q23 * Scale.R.val (moment F ⊤ - moment H ⊤)) fun h => q24))) (Tropic.fork q6 25 (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h =>
         q26) fun h => q9) (Tropic.fork q6 24 (fun h => Tropic.Step.cost q6 q10) fun h => q10)) (Tropic.fork q6 27 (Tropic.fork q6 26 (fun h => q25) fun h => p - q23) (Tropic.fork q6 28 (fun h => q27) fun h => Tropic.Step.cost q6 q9)))) }
       have q29 := Tropic.spot_intro q6 q28 4 (Scale.v G) 53 rfl rfl
       have q30 := Tropic.spot_intro q6 q28 5 (Tropic.Step.cost q6 (Scale.v G)) 53 rfl rfl
       have q31 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 q3 (Scale.v G))
       have q32 := Tropic.Mag.weak _ _ _ q15 _ _ q29 _ _ q30 (Tropic.Step.cost_lb q6 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q14) q31
       have q33 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 5 _ 53 rfl rfl) (@Tropic.Mag.rightMark q6 _ q3 _ (@Tropic.Mag.rootMark q6 _))) _ q32
       have q34 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 1 q7 53 rfl rfl))) _ q33
       have q35 := @Iff.mp _ (¬Tropic.Cmp q6 q3 (Scale.v G) q7) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
       have q36 := Tropic.checked q6 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 1)) (Tropic.Pack.plus
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 4))))))) 53 rfl rfl
       have q37 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) _ _ q29 q35 (Tropic.Step.cmp_z _ _ _ _ q13) _ q34 q36
       have q38 := Tropic.spot_intro q6 q28 7 (Tropic.Step.cost q6 q3) 53 rfl rfl
       have q39 := @Iff.mp _ (¬Tropic.Cmp q6 q15 q3 q7) (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))
       have q40 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q6 q28 6 q3 53 rfl rfl) _ _ q38 (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q39) q31
       have q41 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q28 _ q3 _ (@Tropic.spot_intro q6 q28 7 _ 53 rfl rfl) (@Tropic.Mag.leftMark q6 _ q3 _ (@Tropic.Mag.rootMark q6 _))) _ q40
       have q42 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q28 _ _ (@Tropic.Mag.ofOne q6 q28 _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl))) _ q41
       have q45 := fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q3 q7) => have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 6 q3 53 rfl rfl) q4
         (Tropic.Step.cmp_z _ _ _ _ q13) _ q42 (@Tropic.checked q6 q28 _ 53 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q37 q43) :)
       have q46 := Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q45)
       have q47 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q17) (@Iff.refl _) q46
       have q49 := Tropic.Lin.ofZero _ _ true q16 _ (@Tropic.Lin.rzNeg q6 q28 _ (@Tropic.Lin.radd q6 q28 q17 _ (@Tropic.spot_intro q6 q28 0 q17 53 rfl rfl) q16 _ (Tropic.spot_intro q6 q28 3 q16 53 rfl rfl) q3 _
         (Tropic.spot_intro q6 q28 6 q3 53 rfl rfl) (@Tropic.Op.subRow q6 q3 q16)))
       have q54 := Tropic.spot_intro q6 q28 16 (Tropic.Op.sub q6 q20 q22) 53 rfl rfl
       have q55 := Iff.mp (@RTrop.le G _ _) (@moment_lip G kx C X ⊤ F H)
       have q56 := Tropic.Op.leSub q6 q20 q22
       have q57 := (Iff.mp q56 (by exact_mod_cast q55) : (Tropic.Good q6 true true (Tropic.Op.sub q6 q20 q22)))
       have q62 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q28 _ (@Tropic.Lin.radd q6 q28 q21 _ (Tropic.spot_intro q6 q28 13 q21 53 rfl rfl) q19 _ (@Tropic.spot_intro q6 q28 11 q19 53 rfl rfl) q20 _
         (Tropic.spot_intro q6 q28 14 q20 53 rfl rfl) (@Tropic.Op.subRow q6 q20 q19))) _ (@Tropic.Lin.rzNeg q6 q28 _ (@Tropic.Lin.radd q6 q28 _ _ (@Tropic.spot_intro q6 q28 15 _ 53 rfl rfl) _ _
         (@Tropic.spot_intro q6 q28 10 _ 53 rfl rfl) q20 _ (Tropic.spot_intro q6 q28 14 q20 53 rfl rfl) (@Tropic.Op.subRow q6 q20 _)))
       have q63 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q28 _ _ (@Tropic.spot_intro q6 q28 10 _ 53 rfl rfl) q19 _ (@Tropic.spot_intro q6 q28 11 q19 53 rfl rfl) _ _ (@Tropic.spot_intro q6 q28 12 _ 53 rfl rfl)
         (@Tropic.Op.negRow q6 q19)) _ q62
       have q64 := Tropic.spot_intro q6 q28 12 (Tropic.Step.zero q6) 53 rfl rfl
       have q65 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q6))
       have q66 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q63) (Tropic.Pack.spot (Nat.pow 53 12)) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q64 q65)
       have q69 := Tropic.Lin.ofGood _ _ true q21 false _ _ (@Tropic.spot_intro q6 q28 15 _ 53 rfl rfl) (@Tropic.Op.maxY q6 q19 _)
       have q73 := Tropic.Lin.ofZero _ _ false q19 _ (@Tropic.Lin.rzNeg q6 q28 _ (@Tropic.Lin.radd q6 q28 q21 _ (Tropic.spot_intro q6 q28 13 q21 53 rfl rfl) q19 _ (Tropic.spot_intro q6 q28 11 q19 53 rfl rfl) q20 _
         (Tropic.spot_intro q6 q28 14 q20 53 rfl rfl) (@Tropic.Op.subRow q6 q20 q19)))
       have q88 := Tropic.Lin.ofGood _ _ true q20 false _ _ (Tropic.spot_intro q6 q28 13 q21 53 rfl rfl) (@Tropic.Op.maxX q6 q19 _)
       have q89 := Tropic.Lin.ofGood _ _ true q20 false _ _ (@Tropic.spot_intro q6 q28 15 _ 53 rfl rfl) (@Tropic.Op.maxY q6 q19 _)
       have q90 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 53 13)) q88 (Tropic.Pack.spot (Nat.pow 53 15)) q89
       have q91 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q28 _ q20 _ q63) (Tropic.Pack.spot (Nat.pow 53 12)) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q64 q65)
       have q93 := fun (q87 : ¬Tropic.Good q6 true false q20) => Tropic.Lin.finish q6 q28 true q20 false (Tropic.Pack.spot (Nat.pow 53 14)) (Tropic.spot_intro q6 q28 14 q20 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 10)) (Tropic.Pack.spot (Nat.pow 53 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 13)) (Tropic.Pack.spot (Nat.pow 53 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 14))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
         (Nat.pow 53 15)) (Tropic.Pack.spot (Nat.pow 53 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 14))))))) (Tropic.Pack.spot (Nat.pow 53 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 13)) (Tropic.Pack.spot
         (Nat.pow 53 15)))) (Tropic.Lin.plus _ _ _ _ _ q91 _ q90) 1 (@Tropic.checked q6 q28 _ 53 rfl rfl) q87
       have q102 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl)
       let q103 := Tropic.Mag.join q6 q10 q3
       have q104 := Tropic.Mag.ofUnit _ _ q103 _ (Tropic.Mag.negUnit _ _ _ q102)
       have q108 := Tropic.Mag.ofUnit _ _ q15 _ (Tropic.Mag.negUnit _ _ _ q102)
       have q111 := fun (q109 : Tropic.Good q6 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q109)
       have q120 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 6 q3 53 rfl rfl) q39 (Tropic.Step.cmp_z _ _ _ _ q13)
       have q122 := Tropic.checked q6 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 6))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 6)))))) 53 rfl rfl
       have q124 := fun (q118 : Tropic.Promo q6 true q3 q17) => have q119 := (Tropic.Step.cmp_link _ q15 _ _ (Tropic.Step.promo_cmp _ _ _ _ q118) (Tropic.Step.cmp_z _ _ _ _ q39) :); have q121 := (Tropic.Mag.weak _ _ _ q15 _ _
         (Tropic.spot_intro q6 q28 6 q3 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 0 q17 53 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q118) (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Mag.twoMark q6 (Scale.v G)) :);
         have q123 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 0 q17 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) q47 q119 _ (Tropic.Mag.plus _ _ _ _ q120 _ q121) q122 :); (Tropic.Mag.finish _ _ q123 :)
       have q125 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q28 0 q17 53 rfl rfl) q124
       have q130 := fun (q128 : Tropic.Good q6 true true q3) => have q129 := (Tropic.Step.sign_zero q6 q3 (trop_hnatCast (Clock.q c)) q128 :); (Tropic.Step.cmp_z _ _ _ _ q39 q129 :)
       have q132 := fun (q116 : ¬Tropic.Promo q6 true q3 q16) => have q117 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q28 3 q16 53 rfl rfl) q116 :); have q126 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 53 3))) q117 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 0))) q125 :); have q127 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q28 _ q3 _ (@Tropic.Lin.radd q6 q28 q17 _
         (@Tropic.spot_intro q6 q28 0 q17 53 rfl rfl) q16 _ (Tropic.spot_intro q6 q28 3 q16 53 rfl rfl) q3 _ (Tropic.spot_intro q6 q28 6 q3 53 rfl rfl) (@Tropic.Op.subRow q6 q3 q16))) _ q126 :);
         (Tropic.Lin.finish q6 q28 true q3 true (Tropic.Pack.spot (Nat.pow 53 6)) (Tropic.spot_intro q6 q28 6 q3 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 0)) (Tropic.Pack.spot
            (Nat.pow 53 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 0))))) q127 0
            (@Tropic.checked q6 q28 _ 53 rfl rfl) q130 :)
       have q133 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q132)
       have q134 := Tropic.Step.cmp_link _ q15 _ _ q133 (Tropic.Step.cmp_z _ _ _ _ q39)
       have q135 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q6 q28 3 q16 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 2 q18 53 rfl rfl) (Tropic.Step.cost_lb q6 q16) q134 (Tropic.Mag.rootMark q6 q15)
       have q136 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q6 q28 6 q3 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 3 q16 53 rfl rfl) q133 (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Mag.rootMark q6 q15)
       have q139 := fun (q107 : Tropic.Cmp q6 q15 q18 q7) => have q112 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q28 2 q18 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) q107 q111 (Tropic.Mag.rootMark q6 q15) :);
         have q113 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q28 2 q18 53 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q108 _ q112) (@Tropic.checked q6 q28 _ 53 rfl rfl) :); have q114 := (Tropic.Mag.marked _ _ _ _ _
         (Tropic.spot_intro q6 q28 2 q18 53 rfl rfl) q113 :); have q115 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q15 _ q102) _ q114 :); have q137 := (Tropic.Mag.plus _ _ _ _ q115 _ (Tropic.Mag.plus _ _ _ _ q135 _ q136) :);
         have q138 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 6 q3 53 rfl rfl) q39 (Tropic.Step.cmp_z _ _ _ _ q13) _ q137 (@Tropic.checked q6 q28 _ 53 rfl rfl) :);
         (Tropic.Mag.finish _ _ q138 :)
       have q140 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q6 q28 2 q18 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 3 q16 53 rfl rfl) (Tropic.Step.cost_ub _ _ q139) q111 (Tropic.Mag.twoMark q6 q103)
       have q141 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q6 q103)
       have q142 := Tropic.Mag.plus _ _ _ _ q140 _ (Tropic.Mag.marked _ _ _ _ _ q38 q141)
       have q191 := Tropic.Lin.ofZero _ _ false q23 _ (@Tropic.Lin.rzNeg q6 q28 _ (@Tropic.Lin.radd q6 q28 _ _ (@Tropic.spot_intro q6 q28 27 _ 53 rfl rfl) q23 _ (Tropic.spot_intro q6 q28 19 q23 53 rfl rfl) p _
         (Tropic.spot_intro q6 q28 9 p 53 rfl rfl) (@Tropic.Op.subRow q6 p q23)))
       have q197 := Tropic.spot_intro q6 q28 8 (Tropic.Op.sub q6 p q7) 53 rfl rfl
       have q198 := @Iff.mp (p ≤ 1) (Tropic.Good q6 true true (Tropic.Op.sub q6 p q7)) (Tropic.Op.leSub q6 p q7) (@le_one G kx C c X Z I D r P p h L)
       have q208 := fun (q194 : ¬Tropic.Cmp q6 (Scale.v G) p q7) => have q203 := (fun (q201 : Tropic.Good q6 true true p) => have q202 := (Tropic.Step.sign_zero q6 p (@nonneg G kx C c X Z I D r P p h L) q201 :);
         (Tropic.Step.cmp_z _ _ _ _ q194 q202 :) :); have q205 := (fun (q195 : ¬Tropic.Cmp q6 q15 p q7) => have q196 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) q195 :);
         have q199 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 1))) q196 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 8))) (Tropic.Lin.ofGood _ _ _ p _ _ _ q197 q198) :);
         have q200 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q28 _ p _ (@Tropic.Lin.radd q6 q28 _ _ (@Tropic.spot_intro q6 q28 8 _ 53 rfl rfl) q7 _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) p _
         (Tropic.spot_intro q6 q28 9 p 53 rfl rfl) (@Tropic.Op.subRow q6 p q7))) _ q199 :); (Tropic.Lin.finish q6 q28 true p true (Tropic.Pack.spot (Nat.pow 53 9)) (Tropic.spot_intro q6 q28 9 p 53 rfl rfl) (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 8)) (Tropic.Pack.spot (Nat.pow 53 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 1)))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 8))))) q200 0 (@Tropic.checked q6 q28 _ 53 rfl rfl) q203 :) :); have q206 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q28 9 p 53 rfl rfl) _ _
         (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) (Classical.byContradiction q205) (Tropic.Step.cmp_z _ _ _ _ q194) (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q207 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 9 p 53 rfl rfl) q194 (Tropic.Step.cmp_z _ _ _ _ q13) _ q206 (@Tropic.checked q6 q28 _ 53 rfl rfl) :); (Tropic.Mag.finish _ _ q207 :)
       have q209 := Tropic.Op.impApp _ _ (@Scale.res_approx G p) (Classical.byContradiction q208)
       have q210 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 (p - q23)) (@Iff.refl _) q209
       have q214 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q102)
       have q216 := Tropic.Mag.plus _ _ _ _ q214 _ (@Tropic.Mag.plus q6 q28 _ _ (@Tropic.Mag.weak q6 q28 _ q15 q18 _ (Tropic.spot_intro q6 q28 2 q18 53 rfl rfl) q16 _ (Tropic.spot_intro q6 q28 3 q16 53 rfl rfl)
         (Tropic.Step.cost_ub _ _ q139) q111 (Tropic.Mag.twoMark q6 (Scale.v G))) _ (@Tropic.Mag.weak q6 q28 _ _ q16 _ (Tropic.spot_intro q6 q28 3 q16 53 rfl rfl) q7 _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) (@Scale.R.mod G _) q134
         (@Tropic.Mag.rootMark q6 _)))
       have q217 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q28 2 q18 53 rfl rfl) _ q216 (@Tropic.checked q6 q28 _ 53 rfl rfl)
       have q250 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q103)
       have q251 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q28 24 _ 53 rfl rfl) q250
       have q252 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q103 _ q102) _ q251
       have q257 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q28 _ _ _ q30 (@Tropic.Mag.rightMark q6 _ q9 _ (@Tropic.Mag.rootMark q6 _))) _ (@Tropic.Mag.weak q6 q28 _ q15 _ _ q29 _ _ q30 (Tropic.Step.cost_lb q6 (Scale.v G))
         (Tropic.Step.cmp_z _ _ _ _ q14) (@Tropic.Mag.twoMark q6 _))
       have q258 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q28 _ _ q102) _ q257
       have q259 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) _ _ q29 q14 (Tropic.Step.cmp_z _ _ _ _ q13) _ q258 q36
       have q260 := Tropic.spot_intro q6 q28 29 (Tropic.Step.cost q6 q9) 53 rfl rfl
       have q261 := @Iff.mp _ (¬Tropic.Cmp q6 q3 q9 q7) (@Iff.refl _) (@And.right _ _ (@Clock.S_trigger G c))
       have q262 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 q9 (Scale.v G))
       have q263 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q6 q28 23 q9 53 rfl rfl) _ _ q260 (Tropic.Step.cost_lb q6 q9) (Tropic.Step.cmp_z _ _ _ _ q261) q262
       have q264 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q28 _ q9 _ (@Tropic.spot_intro q6 q28 29 _ 53 rfl rfl) (@Tropic.Mag.leftMark q6 _ q9 _ (@Tropic.Mag.rootMark q6 _))) _ q263
       have q265 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q28 _ _ q102) _ q264
       have q268 := fun (q256 : ¬Tropic.Cmp q6 (Scale.v G) q9 q7) => have q266 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 23 q9 53 rfl rfl) q256
         (Tropic.Step.cmp_z _ _ _ _ q13) _ q265 (@Tropic.checked q6 q28 _ 53 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q259 q266) :)
       have q269 := Tropic.Op.impApp _ _ (@Scale.res_approx G q9) (Classical.byContradiction q268)
       have q270 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q27) (@Iff.refl _) q269
       have q272 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ q260
       have q275 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q6 q28 23 q9 53 rfl rfl) _ _ q260 (Tropic.Step.cost_lb q6 q9) (Tropic.Step.cmp_z _ _ _ _ q261) (Tropic.Mag.twoMark q6 q3)
       have q277 := Tropic.Mag.ofUnit _ _ q3 _ q102
       have q279 := fun (q273 : Tropic.Cmp q6 q15 (Tropic.Step.cost q6 q9) q7) => have q274 := (Tropic.Mag.forceMark _ _ _ _ _ q260 _ (@Tropic.Mag.plus q6 q28 q3 _ (@Tropic.Mag.ofUnit q6 q28 q3 _ (Tropic.Mag.negUnit _ _ _ q102)) _
         (@Tropic.Mag.weak q6 q28 q3 q15 _ _ q260 q7 _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) q273 (@Tropic.Step.cmp_link q6 q15 q9 _ (Tropic.Step.cost_lb q6 q9) (Tropic.Step.cmp_z _ _ _ _ q261)) (@Tropic.Mag.twoMark q6 q3)))
         (@Tropic.checked q6 q28 _ 53 rfl rfl) :); have q276 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q260 q274) _ q275 :); have q278 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) _ _
         (Tropic.spot_intro q6 q28 23 q9 53 rfl rfl) q261 (Tropic.Step.cmp_z _ _ _ _ q13) _ (Tropic.Mag.plus _ _ _ _ q277 _ q276) (@Tropic.checked q6 q28 _ 53 rfl rfl) :); (Tropic.Mag.finish _ _ q278 :)
       have q280 := Tropic.Step.cmp_link _ q15 _ _ (Tropic.Step.cost_lb q6 q9) (Tropic.Step.cmp_z _ _ _ _ q261)
       have q281 := Tropic.Mag.weak _ _ _ q15 _ _ q260 _ _ (Tropic.spot_intro q6 q28 23 q9 53 rfl rfl) (Tropic.Step.cost_ub _ _ q279) q280 (Tropic.Mag.twoMark q6 (Scale.v G))
       have q285 := fun (q255 : Tropic.Promo q6 true q9 q27) => have q271 := (Tropic.Step.cmp_link _ q15 _ _ (Tropic.Step.promo_cmp _ _ _ _ q255) (Tropic.Step.cmp_z _ _ _ _ q261) :); have q282 := (Tropic.Mag.weak _ _ _ q15 _ _
         (Tropic.spot_intro q6 q28 23 q9 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 28 q27 53 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q255) (Tropic.Step.cmp_z _ _ _ _ q261) (Tropic.Mag.twoMark q6 (Scale.v G)) :);
         have q283 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q214 _ q272) _ (Tropic.Mag.plus _ _ _ _ q281 _ q282) :); have q284 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 28 q27 53 rfl rfl) _ _
         (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) q270 q271 _ q283 (@Tropic.checked q6 q28 _ 53 rfl rfl) :); (Tropic.Mag.finish _ _ q284 :)
       have q286 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q28 28 q27 53 rfl rfl) q285
       have q291 := fun (q289 : Tropic.Good q6 true true q9) => have q290 := (Tropic.Step.sign_zero q6 q9 (trop_hnatCast (Clock.S c)) q289 :); (Tropic.Step.cmp_z _ _ _ _ q261 q290 :)
       have q293 := fun (q253 : ¬Tropic.Promo q6 true q9 q10) => have q254 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q28 25 q10 53 rfl rfl) q253 :); have q287 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 53 25))) q254 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 28))) q286 :); have q288 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q28 _ q9 _ (@Tropic.Lin.radd q6 q28 q27 _
         (@Tropic.spot_intro q6 q28 28 q27 53 rfl rfl) q10 _ (Tropic.spot_intro q6 q28 25 q10 53 rfl rfl) q9 _ (Tropic.spot_intro q6 q28 23 q9 53 rfl rfl) (@Tropic.Op.subRow q6 q9 q10))) _ q287 :);
         (Tropic.Lin.finish q6 q28 true q9 true (Tropic.Pack.spot (Nat.pow 53 23)) (Tropic.spot_intro q6 q28 23 q9 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 28)) (Tropic.Pack.spot
            (Nat.pow 53 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 23)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 28))))) q288 0
            (@Tropic.checked q6 q28 _ 53 rfl rfl) q291 :)
       have q294 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q293)
       have q295 := Tropic.Step.cmp_link _ q15 _ _ q294 (Tropic.Step.cmp_z _ _ _ _ q261)
       have q296 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q6 q28 25 q10 53 rfl rfl) _ _ (@Tropic.spot_intro q6 q28 24 _ 53 rfl rfl) (Tropic.Step.cost_lb q6 q10) q295 (Tropic.Mag.twoMark q6 q103)
       have q297 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q6 q28 23 q9 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 25 q10 53 rfl rfl) q294 (Tropic.Step.cmp_z _ _ _ _ q261) (Tropic.Mag.twoMark q6 q103)
       have q298 := Tropic.Mag.plus _ _ _ _ q252 _ (Tropic.Mag.plus _ _ _ _ q296 _ q297)
       have q299 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 23 q9 53 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Clock.S_trigger G c)))
         (Tropic.Step.cmp_z _ _ _ _ q13) _ q298 (@Tropic.checked q6 q28 _ 53 rfl rfl)
       have q347 := Tropic.checked q6 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 1)) (Tropic.Pack.spot (Nat.pow 53 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 22))))
         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 26))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 53 22))) 1))) 53 rfl rfl
       have q360 := @Iff.mp _ (Tropic.Cmp q6 q16 q25 q7) (@RTrop.grow G (Clock.d c) (dim X) 1) (@vol _ kx C _ _ p I D X Z h r L mod)
       have q553 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q132)
       have q557 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q6 q28 2 q18 53 rfl rfl)
       have q559 := Tropic.checked q6 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 53 1))) (Tropic.Pack.spot (Nat.pow 53 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 0))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 3))))))) 53 rfl rfl
       have q561 := fun (q1 : ¬Much (Clock.d c) q2 1) => have q83 := (fun (q82 : ¬Grow (Clock.d c) 1 q2) => q1 (@Iff.mpr _ _ (@Iff.refl _) q82) :); have q84 := (@Iff.mp _ (Tropic.Cmp q6 q16 q7 (q23 * Scale.R.val (moment F ⊤ - moment H ⊤)))
         (@RTrop.grow G (Clock.d c) 1 q2) (Classical.byContradiction q83) :); have q86 := (fun (q81 : Tropic.Good q6 false false q19) => Tropic.Step.cmp_link _ _ _ _ q84 (Tropic.Step.cmp_z _ _ _ _ q13)
         (@Tropic.Step.prod_right q6 q23 q19 _ rfl q81) :); have q105 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q6 q28 q103 _ (@Tropic.Mag.ofMul q6 q28 q23 _ (@Tropic.spot_intro q6 q28 19 q23 53 rfl rfl) q19 _
         (Tropic.spot_intro q6 q28 11 q19 53 rfl rfl) _ _ (@Tropic.spot_intro q6 q28 20 _ 53 rfl rfl) rfl (@Tropic.Step.cmp_link q6 q16 q7 _ q84 (Tropic.Step.cmp_z _ _ _ _ q13)))) 2 :); have q106 := (Tropic.Mag.plus _ _ _ _
         (Tropic.Mag.times _ _ _ _ q104 3) _ q105 :); have q213 := (fun (q211 : Tropic.Good q6 false false q23) => Tropic.Step.cmp_link _ _ _ _ q84 (Tropic.Step.cmp_z _ _ _ _ q13) (@Tropic.Step.prod_left q6 q23 q19 _ rfl q211) :);
         have q215 := (Tropic.Mag.plus _ _ _ _ q214 _ (@Tropic.Mag.ofUnit q6 q28 _ _ (@Tropic.Mag.ofMul q6 q28 q23 _ (Tropic.spot_intro q6 q28 19 q23 53 rfl rfl) q19 _ (Tropic.spot_intro q6 q28 11 q19 53 rfl rfl) _ _
         (@Tropic.spot_intro q6 q28 20 _ 53 rfl rfl) rfl (@Tropic.Step.cmp_link q6 q16 q7 _ q84 (Tropic.Step.cmp_z _ _ _ _ q13)))) :); have q218 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) _ _
         (@Tropic.spot_intro q6 q28 20 _ 53 rfl rfl) q84 (Tropic.Step.cmp_z _ _ _ _ q13) q217 :); have q219 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q28 11 q19 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl)
         (@Scale.R.mod G (moment F ⊤ - moment H ⊤)) q86 (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q223 := (fun (q193 : Tropic.Cmp q6 q15 q23 (p - q23)) => have q220 := (Tropic.Mag.weak _ _ _ _ _ _
         (Tropic.spot_intro q6 q28 19 q23 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 27 (p - q23) 53 rfl rfl) q193 q213 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q221 := (Tropic.Mag.plus _ _ _ _ q218 _
         (Tropic.Mag.plus _ _ _ _ q219 _ q220) :); have q222 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 27 (p - q23) 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) q210
         (Tropic.Step.cmp_link _ _ _ _ q193 q213) _ (Tropic.Mag.plus _ _ _ _ q215 _ q221) (@Tropic.checked q6 q28 _ 53 rfl rfl) :); (Tropic.Mag.finish _ _ q222 :) :); have q224 := (Tropic.Lin.ofSmall _ _ false _ false _ _
         (Tropic.spot_intro q6 q28 27 (p - q23) 53 rfl rfl) q223 :); have q227 := (fun (q190 : ¬Tropic.Cmp q6 q15 q23 p) => have q192 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q28 9 p 53 rfl rfl) q190 :);
         have q225 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 9))) q192 (Tropic.Pack.spot (Nat.pow 53 27)) q224 :); (Tropic.Lin.finish q6 q28 false q23 true (Tropic.Pack.spot (Nat.pow 53 19))
         (Tropic.spot_intro q6 q28 19 q23 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 27)) (Tropic.Pack.spot (Nat.pow 53 19))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 53 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 9))) (Tropic.Pack.spot (Nat.pow 53 27)))) (Tropic.Lin.plus _ _ _ _ _ q191 _ q225) 0 (@Tropic.checked q6 q28 _ 53 rfl rfl) q213 :) :);
         have q228 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q28 19 q23 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 9 p 53 rfl rfl) (Classical.byContradiction q227) q213 (Tropic.Mag.twoMark q6 q103) :); have q241 := (fun
         (q238 : Tropic.Good q6 true true p) => have q239 := (Tropic.Step.sign_zero q6 p (@nonneg G kx C c X Z I D r P p h L) q238 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q227) q213 q239 :) :); have q243 := (fun
         (q234 : ¬Tropic.Cmp q6 q15 p q7) => have q235 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) q234 :); have q236 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 53 1))) q235 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 8))) (Tropic.Lin.ofGood _ _ _ p _ _ _ q197 q198) :); have q237 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q28 _ p _
         (@Tropic.Lin.radd q6 q28 _ _ q197 q7 _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) p _ (Tropic.spot_intro q6 q28 9 p 53 rfl rfl) (@Tropic.Op.subRow q6 p q7))) _ q236 :); (Tropic.Lin.finish q6 q28 true p true (Tropic.Pack.spot
         (Nat.pow 53 9)) (Tropic.spot_intro q6 q28 9 p 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 8)) (Tropic.Pack.spot (Nat.pow 53 1))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 53 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 8))))) q237 0 (@Tropic.checked q6 q28 _ 53 rfl rfl) q241 :) :);
         have q244 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q227) q213 :); have q245 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q28 9 p 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl)
         (Classical.byContradiction q243) q244 (Tropic.Mag.twoMark q6 q103) :); have q549 := (fun (q50 : Tropic.Cmp q6 q15 q16 q3) => have q143 := (Tropic.Mag.plus _ _ _ _ q142 _ (@Tropic.Mag.plus q6 q28 q103 _
         (@Tropic.Mag.weak q6 q28 q103 q15 q3 _ (Tropic.spot_intro q6 q28 6 q3 53 rfl rfl) _ _ q38 (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Mag.twoMark q6 q103)) _ (@Tropic.Mag.weak q6 q28 q103 q15 q16 _
         (Tropic.spot_intro q6 q28 3 q16 53 rfl rfl) q3 _ (Tropic.spot_intro q6 q28 6 q3 53 rfl rfl) q50 q134 (Tropic.Mag.twoMark q6 q103))) :); have q144 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q28 2 q18 53 rfl rfl) _ q143
         (@Tropic.checked q6 q28 _ 53 rfl rfl) :); have q145 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) _ _ (@Tropic.spot_intro q6 q28 20 _ 53 rfl rfl) q84 (Tropic.Step.cmp_z _ _ _ _ q13) q144 :);
         have q359 := (fun (q153 : Tropic.Good q6 false false q25) => have q303 := (Tropic.Lin.ofGood _ _ _ q26 _ _ _ (Tropic.spot_intro q6 q28 26 q25 53 rfl rfl) (Tropic.Step.of_zero q6 q25 true q153) :); have q310 := (fun
         (q166 : Tropic.Cmp q6 q15 q19 q20) => have q173 := (fun (q171 : Tropic.Good q6 true true q20) => have q172 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q93) q171 :); (Tropic.Step.cmp_link _ _ _ _ q166 q86 q172 :) :);
         have q175 := (fun (q167 : ¬Tropic.Promo q6 true q20 q22) => have q168 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q28 17 q22 53 rfl rfl) q167 :); have q169 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 53 17))) q168 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 16))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q54 q57) :); have q170 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q28 _ q20 _
         (@Tropic.Lin.radd q6 q28 _ _ q54 q22 _ (Tropic.spot_intro q6 q28 17 q22 53 rfl rfl) q20 _ (Tropic.spot_intro q6 q28 14 q20 53 rfl rfl) (@Tropic.Op.subRow q6 q20 q22))) _ q169 :); (Tropic.Lin.finish q6 q28 true q20 true
         (Tropic.Pack.spot (Nat.pow 53 14)) (Tropic.spot_intro q6 q28 14 q20 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 16)) (Tropic.Pack.spot (Nat.pow 53 17))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 53 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 16))))) q170 0 (@Tropic.checked q6 q28 _ 53 rfl rfl) q173 :) :);
         have q179 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q175) :); have q182 := (fun (q178 : Tropic.Good q6 false false q11) => have q180 := (Tropic.Step.prod_left q6 q24 q26 q22 rfl (@Iff.mp _ _
         (@Tropic.Step.pow_zero_link q6 q24 q11 1 rfl) q178) :); (Tropic.Step.cmp_link _ q15 _ _ q179 (Tropic.Step.cmp_link _ _ _ _ q166 q86) q180 :) :); have q183 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q6 q28 q103 _
         (@Tropic.Mag.ofMul q6 q28 q24 _ (Tropic.spot_intro q6 q28 21 q24 53 rfl rfl) q26 _ (Tropic.spot_intro q6 q28 22 q26 53 rfl rfl) q22 _ (Tropic.spot_intro q6 q28 17 q22 53 rfl rfl) rfl (@Tropic.Step.cmp_link q6 q15 q20 q22 q179
         (Tropic.Step.cmp_link _ _ _ _ q166 q86)))) 2 :); have q186 := (fun (q184 : Tropic.Good q6 false false q24) => Tropic.Step.cmp_link _ q15 _ _ q179 (Tropic.Step.cmp_link _ _ _ _ q166 q86)
         (Tropic.Step.prod_left q6 q24 q26 q22 rfl q184) :); have q187 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q28 21 q24 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 18 q11 53 rfl rfl) _ rfl q186 :);
         have q188 := (Tropic.Mag.ofUnit _ _ q103 _ (Tropic.Mag.negUnit _ _ _ q187) :); have q189 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q145 2) _ (Tropic.Mag.plus _ _ _ _ q183 _ q188) :);
         have q229 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q228 2) _ (@Tropic.Mag.times q6 q28 q103 _ (@Tropic.Mag.weak q6 q28 q103 q15 q20 _ (Tropic.spot_intro q6 q28 14 q20 53 rfl rfl) q22 _
         (Tropic.spot_intro q6 q28 17 q22 53 rfl rfl) q179 (Tropic.Step.cmp_link _ _ _ _ q166 q86) (Tropic.Mag.twoMark q6 q103)) 2) :); have q232 := (fun (q230 : Tropic.Good q6 false false q26) => Tropic.Step.cmp_link _ q15 _ _ q179
         (Tropic.Step.cmp_link _ _ _ _ q166 q86) (Tropic.Step.prod_right q6 q24 q26 q22 rfl q230) :); have q246 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q28 q103 _ (@Tropic.Mag.weak q6 q28 q103 q15 q19 _
         (Tropic.spot_intro q6 q28 11 q19 53 rfl rfl) q20 _ (Tropic.spot_intro q6 q28 14 q20 53 rfl rfl) q166 q86 (Tropic.Mag.twoMark q6 q103)) 2) _ (Tropic.Mag.times _ _ _ _ q245 2) :); have q301 := (fun
         (q177 : Tropic.Cmp q6 q15 q26 q7) => have q233 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q28 22 q26 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) q177 q232 (Tropic.Mag.twoMark q6 q103) :);
         have q247 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q233 2) _ q246 :); have q248 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q106 _ q189) _ (Tropic.Mag.plus _ _ _ _ q229 _ q247) :);
         have q249 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 18 q11 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) q13 q182 _ q248 (@Tropic.checked q6 q28 _ 53 rfl rfl) :); (Tropic.Mag.finish _ _
         (Tropic.Mag.joinOut _ _ _ _ q249 q299) :) :); have q302 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) q301 :); have q304 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 53 1))) q302 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 26))) q303 :); have q305 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q28 _ q26 _ (@Tropic.Lin.radd q6 q28 q7 _
         (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) q25 _ (Tropic.spot_intro q6 q28 26 q25 53 rfl rfl) q26 _ (Tropic.spot_intro q6 q28 22 q26 53 rfl rfl) rfl)) _ q304 :); have q307 := (fun (q176 : ¬Tropic.Good q6 true true q26) =>
         Tropic.Lin.finish q6 q28 true q26 true (Tropic.Pack.spot (Nat.pow 53 22)) (Tropic.spot_intro q6 q28 22 q26 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 1)) (Tropic.Pack.spot
         (Nat.pow 53 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 22)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 26))))) q305 0
         (@Tropic.checked q6 q28 _ 53 rfl rfl) q176 :); have q308 := (Tropic.Step.prod_sign q6 q24 q26 q22 rfl false true (@Iff.mp _ _ (@RTrop.le G _ _) (@Arena.Pt.d_nonneg G _ _ _ _)) (Classical.byContradiction q307) :);
         (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q175) q308 :) :); have q311 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q28 14 q20 53 rfl rfl) q310 :); have q315 := (fun
         (q165 : ¬Tropic.Cmp q6 q15 q19 q21) => have q312 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q28 13 q21 53 rfl rfl) q165 :); have q313 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 53 14))) q311 (Tropic.Pack.spot (Nat.pow 53 13)) q312 :); (Tropic.Lin.finish q6 q28 false q19 true (Tropic.Pack.spot (Nat.pow 53 11)) (Tropic.spot_intro q6 q28 11 q19 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 13)) (Tropic.Pack.spot (Nat.pow 53 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 53 14))) (Tropic.Pack.spot (Nat.pow 53 13)))) (Tropic.Lin.plus _ _ _ _ _ q73 _ q313) 0 (@Tropic.checked q6 q28 _ 53 rfl rfl) q86 :) :); have q318 := (fun (q164 : Tropic.Good q6 true true q21) =>
         have q316 := (Tropic.Step.sign_zero _ q21 (@Tropic.Op.maxX q6 q19 _) q164 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q315) q86 q316 :) :); have q320 := (fun (q160 : ¬Tropic.Promo q6 true q21 q20) =>
         have q161 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q28 14 q20 53 rfl rfl) q160 :); have q162 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 14))) q161 2 :);
         have q163 := (Tropic.Lin.plus _ _ _ _ _ q162 (Tropic.Pack.spot (Nat.pow 53 15)) q69 :); (Tropic.Lin.finish q6 q28 true q21 true (Tropic.Pack.spot (Nat.pow 53 13)) (Tropic.spot_intro q6 q28 13 q21 53 rfl rfl) (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 10)) (Tropic.Pack.spot (Nat.pow 53 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 12)))) (Tropic.Pack.plus
         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 13)) (Tropic.Pack.spot (Nat.pow 53 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 14))))) (Tropic.Pack.swap (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 15)) (Tropic.Pack.spot (Nat.pow 53 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 14))))))) (Tropic.Pack.spot (Nat.pow 53 12))) (Tropic.Pack.plus (Tropic.Pack.times
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 14))) 2) (Tropic.Pack.spot (Nat.pow 53 15)))) (Tropic.Lin.plus _ _ _ _ _ q66 _ q163) 0 (@Tropic.checked q6 q28 _ 53 rfl rfl) q318 :) :); have q321 := (Tropic.Step.promo_cmp _ _ _ _
         (Classical.byContradiction q320) :); have q322 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q315) q86 :); have q324 := (fun (q159 : Tropic.Good q6 true true q20) => have q323 := (Tropic.Step.sign_zero _ _
         (Classical.byContradiction q93) q159 :); (Tropic.Step.cmp_link _ q15 _ _ q321 q322 q323 :) :); have q326 := (fun (q155 : ¬Tropic.Promo q6 true q20 q22) => have q156 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
         (Tropic.spot_intro q6 q28 17 q22 53 rfl rfl) q155 :); have q157 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 17))) q156 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 16)))
         (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q54 q57) :); have q158 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q28 _ q20 _ (@Tropic.Lin.radd q6 q28 _ _ q54 q22 _ (Tropic.spot_intro q6 q28 17 q22 53 rfl rfl) q20 _
         (Tropic.spot_intro q6 q28 14 q20 53 rfl rfl) (@Tropic.Op.subRow q6 q20 q22))) _ q157 :); (Tropic.Lin.finish q6 q28 true q20 true (Tropic.Pack.spot (Nat.pow 53 14)) (Tropic.spot_intro q6 q28 14 q20 53 rfl rfl) (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 16)) (Tropic.Pack.spot (Nat.pow 53 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 53 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 16))))) q158 0 (@Tropic.checked q6 q28 _ 53 rfl rfl) q324 :) :); have q327 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q326) :); have q330 := (fun
         (q154 : Tropic.Good q6 false false q11) => have q328 := (Tropic.Step.prod_left q6 q24 q26 q22 rfl (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 q24 q11 1 rfl) q154) :); (Tropic.Step.cmp_link _ q15 _ _ q327
         (Tropic.Step.cmp_link _ q15 _ _ q321 q322) q328 :) :); have q331 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q6 q28 q103 _ (@Tropic.Mag.ofMul q6 q28 q24 _ (Tropic.spot_intro q6 q28 21 q24 53 rfl rfl) q26 _
         (Tropic.spot_intro q6 q28 22 q26 53 rfl rfl) q22 _ (Tropic.spot_intro q6 q28 17 q22 53 rfl rfl) rfl (@Tropic.Step.cmp_link q6 q15 q20 q22 q327 (Tropic.Step.cmp_link _ q15 _ _ q321 q322)))) 2 :); have q334 := (fun
         (q332 : Tropic.Good q6 false false q24) => Tropic.Step.cmp_link _ q15 _ _ q327 (Tropic.Step.cmp_link _ q15 _ _ q321 q322) (Tropic.Step.prod_left q6 q24 q26 q22 rfl q332) :); have q335 := (Tropic.Mag.ofPow _ _ _ _
         (Tropic.spot_intro q6 q28 21 q24 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 18 q11 53 rfl rfl) _ rfl q334 :); have q336 := (Tropic.Mag.ofUnit _ _ q103 _ (Tropic.Mag.negUnit _ _ _ q335) :); have q337 := (Tropic.Mag.plus _ _ _ _
         (Tropic.Mag.times _ _ _ _ q145 2) _ (Tropic.Mag.plus _ _ _ _ q331 _ q336) :); have q338 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q228 2) _ (@Tropic.Mag.plus q6 q28 q103 _ (@Tropic.Mag.times q6 q28 q103 _
         (@Tropic.Mag.weak q6 q28 q103 q15 q19 _ (Tropic.spot_intro q6 q28 11 q19 53 rfl rfl) q21 _ (Tropic.spot_intro q6 q28 13 q21 53 rfl rfl) (Classical.byContradiction q315) q86 (Tropic.Mag.twoMark q6 q103)) 2) _
         (@Tropic.Mag.times q6 q28 q103 _ (@Tropic.Mag.weak q6 q28 q103 q15 q21 _ (Tropic.spot_intro q6 q28 13 q21 53 rfl rfl) q20 _ (Tropic.spot_intro q6 q28 14 q20 53 rfl rfl) q321 q322 (Tropic.Mag.twoMark q6 q103)) 2)) :);
         have q343 := (fun (q340 : Tropic.Good q6 true true q26) => have q341 := (Tropic.Step.prod_sign q6 q24 q26 q22 rfl false true (@Iff.mp _ _ (@RTrop.le G _ _) (@Arena.Pt.d_nonneg G _ _ _ _)) q340 :); (Tropic.Step.promo_sign _ _ _ _
         (Classical.byContradiction q326) q341 :) :); have q349 := (fun (q339 : ¬Tropic.Cmp q6 q15 q26 q7) => have q344 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) q339 :);
         have q345 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 1))) q344 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 26))) q303 :); have q346 := (Tropic.Lin.plus _ _ _ _ _
         (@Tropic.Lin.ofZero q6 q28 _ q26 _ (@Tropic.Lin.radd q6 q28 q7 _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) q25 _ (Tropic.spot_intro q6 q28 26 q25 53 rfl rfl) q26 _ (Tropic.spot_intro q6 q28 22 q26 53 rfl rfl) rfl)) _ q345 :);
         (Tropic.Lin.finish q6 q28 true q26 true (Tropic.Pack.spot (Nat.pow 53 22)) (Tropic.spot_intro q6 q28 22 q26 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 1)) (Tropic.Pack.spot
         (Nat.pow 53 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 22)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 26))))) q346 0 q347 q343 :) :);
         have q352 := (fun (q350 : Tropic.Good q6 false false q26) => Tropic.Step.cmp_link _ q15 _ _ q327 (Tropic.Step.cmp_link _ q15 _ _ q321 q322) (Tropic.Step.prod_right q6 q24 q26 q22 rfl q350) :);
         have q353 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q28 22 q26 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) (Classical.byContradiction q349) q352 (Tropic.Mag.twoMark q6 q103) :);
         have q354 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q353 2) _ (Tropic.Mag.times _ _ _ _ q245 2) :); have q355 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q28 q103 _ (@Tropic.Mag.weak q6 q28 q103 q15 q20 _
         (Tropic.spot_intro q6 q28 14 q20 53 rfl rfl) q22 _ (Tropic.spot_intro q6 q28 17 q22 53 rfl rfl) q327 (Tropic.Step.cmp_link _ q15 _ _ q321 q322) (Tropic.Mag.twoMark q6 q103)) 2) _ q354 :); have q356 := (Tropic.Mag.plus _ _ _ _
         (Tropic.Mag.plus _ _ _ _ q106 _ q337) _ (Tropic.Mag.plus _ _ _ _ q338 _ q355) :); have q357 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 18 q11 53 rfl rfl) _ _
         (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) q13 q330 _ q356 (@Tropic.checked q6 q28 _ 53 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q357 q299) :) :); have q361 := (Tropic.Mag.weak _ _ _ _ _ _
         (Tropic.spot_intro q6 q28 26 q25 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) q360 q359 q144 :); have q470 := (fun (q367 : ¬Tropic.Good q6 true false q25) => have q415 := (Tropic.Lin.ofGood _ _ true q26 true _ _
         (Tropic.spot_intro q6 q28 26 q25 53 rfl rfl) (Tropic.Step.sign_cover _ _ q367) :); have q422 := (fun (q380 : Tropic.Cmp q6 q15 q19 q20) => have q387 := (fun (q385 : Tropic.Good q6 true true q20) =>
         have q386 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q93) q385 :); (Tropic.Step.cmp_link _ _ _ _ q380 q86 q386 :) :); have q389 := (fun (q381 : ¬Tropic.Promo q6 true q20 q22) =>
         have q382 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q28 17 q22 53 rfl rfl) q381 :); have q383 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 17))) q382 (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 53 16))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q54 q57) :); have q384 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q28 _ q20 _ (@Tropic.Lin.radd q6 q28 _ _ q54 q22 _
         (Tropic.spot_intro q6 q28 17 q22 53 rfl rfl) q20 _ (Tropic.spot_intro q6 q28 14 q20 53 rfl rfl) (@Tropic.Op.subRow q6 q20 q22))) _ q383 :); (Tropic.Lin.finish q6 q28 true q20 true (Tropic.Pack.spot (Nat.pow 53 14))
         (Tropic.spot_intro q6 q28 14 q20 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 16)) (Tropic.Pack.spot (Nat.pow 53 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 14))))
         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 16))))) q384 0 (@Tropic.checked q6 q28 _ 53 rfl rfl) q387 :) :); have q393 := (Tropic.Step.promo_cmp _ _ _ _
         (Classical.byContradiction q389) :); have q396 := (fun (q392 : Tropic.Good q6 false false q11) => have q394 := (Tropic.Step.prod_left q6 q24 q26 q22 rfl (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 q24 q11 1 rfl) q392) :);
         (Tropic.Step.cmp_link _ q15 _ _ q393 (Tropic.Step.cmp_link _ _ _ _ q380 q86) q394 :) :); have q397 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q6 q28 q103 _ (@Tropic.Mag.ofMul q6 q28 q24 _
         (Tropic.spot_intro q6 q28 21 q24 53 rfl rfl) q26 _ (Tropic.spot_intro q6 q28 22 q26 53 rfl rfl) q22 _ (Tropic.spot_intro q6 q28 17 q22 53 rfl rfl) rfl (@Tropic.Step.cmp_link q6 q15 q20 q22 q393
         (Tropic.Step.cmp_link _ _ _ _ q380 q86)))) 2 :); have q400 := (fun (q398 : Tropic.Good q6 false false q24) => Tropic.Step.cmp_link _ q15 _ _ q393 (Tropic.Step.cmp_link _ _ _ _ q380 q86)
         (Tropic.Step.prod_left q6 q24 q26 q22 rfl q398) :); have q401 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q28 21 q24 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 18 q11 53 rfl rfl) _ rfl q400 :);
         have q402 := (Tropic.Mag.ofUnit _ _ q103 _ (Tropic.Mag.negUnit _ _ _ q401) :); have q403 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q145 2) _ (Tropic.Mag.plus _ _ _ _ q397 _ q402) :); have q406 := (fun
         (q404 : Tropic.Good q6 false false q26) => Tropic.Step.cmp_link _ q15 _ _ q393 (Tropic.Step.cmp_link _ _ _ _ q380 q86) (Tropic.Step.prod_right q6 q24 q26 q22 rfl q404) :); have q413 := (fun (q391 : Tropic.Cmp q6 q15 q26 q7) =>
         have q407 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q28 22 q26 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) q391 q406 (Tropic.Mag.twoMark q6 q103) :); have q408 := (Tropic.Mag.plus _ _ _ _
         (Tropic.Mag.times _ _ _ _ q407 2) _ (@Tropic.Mag.plus q6 q28 q103 _ (@Tropic.Mag.times q6 q28 q103 _ (@Tropic.Mag.weak q6 q28 q103 q15 q19 _ (Tropic.spot_intro q6 q28 11 q19 53 rfl rfl) q20 _
         (Tropic.spot_intro q6 q28 14 q20 53 rfl rfl) q380 q86 (Tropic.Mag.twoMark q6 q103)) 2) _ (Tropic.Mag.times _ _ _ _ q245 2)) :); have q409 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q28 q103 _
         (Tropic.Mag.times _ _ _ _ q228 2) _ (@Tropic.Mag.times q6 q28 q103 _ (@Tropic.Mag.weak q6 q28 q103 q15 q20 _ (Tropic.spot_intro q6 q28 14 q20 53 rfl rfl) q22 _ (Tropic.spot_intro q6 q28 17 q22 53 rfl rfl) q393
         (Tropic.Step.cmp_link _ _ _ _ q380 q86) (Tropic.Mag.twoMark q6 q103)) 2)) _ q408 :); have q410 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q106 _ q403) _ q409 :); have q411 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (Tropic.spot_intro q6 q28 18 q11 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) q13 q396 _ q410 (@Tropic.checked q6 q28 _ 53 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q411 q299) :) :);
         have q414 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) q413 :); have q416 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 1))) q414 (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 53 26))) q415 :); have q417 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q28 _ q26 _ (@Tropic.Lin.radd q6 q28 q7 _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) q25 _
         (Tropic.spot_intro q6 q28 26 q25 53 rfl rfl) q26 _ (Tropic.spot_intro q6 q28 22 q26 53 rfl rfl) rfl)) _ q416 :); have q419 := (fun (q390 : ¬Tropic.Good q6 true true q26) => Tropic.Lin.finish q6 q28 true q26 true (Tropic.Pack.spot
         (Nat.pow 53 22)) (Tropic.spot_intro q6 q28 22 q26 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 1)) (Tropic.Pack.spot (Nat.pow 53 26))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 53 22)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 26))))) q417 0 q347 q390 :);
         have q420 := (Tropic.Step.prod_sign q6 q24 q26 q22 rfl false true (@Iff.mp _ _ (@RTrop.le G _ _) (@Arena.Pt.d_nonneg G _ _ _ _)) (Classical.byContradiction q419) :); (Tropic.Step.promo_sign _ _ _ _
         (Classical.byContradiction q389) q420 :) :); have q423 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q28 14 q20 53 rfl rfl) q422 :); have q427 := (fun (q379 : ¬Tropic.Cmp q6 q15 q19 q21) =>
         have q424 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q28 13 q21 53 rfl rfl) q379 :); have q425 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 14))) q423 (Tropic.Pack.spot
         (Nat.pow 53 13)) q424 :); (Tropic.Lin.finish q6 q28 false q19 true (Tropic.Pack.spot (Nat.pow 53 11)) (Tropic.spot_intro q6 q28 11 q19 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 53 13)) (Tropic.Pack.spot (Nat.pow 53 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 14))) (Tropic.Pack.spot
         (Nat.pow 53 13)))) (Tropic.Lin.plus _ _ _ _ _ q73 _ q425) 0 (@Tropic.checked q6 q28 _ 53 rfl rfl) q86 :) :); have q430 := (fun (q378 : Tropic.Good q6 true true q21) => have q428 := (Tropic.Step.sign_zero _ q21
         (@Tropic.Op.maxX q6 q19 _) q378 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q427) q86 q428 :) :); have q432 := (fun (q374 : ¬Tropic.Promo q6 true q21 q20) => have q375 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
         (Tropic.spot_intro q6 q28 14 q20 53 rfl rfl) q374 :); have q376 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 14))) q375 2 :); have q377 := (Tropic.Lin.plus _ _ _ _ _ q376 (Tropic.Pack.spot
         (Nat.pow 53 15)) q69 :); (Tropic.Lin.finish q6 q28 true q21 true (Tropic.Pack.spot (Nat.pow 53 13)) (Tropic.spot_intro q6 q28 13 q21 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 10)) (Tropic.Pack.spot (Nat.pow 53 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 53 13)) (Tropic.Pack.spot (Nat.pow 53 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 14))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 15))
         (Tropic.Pack.spot (Nat.pow 53 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 14))))))) (Tropic.Pack.spot (Nat.pow 53 12))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 14))) 2)
         (Tropic.Pack.spot (Nat.pow 53 15)))) (Tropic.Lin.plus _ _ _ _ _ q66 _ q377) 0 (@Tropic.checked q6 q28 _ 53 rfl rfl) q430 :) :); have q433 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q432) :);
         have q434 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q427) q86 :); have q436 := (fun (q373 : Tropic.Good q6 true true q20) => have q435 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q93) q373 :);
         (Tropic.Step.cmp_link _ q15 _ _ q433 q434 q435 :) :); have q438 := (fun (q369 : ¬Tropic.Promo q6 true q20 q22) => have q370 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q28 17 q22 53 rfl rfl) q369 :);
         have q371 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 17))) q370 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 16))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q54 q57) :);
         have q372 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q28 _ q20 _ (@Tropic.Lin.radd q6 q28 _ _ q54 q22 _ (Tropic.spot_intro q6 q28 17 q22 53 rfl rfl) q20 _ (Tropic.spot_intro q6 q28 14 q20 53 rfl rfl)
         (@Tropic.Op.subRow q6 q20 q22))) _ q371 :); (Tropic.Lin.finish q6 q28 true q20 true (Tropic.Pack.spot (Nat.pow 53 14)) (Tropic.spot_intro q6 q28 14 q20 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 53 16)) (Tropic.Pack.spot (Nat.pow 53 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 17))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 53 16))))) q372 0 (@Tropic.checked q6 q28 _ 53 rfl rfl) q436 :) :); have q439 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q438) :); have q442 := (fun
         (q368 : Tropic.Good q6 false false q11) => have q440 := (Tropic.Step.prod_left q6 q24 q26 q22 rfl (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 q24 q11 1 rfl) q368) :); (Tropic.Step.cmp_link _ q15 _ _ q439
         (Tropic.Step.cmp_link _ q15 _ _ q433 q434) q440 :) :); have q443 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q6 q28 q103 _ (@Tropic.Mag.ofMul q6 q28 q24 _ (Tropic.spot_intro q6 q28 21 q24 53 rfl rfl) q26 _
         (Tropic.spot_intro q6 q28 22 q26 53 rfl rfl) q22 _ (Tropic.spot_intro q6 q28 17 q22 53 rfl rfl) rfl (@Tropic.Step.cmp_link q6 q15 q20 q22 q439 (Tropic.Step.cmp_link _ q15 _ _ q433 q434)))) 2 :); have q446 := (fun
         (q444 : Tropic.Good q6 false false q24) => Tropic.Step.cmp_link _ q15 _ _ q439 (Tropic.Step.cmp_link _ q15 _ _ q433 q434) (Tropic.Step.prod_left q6 q24 q26 q22 rfl q444) :); have q447 := (Tropic.Mag.ofPow _ _ _ _
         (Tropic.spot_intro q6 q28 21 q24 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 18 q11 53 rfl rfl) _ rfl q446 :); have q448 := (Tropic.Mag.ofUnit _ _ q103 _ (Tropic.Mag.negUnit _ _ _ q447) :); have q449 := (Tropic.Mag.plus _ _ _ _
         (Tropic.Mag.times _ _ _ _ q145 2) _ (Tropic.Mag.plus _ _ _ _ q443 _ q448) :); have q450 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q228 2) _ (@Tropic.Mag.plus q6 q28 q103 _ (@Tropic.Mag.times q6 q28 q103 _
         (@Tropic.Mag.weak q6 q28 q103 q15 q19 _ (Tropic.spot_intro q6 q28 11 q19 53 rfl rfl) q21 _ (Tropic.spot_intro q6 q28 13 q21 53 rfl rfl) (Classical.byContradiction q427) q86 (Tropic.Mag.twoMark q6 q103)) 2) _
         (@Tropic.Mag.times q6 q28 q103 _ (@Tropic.Mag.weak q6 q28 q103 q15 q21 _ (Tropic.spot_intro q6 q28 13 q21 53 rfl rfl) q20 _ (Tropic.spot_intro q6 q28 14 q20 53 rfl rfl) q433 q434 (Tropic.Mag.twoMark q6 q103)) 2)) :);
         have q455 := (fun (q452 : Tropic.Good q6 true true q26) => have q453 := (Tropic.Step.prod_sign q6 q24 q26 q22 rfl false true (@Iff.mp _ _ (@RTrop.le G _ _) (@Arena.Pt.d_nonneg G _ _ _ _)) q452 :); (Tropic.Step.promo_sign _ _ _ _
         (Classical.byContradiction q438) q453 :) :); have q460 := (fun (q451 : ¬Tropic.Cmp q6 q15 q26 q7) => have q456 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) q451 :);
         have q457 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 1))) q456 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 26))) q415 :); have q458 := (Tropic.Lin.plus _ _ _ _ _
         (@Tropic.Lin.ofZero q6 q28 _ q26 _ (@Tropic.Lin.radd q6 q28 q7 _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) q25 _ (Tropic.spot_intro q6 q28 26 q25 53 rfl rfl) q26 _ (Tropic.spot_intro q6 q28 22 q26 53 rfl rfl) rfl)) _ q457 :);
         (Tropic.Lin.finish q6 q28 true q26 true (Tropic.Pack.spot (Nat.pow 53 22)) (Tropic.spot_intro q6 q28 22 q26 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 1)) (Tropic.Pack.spot
         (Nat.pow 53 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 22)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 26))))) q458 0 q347 q455 :) :);
         have q463 := (fun (q461 : Tropic.Good q6 false false q26) => Tropic.Step.cmp_link _ q15 _ _ q439 (Tropic.Step.cmp_link _ q15 _ _ q433 q434) (Tropic.Step.prod_right q6 q24 q26 q22 rfl q461) :);
         have q464 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q28 22 q26 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) (Classical.byContradiction q460) q463 (Tropic.Mag.twoMark q6 q103) :);
         have q465 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q464 2) _ (Tropic.Mag.times _ _ _ _ q245 2) :); have q466 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q28 q103 _ (@Tropic.Mag.weak q6 q28 q103 q15 q20 _
         (Tropic.spot_intro q6 q28 14 q20 53 rfl rfl) q22 _ (Tropic.spot_intro q6 q28 17 q22 53 rfl rfl) q439 (Tropic.Step.cmp_link _ q15 _ _ q433 q434) (Tropic.Mag.twoMark q6 q103)) 2) _ q465 :); have q467 := (Tropic.Mag.plus _ _ _ _
         (Tropic.Mag.plus _ _ _ _ q106 _ q449) _ (Tropic.Mag.plus _ _ _ _ q450 _ q466) :); have q468 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 18 q11 53 rfl rfl) _ _
         (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) q13 q442 _ q467 (@Tropic.checked q6 q28 _ 53 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q468 q299) :) :); have q472 := (fun (q366 : Tropic.Promo q6 false q7 q25) =>
         Tropic.Step.promo_sign _ _ _ _ q366 (Classical.byContradiction q470) :); have q473 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q28 26 q25 53 rfl rfl) q472 :); have q478 := (fun
         (q365 : ¬Tropic.Promo q6 true q7 q26) => have q474 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q28 22 q26 53 rfl rfl) q365 :); have q475 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 53 26)) q473
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 22))) q474 :); have q476 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q28 _ q7 _ (@Tropic.Lin.rzNeg q6 q28 _ (@Tropic.Lin.radd q6 q28 q7 _
         (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) q25 _ (Tropic.spot_intro q6 q28 26 q25 53 rfl rfl) q26 _ (Tropic.spot_intro q6 q28 22 q26 53 rfl rfl) rfl))) _ q475 :); (Tropic.Lin.finish q6 q28 true q7 true (Tropic.Pack.spot
         (Nat.pow 53 1)) (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 1)) (Tropic.Pack.spot (Nat.pow 53 26))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 53 22))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 26)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 22))))) q476 0 (@Tropic.checked q6 q28 _ 53 rfl rfl) (Tropic.Step.pos_one q6) :) :);
         have q479 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q478) :); have q480 := (Tropic.Step.cmp_link _ q15 _ _ q479 (Tropic.Step.cmp_z _ _ _ _ q13) :); have q500 := (fun (q74 : Tropic.Cmp q6 q15 q19 q20) =>
         have q95 := (fun (q80 : Tropic.Good q6 true true q20) => have q94 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q93) q80 :); (Tropic.Step.cmp_link _ _ _ _ q74 q86 q94 :) :); have q97 := (fun
         (q76 : ¬Tropic.Promo q6 true q20 q22) => have q77 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q28 17 q22 53 rfl rfl) q76 :); have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 53 17))) q77 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 16))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q54 q57) :); have q79 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q28 _ q20 _
         (@Tropic.Lin.radd q6 q28 _ _ q54 q22 _ (Tropic.spot_intro q6 q28 17 q22 53 rfl rfl) q20 _ (Tropic.spot_intro q6 q28 14 q20 53 rfl rfl) (@Tropic.Op.subRow q6 q20 q22))) _ q78 :); (Tropic.Lin.finish q6 q28 true q20 true
         (Tropic.Pack.spot (Nat.pow 53 14)) (Tropic.spot_intro q6 q28 14 q20 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 16)) (Tropic.Pack.spot (Nat.pow 53 17))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 53 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 16))))) q79 0 (@Tropic.checked q6 q28 _ 53 rfl rfl) q95 :) :);
         have q98 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q97) :); have q101 := (fun (q75 : Tropic.Good q6 false false q11) => have q99 := (Tropic.Step.prod_left q6 q24 q26 q22 rfl (@Iff.mp _ _
         (@Tropic.Step.pow_zero_link q6 q24 q11 1 rfl) q75) :); (Tropic.Step.cmp_link _ q15 _ _ q98 (Tropic.Step.cmp_link _ _ _ _ q74 q86) q99 :) :); have q146 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q6 q28 q103 _
         (@Tropic.Mag.ofMul q6 q28 q24 _ (@Tropic.spot_intro q6 q28 21 q24 53 rfl rfl) q26 _ (@Tropic.spot_intro q6 q28 22 q26 53 rfl rfl) q22 _ (Tropic.spot_intro q6 q28 17 q22 53 rfl rfl) rfl (@Tropic.Step.cmp_link q6 q15 q20 q22 q98
         (Tropic.Step.cmp_link _ _ _ _ q74 q86)))) 2 :); have q149 := (fun (q147 : Tropic.Good q6 false false q24) => Tropic.Step.cmp_link _ q15 _ _ q98 (Tropic.Step.cmp_link _ _ _ _ q74 q86)
         (Tropic.Step.prod_left q6 q24 q26 q22 rfl q147) :); have q150 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q28 21 q24 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 18 q11 53 rfl rfl) _ rfl q149 :);
         have q151 := (Tropic.Mag.ofUnit _ _ q103 _ (Tropic.Mag.negUnit _ _ _ q150) :); have q152 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q145 2) _ (Tropic.Mag.plus _ _ _ _ q146 _ q151) :);
         have q362 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q361 2) _ (@Tropic.Mag.plus q6 q28 q103 _ (Tropic.Mag.times _ _ _ _ q228 2) _ (@Tropic.Mag.times q6 q28 q103 _ (@Tropic.Mag.weak q6 q28 q103 q15 q20 _
         (Tropic.spot_intro q6 q28 14 q20 53 rfl rfl) q22 _ (Tropic.spot_intro q6 q28 17 q22 53 rfl rfl) q98 (Tropic.Step.cmp_link _ _ _ _ q74 q86) (Tropic.Mag.twoMark q6 q103)) 2)) :); have q487 := (fun (q364 : Tropic.Cmp q6 q15 q26 q7) =>
         have q481 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q28 22 q26 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) q364 q480 (Tropic.Mag.twoMark q6 q103) :); have q482 := (Tropic.Mag.plus _ _ _ _
         (Tropic.Mag.times _ _ _ _ q481 2) _ (@Tropic.Mag.plus q6 q28 q103 _ (@Tropic.Mag.times q6 q28 q103 _ (@Tropic.Mag.weak q6 q28 q103 q15 q19 _ (Tropic.spot_intro q6 q28 11 q19 53 rfl rfl) q20 _
         (Tropic.spot_intro q6 q28 14 q20 53 rfl rfl) q74 q86 (Tropic.Mag.twoMark q6 q103)) 2) _ (Tropic.Mag.times _ _ _ _ q245 2)) :); have q483 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q28 q103 _
         (Tropic.Mag.times _ _ _ _ q228 2) _ (@Tropic.Mag.times q6 q28 q103 _ (@Tropic.Mag.weak q6 q28 q103 q15 q20 _ (Tropic.spot_intro q6 q28 14 q20 53 rfl rfl) q22 _ (Tropic.spot_intro q6 q28 17 q22 53 rfl rfl) q98
         (Tropic.Step.cmp_link _ _ _ _ q74 q86) (Tropic.Mag.twoMark q6 q103)) 2)) _ q482 :); have q484 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q106 _ q152) _ q483 :); have q485 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (Tropic.spot_intro q6 q28 18 q11 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) q13 q101 _ q484 (@Tropic.checked q6 q28 _ 53 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q485 q299) :) :);
         have q488 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) q487 :); have q493 := (fun (q363 : ¬Tropic.Cmp q6 q15 q26 q25) => have q489 := (Tropic.Lin.ofSmall _ _ false _ false _ _
         (Tropic.spot_intro q6 q28 26 q25 53 rfl rfl) q363 :); have q490 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 53 1)) q488 (Tropic.Pack.spot (Nat.pow 53 26)) q489 :); have q491 := (Tropic.Lin.plus _ _ _ _ _
         (@Tropic.Lin.ofZero q6 q28 _ q26 _ (@Tropic.Lin.rzNeg q6 q28 _ (@Tropic.Lin.radd q6 q28 q7 _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) q25 _ (Tropic.spot_intro q6 q28 26 q25 53 rfl rfl) q26 _
         (Tropic.spot_intro q6 q28 22 q26 53 rfl rfl) rfl))) _ q490 :); (Tropic.Lin.finish q6 q28 false q26 false (Tropic.Pack.spot (Nat.pow 53 22)) (Tropic.spot_intro q6 q28 22 q26 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 1)) (Tropic.Pack.spot (Nat.pow 53 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 22))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 1)) (Tropic.Pack.spot
         (Nat.pow 53 26)))) q491 0 (@Tropic.checked q6 q28 _ 53 rfl rfl) q480 :) :); have q494 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q28 22 q26 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 26 q25 53 rfl rfl)
         (Classical.byContradiction q493) q480 (Tropic.Mag.twoMark q6 q103) :); have q495 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q245 2) _ (Tropic.Mag.times _ _ _ _ q494 2) :); have q496 := (Tropic.Mag.plus _ _ _ _
         (@Tropic.Mag.times q6 q28 q103 _ (@Tropic.Mag.weak q6 q28 q103 q15 q19 _ (Tropic.spot_intro q6 q28 11 q19 53 rfl rfl) q20 _ (Tropic.spot_intro q6 q28 14 q20 53 rfl rfl) q74 q86 (Tropic.Mag.twoMark q6 q103)) 2) _ q495 :);
         have q497 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q106 _ q152) _ (Tropic.Mag.plus _ _ _ _ q362 _ q496) :); have q498 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 18 q11 53 rfl rfl) _ _
         (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) q13 q101 _ q497 (@Tropic.checked q6 q28 _ 53 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q498 q299) :) :); have q501 := (Tropic.Lin.ofSmall _ _ false _ true _ _
         (Tropic.spot_intro q6 q28 14 q20 53 rfl rfl) q500 :); have q505 := (fun (q72 : ¬Tropic.Cmp q6 q15 q19 q21) => have q502 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q28 13 q21 53 rfl rfl) q72 :);
         have q503 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 14))) q501 (Tropic.Pack.spot (Nat.pow 53 13)) q502 :); (Tropic.Lin.finish q6 q28 false q19 true (Tropic.Pack.spot (Nat.pow 53 11))
         (Tropic.spot_intro q6 q28 11 q19 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 13)) (Tropic.Pack.spot (Nat.pow 53 11))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 53 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 14))) (Tropic.Pack.spot (Nat.pow 53 13)))) (Tropic.Lin.plus _ _ _ _ _ q73 _ q503) 0 (@Tropic.checked q6 q28 _ 53 rfl rfl) q86 :) :);
         have q508 := (fun (q71 : Tropic.Good q6 true true q21) => have q506 := (Tropic.Step.sign_zero _ q21 (@Tropic.Op.maxX q6 q19 _) q71 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q505) q86 q506 :) :); have q510 := (fun
         (q61 : ¬Tropic.Promo q6 true q21 q20) => have q67 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q28 14 q20 53 rfl rfl) q61 :); have q68 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 53 14))) q67 2 :); have q70 := (Tropic.Lin.plus _ _ _ _ _ q68 (Tropic.Pack.spot (Nat.pow 53 15)) q69 :); (Tropic.Lin.finish q6 q28 true q21 true (Tropic.Pack.spot (Nat.pow 53 13))
         (Tropic.spot_intro q6 q28 13 q21 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 10)) (Tropic.Pack.spot (Nat.pow 53 11))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 53 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 13)) (Tropic.Pack.spot (Nat.pow 53 11))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 53 14))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 15)) (Tropic.Pack.spot (Nat.pow 53 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 14))))))) (Tropic.Pack.spot
         (Nat.pow 53 12))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 14))) 2) (Tropic.Pack.spot (Nat.pow 53 15)))) (Tropic.Lin.plus _ _ _ _ _ q66 _ q70) 0
         (@Tropic.checked q6 q28 _ 53 rfl rfl) q508 :) :); have q511 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q510) :); have q512 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q505) q86 :);
         have q514 := (fun (q60 : Tropic.Good q6 true true q20) => have q513 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q93) q60 :); (Tropic.Step.cmp_link _ q15 _ _ q511 q512 q513 :) :); have q516 := (fun
         (q52 : ¬Tropic.Promo q6 true q20 q22) => have q53 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q28 17 q22 53 rfl rfl) q52 :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 53 17))) q53 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 16))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q54 q57) :); have q59 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q28 _ q20 _ (@Tropic.Lin.radd q6 q28 _ _
         (@Tropic.spot_intro q6 q28 16 _ 53 rfl rfl) q22 _ (@Tropic.spot_intro q6 q28 17 q22 53 rfl rfl) q20 _ (Tropic.spot_intro q6 q28 14 q20 53 rfl rfl) (@Tropic.Op.subRow q6 q20 q22))) _ q58 :); (Tropic.Lin.finish q6 q28 true q20 true
         (Tropic.Pack.spot (Nat.pow 53 14)) (Tropic.spot_intro q6 q28 14 q20 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 16)) (Tropic.Pack.spot (Nat.pow 53 17))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 53 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 16))))) q59 0 (@Tropic.checked q6 q28 _ 53 rfl rfl) q514 :) :);
         have q517 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q516) :); have q520 := (fun (q51 : Tropic.Good q6 false false q11) => have q518 := (Tropic.Step.prod_left q6 q24 q26 q22 rfl (@Iff.mp _ _
         (@Tropic.Step.pow_zero_link q6 q24 q11 1 rfl) q51) :); (Tropic.Step.cmp_link _ q15 _ _ q517 (Tropic.Step.cmp_link _ q15 _ _ q511 q512) q518 :) :); have q521 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q6 q28 q103 _
         (@Tropic.Mag.ofMul q6 q28 q24 _ (Tropic.spot_intro q6 q28 21 q24 53 rfl rfl) q26 _ (Tropic.spot_intro q6 q28 22 q26 53 rfl rfl) q22 _ (Tropic.spot_intro q6 q28 17 q22 53 rfl rfl) rfl (@Tropic.Step.cmp_link q6 q15 q20 q22 q517
         (Tropic.Step.cmp_link _ q15 _ _ q511 q512)))) 2 :); have q524 := (fun (q522 : Tropic.Good q6 false false q24) => Tropic.Step.cmp_link _ q15 _ _ q517 (Tropic.Step.cmp_link _ q15 _ _ q511 q512)
         (Tropic.Step.prod_left q6 q24 q26 q22 rfl q522) :); have q525 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q28 21 q24 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 18 q11 53 rfl rfl) _ rfl q524 :);
         have q526 := (Tropic.Mag.ofUnit _ _ q103 _ (Tropic.Mag.negUnit _ _ _ q525) :); have q527 := (Tropic.Mag.plus _ _ _ _ q526 _ (Tropic.Mag.times _ _ _ _ q361 2) :); have q528 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q28 q103 _
         (Tropic.Mag.times _ _ _ _ q104 3) _ (@Tropic.Mag.plus q6 q28 q103 _ q105 _ (Tropic.Mag.times _ _ _ _ q145 2))) _ (Tropic.Mag.plus _ _ _ _ q521 _ q527) :); have q529 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q228 2) _
         (@Tropic.Mag.plus q6 q28 q103 _ (@Tropic.Mag.times q6 q28 q103 _ (@Tropic.Mag.weak q6 q28 q103 q15 q19 _ (Tropic.spot_intro q6 q28 11 q19 53 rfl rfl) q21 _ (Tropic.spot_intro q6 q28 13 q21 53 rfl rfl)
         (Classical.byContradiction q505) q86 (Tropic.Mag.twoMark q6 q103)) 2) _ (@Tropic.Mag.times q6 q28 q103 _ (@Tropic.Mag.weak q6 q28 q103 q15 q21 _ (Tropic.spot_intro q6 q28 13 q21 53 rfl rfl) q20 _
         (Tropic.spot_intro q6 q28 14 q20 53 rfl rfl) q511 q512 (Tropic.Mag.twoMark q6 q103)) 2)) :); have q536 := (fun (q531 : Tropic.Cmp q6 q15 q26 q7) => have q532 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q28 q103 _
         (@Tropic.Mag.weak q6 q28 q103 q15 q20 _ (Tropic.spot_intro q6 q28 14 q20 53 rfl rfl) q22 _ (Tropic.spot_intro q6 q28 17 q22 53 rfl rfl) q517 (Tropic.Step.cmp_link _ q15 _ _ q511 q512) (Tropic.Mag.twoMark q6 q103)) 2) _
         (@Tropic.Mag.plus q6 q28 q103 _ (@Tropic.Mag.times q6 q28 q103 _ (@Tropic.Mag.weak q6 q28 q103 q15 q26 _ (Tropic.spot_intro q6 q28 22 q26 53 rfl rfl) q7 _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) q531 q480
         (Tropic.Mag.twoMark q6 q103)) 2) _ (Tropic.Mag.times _ _ _ _ q245 2)) :); have q533 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q28 q103 _ q106 _ (@Tropic.Mag.plus q6 q28 q103 _ (Tropic.Mag.times _ _ _ _ q145 2) _
         (@Tropic.Mag.plus q6 q28 q103 _ q521 _ q526))) _ (Tropic.Mag.plus _ _ _ _ q529 _ q532) :); have q534 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 18 q11 53 rfl rfl) _ _
         (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) q13 q520 _ q533 (@Tropic.checked q6 q28 _ 53 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q534 q299) :) :); have q537 := (Tropic.Lin.ofSmall _ _ false _ false _ _
         (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) q536 :); have q542 := (fun (q530 : ¬Tropic.Cmp q6 q15 q26 q25) => have q538 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q28 26 q25 53 rfl rfl) q530 :);
         have q539 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 53 1)) q537 (Tropic.Pack.spot (Nat.pow 53 26)) q538 :); have q540 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q28 _ q26 _ (@Tropic.Lin.rzNeg q6 q28 _
         (@Tropic.Lin.radd q6 q28 q7 _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) q25 _ (Tropic.spot_intro q6 q28 26 q25 53 rfl rfl) q26 _ (Tropic.spot_intro q6 q28 22 q26 53 rfl rfl) rfl))) _ q539 :);
         (Tropic.Lin.finish q6 q28 false q26 false (Tropic.Pack.spot (Nat.pow 53 22)) (Tropic.spot_intro q6 q28 22 q26 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 1))
         (Tropic.Pack.spot (Nat.pow 53 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 22))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 1)) (Tropic.Pack.spot (Nat.pow 53 26)))) q540 0
         (@Tropic.checked q6 q28 _ 53 rfl rfl) q480 :) :); have q543 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q28 22 q26 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 26 q25 53 rfl rfl) (Classical.byContradiction q542) q480
         (Tropic.Mag.twoMark q6 q103) :); have q544 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q245 2) _ (Tropic.Mag.times _ _ _ _ q543 2) :); have q545 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q28 q103 _
         (@Tropic.Mag.weak q6 q28 q103 q15 q20 _ (Tropic.spot_intro q6 q28 14 q20 53 rfl rfl) q22 _ (Tropic.spot_intro q6 q28 17 q22 53 rfl rfl) q517 (Tropic.Step.cmp_link _ q15 _ _ q511 q512) (Tropic.Mag.twoMark q6 q103)) 2) _ q544 :);
         have q546 := (Tropic.Mag.plus _ _ _ _ q528 _ (Tropic.Mag.plus _ _ _ _ q529 _ q545) :); have q547 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 18 q11 53 rfl rfl) _ _
         (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) q13 q520 _ q546 (@Tropic.checked q6 q28 _ 53 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q547 q299) :) :); have q550 := (Tropic.Lin.ofSmall _ _ true _ true _ _
         (Tropic.spot_intro q6 q28 6 q3 53 rfl rfl) q549 :); have q555 := (fun (q48 : ¬Tropic.Promo q6 false q16 q17) => have q551 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q28 0 q17 53 rfl rfl) q48 :);
         have q552 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 6))) q550 (Tropic.Pack.spot (Nat.pow 53 0)) q551 :); (Tropic.Lin.finish q6 q28 true q16 true (Tropic.Pack.spot (Nat.pow 53 3))
         (Tropic.spot_intro q6 q28 3 q16 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 0)) (Tropic.Pack.spot (Nat.pow 53 3))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 53 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 6))) (Tropic.Pack.spot (Nat.pow 53 0)))) (Tropic.Lin.plus _ _ _ _ _ q49 _ q552) 0 (@Tropic.checked q6 q28 _ 53 rfl rfl) q553 :) :);
         have q556 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q555) :); have q558 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q214 _ q557) _ (@Tropic.Mag.plus q6 q28 _ _ (@Tropic.Mag.weak q6 q28 _ q15 q18 _
         (Tropic.spot_intro q6 q28 2 q18 53 rfl rfl) q16 _ (Tropic.spot_intro q6 q28 3 q16 53 rfl rfl) (Tropic.Step.cost_ub _ _ q139) q111 (Tropic.Mag.twoMark q6 (Scale.v G))) _ (@Tropic.Mag.weak q6 q28 _ q15 q16 _
         (Tropic.spot_intro q6 q28 3 q16 53 rfl rfl) q17 _ (Tropic.spot_intro q6 q28 0 q17 53 rfl rfl) q556 q134 (Tropic.Mag.twoMark q6 (Scale.v G)))) :); have q560 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (Tropic.spot_intro q6 q28 0 q17 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 1 q7 53 rfl rfl) q47 (Tropic.Step.cmp_link _ q15 _ _ q556 q134) _ q558 q559 :); (Tropic.Mag.finish _ _ q560 :)
       exact Classical.byContradiction q561)
    unfold mark
    (suffices q0 : ∀ (i : NSA.Obj.El T.U), AlmostEq (Clock.d c) (Scale.res G p * tr F - fill (eval r (ieval T.read i)) F) (Scale.res G p * tr H - fill (eval r (ieval T.read i)) H) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @instHFiniteOfTestable _ (@instTestableU G c (Play I D) T)
        have q2 := @instNonemptyElU G c (Play I D) T
        let q3 := HDist.measure (HDist.unif T.U)
        have q4 := @HMeasure.slim_of_testable _ q3 (@instTestableU G c (Play I D) T)
        have q5 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q4) (Scale.res G p * tr F) rfl
        have q15 := fun (q6 : Probe) (q7 : NSA.Obj.El q6.obj → NSA.Obj.El T.U) (q8 : Plot q7) => have q9 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) X q6 :); have q10 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) Z q6 :);
          have q11 := (Plot.app (Plot.app (@legal_fill G kx C q6) q9) q10 :); have q12 := (Plot.app (@legal_ieval_const T.U (Play I D) T.read q6) q8 :); have q13 := (Plot.app q11 (Plot.app (@legal_eval G kx C c X Z I D r q6) q12) :);
          have q14 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C X) F q6 :); (Plot.app q13 q14 :)
        have q16 := @legal_fun (NSA.Obj.El T.U) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn T.U) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => fill (eval r
          (ieval T.read i)) F) q15
        have q17 := @instModMassMeasure T.U G (HDist.unif T.U)
        have q18 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El T.U) ravg (instSummatorRElReval q3) (fun i => fill (eval r (ieval T.read i)) F) q16
        have q19 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q4) (Scale.res G p * tr H) rfl
        have q29 := fun (q20 : Probe) (q21 : NSA.Obj.El q20.obj → NSA.Obj.El T.U) (q22 : Plot q21) => have q23 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) X q20 :); have q24 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) Z q20 :);
          have q25 := (Plot.app (Plot.app (@legal_fill G kx C q20) q23) q24 :); have q26 := (Plot.app (@legal_ieval_const T.U (Play I D) T.read q20) q22 :); have q27 := (Plot.app (@legal_eval G kx C c X Z I D r q20) q26 :);
          have q28 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C X) H q20 :); (Plot.app (Plot.app q25 q27) q28 :)
        have q30 := @legal_fun (NSA.Obj.El T.U) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn T.U) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => fill (eval r
          (ieval T.read i)) H) q29
        have q31 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El T.U) ravg (instSummatorRElReval q3) (fun i => fill (eval r (ieval T.read i)) H) q30
        have q32 := @Grow.refl (Scale.R G) Scale.instFieldR Scale.instLinearOrderR (Clock.d c) 1
        have q33 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q4 q17 _ (@instSupportSupp T.U q3)
        have q34 := @Scale.instIsStrictOrderedRingR G
        have q35 := @instDisplayRElRexpectOfNat _ G _ q4
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostEqOfDisplay ravg false (Clock.d c)) _ _ _ _ (Sums.sub _ q5 q18) (Sums.sub _ q19 q31) q32 q0)); intro i
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := fill (eval r (ieval T.read i)) F
     let q3 := Scale.res G p * tr F - q2
     let q4 := fill (eval r (ieval T.read i)) H
     let q5 := Scale.res G p * tr H - q4
     let q6 : (Hy ℝ) := hnatCast (Clock.q c)
     have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
     let q10 := Tropic.Step.one q9
     let q12 := Scale.R.val (Scale.res G q6)
     let q13 := Scale.R.val (Scale.res G p * tr F) - Scale.R.val (Scale.res G p * tr H)
     have q15 := fun (q11 : Tropic.Cmp q9 q12 q10 q13) => Iff.mp (@Iff.refl _) t (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q11)
     let q16 : (Hy ℝ) := hnatCast (Clock.S c)
     have q17 := @Iff.mp _ (¬Tropic.Cmp q9 q16 (Scale.v G) q10) (@Iff.refl _) (@And.left _ _ (@Clock.S_trigger G c))
     let q18 := Tropic.Step.two q9
     let q19 := q6 - q12
     let q20 := Tropic.Step.cost q9 q12
     let q21 := Scale.R.val q2 - Scale.R.val q4
     let q22 := |Scale.R.val (q2 - q4)|
     let q23 := Tropic.Op.sub q9 q22 q21
     have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q25 := Scale.R.val (d F H) * Scale.R.val (2 + 2 * dim X)
     let q26 := Scale.R.val (d F H) ^ 2
     let q27 := Scale.R.val q3 - Scale.R.val q5
     let q28 := Scale.R.val (Arena.Pt.d (finePt F) (finePt H))
     let q29 := @HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (Scale.R.val (2 * dim X))
     let q30 := Scale.R.val (Scale.res G q16)
     let q31 := q16 - q30
     let q32 := @Tropic.Basis.mk q9 (nat_lit 37) (@Tropic.fork q9 (nat_lit 16) (Tropic.fork q9 7 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q19) fun h => q10) (Tropic.fork q9 2 (fun h => q20) fun h => q12))
       (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h => Scale.v G) fun h => Tropic.Step.cost q9 (Scale.v G)) (Tropic.fork q9 6 (fun h => q6) fun h => Tropic.Step.cost q9 q6))) (Tropic.fork q9 11 (Tropic.fork q9 9 (Tropic.fork q9 8 (fun h =>
       Tropic.Op.neg q9 q21) fun h => q21) (Tropic.fork q9 10 (fun h => Tropic.Step.zero q9) fun h => q23)) (Tropic.fork q9 13 (Tropic.fork q9 12 (fun h => q22) fun h => Tropic.Op.sub q9 q22 (Tropic.Op.neg q9 q21)) (Tropic.fork q9 14
       (fun h => Tropic.Op.sub q9 q22 q25) (Tropic.fork q9 15 (fun h => q25) fun h => q26))))) (@Tropic.fork q9 (nat_lit 25) (@Tropic.fork q9 (nat_lit 20) (Tropic.fork q9 18 (Tropic.fork q9 17 (fun h => q27) fun h => q28) (Tropic.fork q9 19
       (fun h => q29) fun h => q16)) (@Tropic.fork q9 (nat_lit 22) (Tropic.fork q9 21 (fun h => Tropic.Step.cost q9 q30) fun h => q30) (@Tropic.fork q9 (nat_lit 23) (fun h => 2) (@Tropic.fork q9 (nat_lit 24) (fun (x48 : ℕ) => @HMul.hMul
       (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (Scale.R.val (dim X))) (fun h => Scale.R.val (dim X)))))) (Tropic.fork q9 29 (Tropic.fork q9 27 (Tropic.fork q9 26 (fun h => Scale.R.val
       (Scale.res G p * tr F) - Scale.R.val q2) fun h => Scale.R.val q2) (Tropic.fork q9 28 (fun h => Scale.R.val (Scale.res G p) * Scale.R.val (tr F)) fun h => Scale.R.val (Scale.res G p * tr H) - Scale.R.val q4)) (Tropic.fork q9 31
       (Tropic.fork q9 30 (fun h => Scale.R.val q4) fun h => Scale.R.val (Scale.res G p) * Scale.R.val (tr H)) (Tropic.fork q9 32 (fun h => q13) (Tropic.fork q9 33 (fun h => q31) fun h => Tropic.Step.cost q9 q16))))))
     have q33 := Tropic.spot_intro q9 q32 4 (Scale.v G) 37 rfl rfl
     have q34 := Tropic.spot_intro q9 q32 5 (Tropic.Step.cost q9 (Scale.v G)) 37 rfl rfl
     have q35 := Tropic.Mag.twoMark q9 (Tropic.Mag.join q9 q6 (Scale.v G))
     have q36 := Tropic.Mag.weak _ _ _ q18 _ _ q33 _ _ q34 (Tropic.Step.cost_lb q9 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q17) q35
     have q37 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 _ _ _ _ (@Tropic.spot_intro q9 _ 5 _ 37 rfl rfl) (@Tropic.Mag.rightMark q9 _ q6 _ (@Tropic.Mag.rootMark q9 _))) _ q36
     have q38 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ _ _ (@Tropic.Mag.ofOne q9 _ _ (@Tropic.spot_intro q9 _ 1 q10 37 rfl rfl))) _ q37
     have q39 := @Iff.mp _ (¬Tropic.Cmp q9 q6 (Scale.v G) q10) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
     have q40 := Tropic.checked q9 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4))))))) 37 rfl rfl
     have q41 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q32 1 q10 37 rfl rfl) _ _ q33 q39 (Tropic.Step.cmp_z _ _ _ _ q15) _ q38 q40
     have q42 := Tropic.spot_intro q9 q32 7 (Tropic.Step.cost q9 q6) 37 rfl rfl
     have q43 := @Iff.mp _ (¬Tropic.Cmp q9 q18 q6 q10) (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))
     have q44 := Tropic.Mag.weak _ _ _ q18 _ _ (Tropic.spot_intro q9 q32 6 q6 37 rfl rfl) _ _ q42 (Tropic.Step.cost_lb q9 q6) (Tropic.Step.cmp_z _ _ _ _ q43) q35
     have q45 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 q32 _ q6 _ (@Tropic.spot_intro q9 q32 7 _ 37 rfl rfl) (@Tropic.Mag.leftMark q9 _ q6 _ (@Tropic.Mag.rootMark q9 _))) _ q44
     have q46 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q32 _ _ (@Tropic.Mag.ofOne q9 q32 _ (Tropic.spot_intro q9 q32 1 q10 37 rfl rfl))) _ q45
     have q49 := fun (q7 : ¬Tropic.Cmp q9 (Scale.v G) q6 q10) => have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q32 1 q10 37 rfl rfl) _ _ (Tropic.spot_intro q9 q32 6 q6 37 rfl rfl) q7
       (Tropic.Step.cmp_z _ _ _ _ q15) _ q46 (@Tropic.checked q9 q32 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q41 q47) :)
     have q50 := Tropic.Op.impApp _ _ (@Scale.res_approx G q6) (Classical.byContradiction q49)
     have q51 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v G) q10 q19) (@Iff.refl _) q50
     have q53 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzNeg q9 q32 _ (@Tropic.Lin.radd q9 q32 q19 _ (@Tropic.spot_intro q9 q32 0 q19 37 rfl rfl) q12 _ (Tropic.spot_intro q9 q32 3 q12 37 rfl rfl) q6 _
       (Tropic.spot_intro q9 q32 6 q6 37 rfl rfl) (@Tropic.Op.subRow q9 q6 q12)))
     have q57 := fun (q55 : Tropic.Cmp q9 q30 q10 q26) => Iff.mp (@Iff.refl _) e (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q55)
     have q61 := Tropic.spot_intro q9 q32 14 (Tropic.Op.sub q9 q22 q25) 37 rfl rfl
     have q62 := @fill_lip G kx C X Z (eval r (ieval T.read i)) F H
     have q63 := Tropic.Op.leSub q9 q22 q25
     have q64 := Iff.mp (@RTrop.le G _ _) q62
     have q65 := (Iff.mp q63 (by exact_mod_cast q64) : (Tropic.Good q9 true true (Tropic.Op.sub q9 q22 q25)))
     have q70 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q32 _ (@Tropic.Lin.radd q9 q32 _ _ (@Tropic.spot_intro q9 q32 8 _ 37 rfl rfl) q21 _ (Tropic.spot_intro q9 q32 9 q21 37 rfl rfl) _ _ (@Tropic.spot_intro q9 q32 10 _ 37 rfl rfl)
       (@Tropic.Op.negRow q9 q21))) _ (@Tropic.Lin.radd q9 q32 _ _ (@Tropic.spot_intro q9 q32 13 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q9 q32 8 _ 37 rfl rfl) q22 _ (Tropic.spot_intro q9 q32 12 q22 37 rfl rfl) (@Tropic.Op.subRow q9 q22 _))
     have q71 := Tropic.spot_intro q9 q32 10 (Tropic.Step.zero q9) 37 rfl rfl
     have q72 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q21 _ q70) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10))) (Tropic.Lin.ofGood _ _ false q21 true _ _ q71 rfl)
     have q75 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q32 _ (@Tropic.Lin.radd q9 q32 _ _ (@Tropic.spot_intro q9 q32 29 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q9 q32 30 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q9 q32 31 _ 37 rfl rfl)
       (@Tropic.Op.subRow q9 _ _))) _ (@Tropic.Lin.radd q9 q32 q27 _ (Tropic.spot_intro q9 q32 17 q27 37 rfl rfl) _ _ (@Tropic.spot_intro q9 q32 29 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q9 q32 26 _ 37 rfl rfl) (@Tropic.Op.subRow q9 _ _))
     have q76 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q32 _ _ (@Tropic.spot_intro q9 q32 26 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q9 q32 27 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q9 q32 28 _ 37 rfl rfl)
       (@Tropic.Op.subRow q9 _ _)) _ q75
     have q77 := Tropic.spot_intro q9 q32 30 (Scale.R.val q4) 37 rfl rfl
     have q78 := Tropic.spot_intro q9 q32 27 (Scale.R.val q2) 37 rfl rfl
     have q79 := Tropic.Op.subRow q9 (Scale.R.val q2) (Scale.R.val q4)
     have q80 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q32 9 q21 37 rfl rfl) _ _ q77 _ _ q78 q79
     have q81 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q32 _ (@Tropic.Lin.radd q9 q32 q23 _ (@Tropic.spot_intro q9 q32 11 q23 37 rfl rfl) q21 _ (Tropic.spot_intro q9 q32 9 q21 37 rfl rfl) q22 _
       (Tropic.spot_intro q9 q32 12 q22 37 rfl rfl) (@Tropic.Op.subRow q9 q22 q21))) _ (@Tropic.Lin.rzNeg q9 q32 _ (@Tropic.Lin.radd q9 q32 q13 _ (@Tropic.spot_intro q9 q32 32 q13 37 rfl rfl) _ _
       (@Tropic.spot_intro q9 q32 31 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q9 q32 28 _ 37 rfl rfl) (@Tropic.Op.subRow q9 _ _)))
     have q82 := Tropic.Lin.rzPlus _ _ _ q76 _ (Tropic.Lin.rzPlus _ _ _ q80 _ q81)
     have q95 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q32 _ (@Tropic.Lin.radd q9 q32 q23 _ (@Tropic.spot_intro q9 q32 11 q23 37 rfl rfl) q21 _ (Tropic.spot_intro q9 q32 9 q21 37 rfl rfl) q22 _
       (Tropic.spot_intro q9 q32 12 q22 37 rfl rfl) (@Tropic.Op.subRow q9 q22 q21))) _ (@Tropic.Lin.rzNeg q9 q32 _ (@Tropic.Lin.radd q9 q32 _ _ (@Tropic.spot_intro q9 q32 13 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q9 q32 8 _ 37 rfl rfl) q22 _
       (Tropic.spot_intro q9 q32 12 q22 37 rfl rfl) (@Tropic.Op.subRow q9 q22 _)))
     have q96 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q32 _ _ (@Tropic.spot_intro q9 q32 8 _ 37 rfl rfl) q21 _ (Tropic.spot_intro q9 q32 9 q21 37 rfl rfl) _ _ q71 (@Tropic.Op.negRow q9 q21)) _ q95
     have q97 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q9))
     have q98 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q22 _ q96) (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q71 q97)
     have q99 := Tropic.Lin.ofGood _ _ true q22 false _ _ (Tropic.spot_intro q9 q32 11 q23 37 rfl rfl) (@Tropic.Op.maxX q9 q21 _)
     have q100 := Tropic.Lin.ofGood _ _ true q22 false _ _ (@Tropic.spot_intro q9 q32 13 _ 37 rfl rfl) (@Tropic.Op.maxY q9 q21 _)
     have q101 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 11)) q99 (Tropic.Pack.spot (Nat.pow 37 13)) q100
     have q103 := fun (q94 : ¬Tropic.Good q9 true false q22) => Tropic.Lin.finish q9 q32 true q22 false (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.spot_intro q9 q32 12 q22 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 8)) (Tropic.Pack.spot (Nat.pow 37 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 37 11)) (Tropic.Pack.spot (Nat.pow 37 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 13)) (Tropic.Pack.spot
       (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))))))) (Tropic.Pack.spot (Nat.pow 37 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 11)) (Tropic.Pack.spot (Nat.pow 37 13))))
       (Tropic.Lin.plus _ _ _ _ _ q98 _ q101) 1 (@Tropic.checked q9 q32 _ 37 rfl rfl) q94
     have q113 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q32 1 q10 37 rfl rfl)
     have q114 := Tropic.Mag.ofUnit _ _ q18 _ (Tropic.Mag.negUnit _ _ _ q113)
     have q117 := fun (q115 : Tropic.Good q9 false false q20) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q115)
     have q126 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q9 q32 1 q10 37 rfl rfl) _ _ (Tropic.spot_intro q9 q32 6 q6 37 rfl rfl) q43 (Tropic.Step.cmp_z _ _ _ _ q15)
     have q128 := Tropic.checked q9 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 6))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6)))))) 37 rfl rfl
     have q130 := fun (q124 : Tropic.Promo q9 true q6 q19) => have q125 := (Tropic.Step.cmp_link _ q18 _ _ (Tropic.Step.promo_cmp _ _ _ _ q124) (Tropic.Step.cmp_z _ _ _ _ q43) :); have q127 := (Tropic.Mag.weak _ _ _ q18 _ _
       (Tropic.spot_intro q9 q32 6 q6 37 rfl rfl) _ _ (Tropic.spot_intro q9 q32 0 q19 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q124) (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Mag.twoMark q9 (Scale.v G)) :);
       have q129 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q32 0 q19 37 rfl rfl) _ _ (Tropic.spot_intro q9 q32 1 q10 37 rfl rfl) q51 q125 _ (Tropic.Mag.plus _ _ _ _ q126 _ q127) q128 :); (Tropic.Mag.finish _ _ q129 :)
     have q131 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q32 0 q19 37 rfl rfl) q130
     have q136 := fun (q134 : Tropic.Good q9 true true q6) => have q135 := (Tropic.Step.sign_zero q9 q6 (trop_hnatCast (Clock.q c)) q134 :); (Tropic.Step.cmp_z _ _ _ _ q43 q135 :)
     have q138 := fun (q122 : ¬Tropic.Promo q9 true q6 q12) => have q123 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q32 3 q12 37 rfl rfl) q122 :); have q132 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 37 3))) q123 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))) q131 :); have q133 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q32 _ q6 _ (@Tropic.Lin.radd q9 q32 q19 _
       (@Tropic.spot_intro q9 q32 0 q19 37 rfl rfl) q12 _ (Tropic.spot_intro q9 q32 3 q12 37 rfl rfl) q6 _ (Tropic.spot_intro q9 q32 6 q6 37 rfl rfl) (@Tropic.Op.subRow q9 q6 q12))) _ q132 :);
       (Tropic.Lin.finish q9 q32 true q6 true (Tropic.Pack.spot (Nat.pow 37 6)) (Tropic.spot_intro q9 q32 6 q6 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot
          (Nat.pow 37 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))))) q133 0
          (@Tropic.checked q9 q32 _ 37 rfl rfl) q136 :)
     have q139 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q138)
     have q140 := Tropic.Step.cmp_link _ q18 _ _ q139 (Tropic.Step.cmp_z _ _ _ _ q43)
     have q141 := Tropic.Mag.weak _ _ _ q18 _ _ (Tropic.spot_intro q9 q32 3 q12 37 rfl rfl) _ _ (Tropic.spot_intro q9 q32 2 q20 37 rfl rfl) (Tropic.Step.cost_lb q9 q12) q140 (Tropic.Mag.rootMark q9 q18)
     have q142 := Tropic.Mag.weak _ _ _ q18 _ _ (Tropic.spot_intro q9 q32 6 q6 37 rfl rfl) _ _ (Tropic.spot_intro q9 q32 3 q12 37 rfl rfl) q139 (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Mag.rootMark q9 q18)
     have q145 := fun (q112 : Tropic.Cmp q9 q18 q20 q10) => have q118 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q32 2 q20 37 rfl rfl) _ _ (Tropic.spot_intro q9 q32 1 q10 37 rfl rfl) q112 q117 (Tropic.Mag.rootMark q9 q18) :);
       have q119 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q9 q32 2 q20 37 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q114 _ q118) (@Tropic.checked q9 q32 _ 37 rfl rfl) :); have q120 := (Tropic.Mag.marked _ _ _ _ _
       (Tropic.spot_intro q9 q32 2 q20 37 rfl rfl) q119 :); have q121 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q113) _ q120 :); have q143 := (Tropic.Mag.plus _ _ _ _ q121 _ (Tropic.Mag.plus _ _ _ _ q141 _ q142) :);
       have q144 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q32 1 q10 37 rfl rfl) _ _ (Tropic.spot_intro q9 q32 6 q6 37 rfl rfl) q43 (Tropic.Step.cmp_z _ _ _ _ q15) _ q143 (@Tropic.checked q9 q32 _ 37 rfl rfl) :);
       (Tropic.Mag.finish _ _ q144 :)
     let q146 := Tropic.Mag.join q9 q30 q6
     have q147 := Tropic.Mag.weak _ _ _ q18 _ _ (Tropic.spot_intro q9 q32 2 q20 37 rfl rfl) _ _ (Tropic.spot_intro q9 q32 3 q12 37 rfl rfl) (Tropic.Step.cost_ub _ _ q145) q117 (Tropic.Mag.twoMark q9 q146)
     have q148 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q9 q146)
     have q149 := Tropic.Mag.plus _ _ _ _ q147 _ (Tropic.Mag.marked _ _ _ _ _ q42 q148)
     have q161 := Tropic.spot_intro q9 q32 25 (Scale.R.val (dim X)) 37 rfl rfl
     have q175 := Tropic.spot_intro q9 q32 24 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (Scale.R.val (dim X))) 37 rfl rfl
     have q176 := Tropic.Op.scaleMul q9 2 (Scale.R.val (dim X)) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (Scale.R.val (dim X))) 1 2 rfl (Tropic.Op.castRow q9 2)
     have q177 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q175 _ _ q161 _ _ q176)
     have q178 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q32 23 2 37 rfl rfl) _ _ q175 _ _ (Tropic.spot_intro q9 q32 19 q29 37 rfl rfl) rfl
     have q179 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q32 _ (@Tropic.Lin.rscale q9 q32 _ _ (@Tropic.spot_intro q9 q32 23 _ 37 rfl rfl) q10 _ (Tropic.spot_intro q9 q32 1 q10 37 rfl rfl) 1 2 (@Tropic.Op.castRow q9 2))) _
       (Tropic.Lin.rzPlus _ _ _ q177 _ q178)
     have q186 := Tropic.Mag.ofUnit _ _ q146 _ (Tropic.Mag.negUnit _ _ _ q113)
     have q202 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q9 q146)
     have q203 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q32 21 _ 37 rfl rfl) q202
     have q204 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q146 _ q113) _ q203
     have q209 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 q32 _ _ _ q34 (@Tropic.Mag.rightMark q9 _ q16 _ (@Tropic.Mag.rootMark q9 _))) _ (@Tropic.Mag.weak q9 q32 _ q18 _ _ q33 _ _ q34 (Tropic.Step.cost_lb q9 (Scale.v G))
       (Tropic.Step.cmp_z _ _ _ _ q17) (@Tropic.Mag.twoMark q9 _))
     have q210 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q32 _ _ q113) _ q209
     have q211 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q32 1 q10 37 rfl rfl) _ _ q33 q17 (Tropic.Step.cmp_z _ _ _ _ q15) _ q210 q40
     have q212 := Tropic.spot_intro q9 q32 34 (Tropic.Step.cost q9 q16) 37 rfl rfl
     have q213 := @Iff.mp _ (¬Tropic.Cmp q9 q6 q16 q10) (@Iff.refl _) (@And.right _ _ (@Clock.S_trigger G c))
     have q214 := Tropic.Mag.twoMark q9 (Tropic.Mag.join q9 q16 (Scale.v G))
     have q215 := Tropic.Mag.weak _ _ _ q18 _ _ (Tropic.spot_intro q9 q32 20 q16 37 rfl rfl) _ _ q212 (Tropic.Step.cost_lb q9 q16) (Tropic.Step.cmp_z _ _ _ _ q213) q214
     have q216 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 q32 _ q16 _ (@Tropic.spot_intro q9 q32 34 _ 37 rfl rfl) (@Tropic.Mag.leftMark q9 _ q16 _ (@Tropic.Mag.rootMark q9 _))) _ q215
     have q217 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q32 _ _ q113) _ q216
     have q220 := fun (q208 : ¬Tropic.Cmp q9 (Scale.v G) q16 q10) => have q218 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q32 1 q10 37 rfl rfl) _ _ (Tropic.spot_intro q9 q32 20 q16 37 rfl rfl) q208
       (Tropic.Step.cmp_z _ _ _ _ q15) _ q217 (@Tropic.checked q9 q32 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q211 q218) :)
     have q221 := Tropic.Op.impApp _ _ (@Scale.res_approx G q16) (Classical.byContradiction q220)
     have q222 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v G) q10 q31) (@Iff.refl _) q221
     have q225 := fun (q207 : Tropic.Promo q9 true q16 q31) => have q223 := (Tropic.Step.cmp_link _ q18 _ _ (Tropic.Step.promo_cmp _ _ _ _ q207) (Tropic.Step.cmp_z _ _ _ _ q213) :); have q224 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q9 q32 33 q31 37 rfl rfl) _ _ (Tropic.spot_intro q9 q32 1 q10 37 rfl rfl) q222 q223 _ (@Tropic.Mag.plus q9 q32 _ _ (@Tropic.Mag.strong q9 q32 _ q6 q10 _ (Tropic.spot_intro q9 q32 1 q10 37 rfl rfl) q16 _
       (Tropic.spot_intro q9 q32 20 q16 37 rfl rfl) q213 (Tropic.Step.cmp_z _ _ _ _ q15)) _ (@Tropic.Mag.weak q9 q32 _ q18 q16 _ (Tropic.spot_intro q9 q32 20 q16 37 rfl rfl) q31 _ (Tropic.spot_intro q9 q32 33 q31 37 rfl rfl)
       (Tropic.Step.promo_cmp _ _ _ _ q207) (Tropic.Step.cmp_z _ _ _ _ q213) (Tropic.Mag.twoMark q9 (Scale.v G)))) (@Tropic.checked q9 q32 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q224 :)
     have q226 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q32 33 q31 37 rfl rfl) q225
     have q231 := fun (q229 : Tropic.Good q9 true true q16) => have q230 := (Tropic.Step.sign_zero q9 q16 (trop_hnatCast (Clock.S c)) q229 :); (Tropic.Step.cmp_z _ _ _ _ q213 q230 :)
     have q233 := fun (q205 : ¬Tropic.Promo q9 true q16 q30) => have q206 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q32 22 q30 37 rfl rfl) q205 :); have q227 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 37 22))) q206 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 33))) q226 :); have q228 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q32 _ q16 _ (@Tropic.Lin.radd q9 q32 q31 _
       (@Tropic.spot_intro q9 q32 33 q31 37 rfl rfl) q30 _ (Tropic.spot_intro q9 q32 22 q30 37 rfl rfl) q16 _ (Tropic.spot_intro q9 q32 20 q16 37 rfl rfl) (@Tropic.Op.subRow q9 q16 q30))) _ q227 :);
       (Tropic.Lin.finish q9 q32 true q16 true (Tropic.Pack.spot (Nat.pow 37 20)) (Tropic.spot_intro q9 q32 20 q16 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 33)) (Tropic.Pack.spot
          (Nat.pow 37 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 20)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 33))))) q228 0
          (@Tropic.checked q9 q32 _ 37 rfl rfl) q231 :)
     have q234 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q233)
     have q235 := Tropic.Step.cmp_link _ q18 _ _ q234 (Tropic.Step.cmp_z _ _ _ _ q213)
     have q236 := Tropic.Mag.weak _ _ _ q18 _ _ (Tropic.spot_intro q9 q32 22 q30 37 rfl rfl) _ _ (@Tropic.spot_intro q9 q32 21 _ 37 rfl rfl) (Tropic.Step.cost_lb q9 q30) q235 (Tropic.Mag.twoMark q9 q146)
     have q237 := Tropic.Mag.weak _ _ _ q18 _ _ (Tropic.spot_intro q9 q32 20 q16 37 rfl rfl) _ _ (Tropic.spot_intro q9 q32 22 q30 37 rfl rfl) q234 (Tropic.Step.cmp_z _ _ _ _ q213) (Tropic.Mag.twoMark q9 q146)
     have q238 := Tropic.Mag.plus _ _ _ _ q204 _ (Tropic.Mag.plus _ _ _ _ q236 _ q237)
     have q239 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q32 1 q10 37 rfl rfl) _ _ (Tropic.spot_intro q9 q32 20 q16 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Clock.S_trigger G c)))
       (Tropic.Step.cmp_z _ _ _ _ q15) _ q238 (@Tropic.checked q9 q32 _ 37 rfl rfl)
     have q275 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q32 _ _ (@Tropic.spot_intro q9 q32 26 _ 37 rfl rfl) _ _ q78 _ _ (@Tropic.spot_intro q9 q32 28 _ 37 rfl rfl) (@Tropic.Op.subRow q9 _ _)) _ (@Tropic.Lin.rzNeg q9 q32 _
       (@Tropic.Lin.radd q9 q32 _ _ (@Tropic.spot_intro q9 q32 29 _ 37 rfl rfl) _ _ q77 _ _ (@Tropic.spot_intro q9 q32 31 _ 37 rfl rfl) (@Tropic.Op.subRow q9 _ _)))
     have q276 := Tropic.Lin.rzPlus _ _ _ q80 _ (@Tropic.Lin.rzNeg q9 q32 _ (@Tropic.Lin.radd q9 q32 q13 _ (Tropic.spot_intro q9 q32 32 q13 37 rfl rfl) _ _ (@Tropic.spot_intro q9 q32 31 _ 37 rfl rfl) _ _
       (@Tropic.spot_intro q9 q32 28 _ 37 rfl rfl) (@Tropic.Op.subRow q9 _ _)))
     have q277 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q32 q27 _ (Tropic.spot_intro q9 q32 17 q27 37 rfl rfl) _ _ (@Tropic.spot_intro q9 q32 29 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q9 q32 26 _ 37 rfl rfl)
       (@Tropic.Op.subRow q9 _ _)) _ q276
     have q278 := Tropic.Lin.ofZero _ _ false q27 _ (Tropic.Lin.rzPlus _ _ _ q275 _ q277)
     have q324 := Tropic.Lin.ofGood _ _ true q23 false _ _ (@Tropic.spot_intro q9 q32 13 _ 37 rfl rfl) (@Tropic.Op.maxY q9 q21 _)
     have q326 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q32 _ q23 _ q96) (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q71 q97)
     have q332 := @Iff.mp _ (Tropic.Cmp q9 q12 (Scale.R.val (dim X)) q10) (@RTrop.grow G (Clock.d c) (dim X) 1) (@vol _ kx C _ _ p I D X Z h r L mod)
     have q338 := Tropic.Lin.ofZero _ _ true q10 _ (@Tropic.Lin.rzPlus q9 q32 _ (@Tropic.Lin.rscale q9 q32 _ _ (Tropic.spot_intro q9 q32 23 2 37 rfl rfl) q10 _ (Tropic.spot_intro q9 q32 1 q10 37 rfl rfl) 1 2 (Tropic.Op.castRow q9 2)) _
       (@Tropic.Lin.rzPlus q9 q32 _ (Tropic.Lin.rscale _ _ _ _ q175 _ _ q161 _ _ q176) _ (@Tropic.Lin.rzNeg q9 q32 _ q178)))
     have q542 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q138)
     have q546 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q113)
     have q547 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q9 q32 2 q20 37 rfl rfl)
     have q549 := Tropic.checked q9 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 37 1))) (Tropic.Pack.spot (Nat.pow 37 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3))))))) 37 rfl rfl
     have q551 := fun (q1 : ¬AlmostEq (Clock.d c) q3 q5) => have q91 := (fun (q90 : ¬Grow (Clock.d c) 1 (q3 - q5)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q90) :); have q92 := (@Iff.mp _ (Tropic.Cmp q9 q12 q10 q27) (@RTrop.grow G _ _ _)
       (Classical.byContradiction q91) :); have q93 := (Tropic.Step.cmp_link _ _ _ _ q92 (Tropic.Step.cmp_z _ _ _ _ q15) :); have q257 := (fun (q255 : Tropic.Cmp q9 q18 q27 q13) => have q256 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q9 q32 32 q13 37 rfl rfl) _ _ (Tropic.spot_intro q9 q32 1 q10 37 rfl rfl) q15 (Tropic.Step.cmp_link _ _ _ _ q255 q93) _ (@Tropic.Mag.plus q9 q32 q12 _ (@Tropic.Mag.weak q9 q32 q12 q12 q10 _
       (Tropic.spot_intro q9 q32 1 q10 37 rfl rfl) q27 _ (Tropic.spot_intro q9 q32 17 q27 37 rfl rfl) q92 (Tropic.Step.cmp_z _ _ _ _ q15) (@Tropic.Mag.rootMark q9 q12)) _ (@Tropic.Mag.weak q9 q32 q12 q18 q27 _
       (Tropic.spot_intro q9 q32 17 q27 37 rfl rfl) q13 _ (Tropic.spot_intro q9 q32 32 q13 37 rfl rfl) q255 q93 (@Tropic.Mag.twoMark q9 q12))) (@Tropic.checked q9 q32 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q256 :) :);
       have q258 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q32 32 q13 37 rfl rfl) q257 :); have q282 := (fun (q274 : ¬Tropic.Cmp q9 q18 q27 q21) => have q279 := (Tropic.Lin.ofSmall _ _ false _ true _ _
       (Tropic.spot_intro q9 q32 9 q21 37 rfl rfl) q274 :); have q280 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))) q279 (Tropic.Pack.spot (Nat.pow 37 32)) q258 :);
       (Tropic.Lin.finish q9 q32 false q27 false (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.spot_intro q9 q32 17 q27 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 37 26)) (Tropic.Pack.spot (Nat.pow 37 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 28)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 29)) (Tropic.Pack.spot (Nat.pow 37 30)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 31)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Pack.spot (Nat.pow 37 29))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 37 26)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.spot (Nat.pow 37 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 27)))) (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 32)) (Tropic.Pack.spot (Nat.pow 37 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 28)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9)))
       (Tropic.Pack.spot (Nat.pow 37 32)))) (Tropic.Lin.plus _ _ _ _ _ q278 _ q280) 0 (@Tropic.checked q9 q32 _ 37 rfl rfl) q93 :) :); have q283 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q282) q93 :); have q538 := (fun
       (q54 : Tropic.Cmp q9 q18 q12 q6) => have q150 := (Tropic.Mag.plus _ _ _ _ q149 _ (@Tropic.Mag.plus q9 q32 q146 _ (@Tropic.Mag.weak q9 q32 q146 q18 q6 _ (Tropic.spot_intro q9 q32 6 q6 37 rfl rfl) _ _ q42 (Tropic.Step.cost_lb q9 q6)
       (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Mag.twoMark q9 q146)) _ (@Tropic.Mag.weak q9 q32 q146 q18 q12 _ (Tropic.spot_intro q9 q32 3 q12 37 rfl rfl) q6 _ (Tropic.spot_intro q9 q32 6 q6 37 rfl rfl) q54 q140
       (Tropic.Mag.twoMark q9 q146))) :); have q151 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q9 q32 2 q20 37 rfl rfl) _ q150 (@Tropic.checked q9 q32 _ 37 rfl rfl) :); have q152 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q9 q32 1 q10 37 rfl rfl) _ _ (Tropic.spot_intro q9 q32 17 q27 37 rfl rfl) q92 (Tropic.Step.cmp_z _ _ _ _ q15) q151 :); have q153 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q32 _ _
       (@Tropic.Mag.negUnit q9 q32 _ (@Tropic.Mag.ofOne q9 q32 _ (Tropic.spot_intro q9 q32 1 q10 37 rfl rfl)))) _ (Tropic.Mag.times _ _ _ _ q152 2) :); have q331 := (fun (q162 : Tropic.Good q9 false false (Scale.R.val (dim X))) =>
       have q244 := (Tropic.Step.of_zero q9 (Scale.R.val (dim X)) true q162 :); have q245 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 25))) (Tropic.Lin.ofGood _ _ _ q29 _ _ _ q161 q244) 2 :);
       have q251 := (fun (q164 : Tropic.Cmp q9 q18 q27 q22) => have q171 := (fun (q169 : Tropic.Good q9 true true q22) => have q170 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q103) q169 :);
       (Tropic.Step.cmp_link _ _ _ _ q164 q93 q170 :) :); have q173 := (fun (q165 : ¬Tropic.Promo q9 true q22 q25) => have q166 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q32 15 q25 37 rfl rfl) q165 :);
       have q167 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))) q166 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q61 q65) :);
       have q168 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q32 _ q22 _ (@Tropic.Lin.radd q9 q32 _ _ q61 q25 _ (Tropic.spot_intro q9 q32 15 q25 37 rfl rfl) q22 _ (Tropic.spot_intro q9 q32 12 q22 37 rfl rfl)
       (@Tropic.Op.subRow q9 q22 q25))) _ q167 :); (Tropic.Lin.finish q9 q32 true q22 true (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.spot_intro q9 q32 12 q22 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 37 14)) (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 37 14))))) q168 0 (@Tropic.checked q9 q32 _ 37 rfl rfl) q171 :) :); have q182 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q173) :); have q185 := (fun (q181 : Tropic.Good q9 false false q26) =>
       have q183 := (Tropic.Step.prod_left q9 q28 q29 q25 rfl (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q9 q28 q26 1 rfl) q181) :); (Tropic.Step.cmp_link _ q18 _ _ q182 (Tropic.Step.cmp_link _ _ _ _ q164 q93) q183 :) :);
       have q187 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q9 q32 q146 _ (@Tropic.Mag.ofMul q9 q32 q28 _ (Tropic.spot_intro q9 q32 18 q28 37 rfl rfl) q29 _ (Tropic.spot_intro q9 q32 19 q29 37 rfl rfl) q25 _
       (Tropic.spot_intro q9 q32 15 q25 37 rfl rfl) rfl (@Tropic.Step.cmp_link q9 q18 q22 q25 q182 (Tropic.Step.cmp_link _ _ _ _ q164 q93)))) 2 :); have q188 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q152 2) _ q187 :);
       have q191 := (fun (q189 : Tropic.Good q9 false false q28) => Tropic.Step.cmp_link _ q18 _ _ q182 (Tropic.Step.cmp_link _ _ _ _ q164 q93) (Tropic.Step.prod_left q9 q28 q29 q25 rfl q189) :); have q192 := (Tropic.Mag.ofPow _ _ _ _
       (Tropic.spot_intro q9 q32 18 q28 37 rfl rfl) _ _ (Tropic.spot_intro q9 q32 16 q26 37 rfl rfl) _ rfl q191 :); have q193 := (Tropic.Mag.ofUnit _ _ q146 _ (Tropic.Mag.negUnit _ _ _ q192) :); have q194 := (Tropic.Mag.plus _ _ _ _ q193 _
       (@Tropic.Mag.times q9 q32 q146 _ (@Tropic.Mag.weak q9 q32 q146 q18 q22 _ (Tropic.spot_intro q9 q32 12 q22 37 rfl rfl) q25 _ (Tropic.spot_intro q9 q32 15 q25 37 rfl rfl) q182 (Tropic.Step.cmp_link _ _ _ _ q164 q93)
       (Tropic.Mag.twoMark q9 q146)) 2) :); have q197 := (fun (q195 : Tropic.Good q9 false false q29) => Tropic.Step.cmp_link _ q18 _ _ q182 (Tropic.Step.cmp_link _ _ _ _ q164 q93) (Tropic.Step.prod_right q9 q28 q29 q25 rfl q195) :);
       have q241 := (fun (q180 : Tropic.Cmp q9 q18 q29 q10) => have q198 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q32 19 q29 37 rfl rfl) _ _ (Tropic.spot_intro q9 q32 1 q10 37 rfl rfl) q180 q197 (Tropic.Mag.twoMark q9 q146) :);
       have q199 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q198 2) _ (@Tropic.Mag.times q9 q32 q146 _ (@Tropic.Mag.weak q9 q32 q146 q18 q27 _ (Tropic.spot_intro q9 q32 17 q27 37 rfl rfl) q22 _
       (Tropic.spot_intro q9 q32 12 q22 37 rfl rfl) q164 q93 (Tropic.Mag.twoMark q9 q146)) 2) :); have q200 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q186 _ q188) _ (Tropic.Mag.plus _ _ _ _ q194 _ q199) :);
       have q201 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q32 16 q26 37 rfl rfl) _ _ (Tropic.spot_intro q9 q32 1 q10 37 rfl rfl) q57 q185 _ q200 (@Tropic.checked q9 q32 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _
       (Tropic.Mag.joinOut _ _ _ _ q201 q239) :) :); have q242 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q32 1 q10 37 rfl rfl) q241 :); have q243 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 37 1))) q242 2 :); have q246 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q29 _ q179) _ (Tropic.Lin.plus _ _ _ _ _ q243 _ q245) :); have q248 := (fun (q174 : ¬Tropic.Good q9 true true q29) =>
       Tropic.Lin.finish q9 q32 true q29 true (Tropic.Pack.spot (Nat.pow 37 19)) (Tropic.spot_intro q9 q32 19 q29 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 37 23)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 24)) 1) (Tropic.Pack.swap
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 25)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 23)) (Tropic.Pack.spot (Nat.pow 37 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 19))))))
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 25))) 2))) q246 0 (@Tropic.checked q9 q32 _ 37 rfl rfl) q174 :);
       have q249 := (Tropic.Step.prod_sign q9 q28 q29 q25 rfl false true (@Iff.mp _ _ (@RTrop.le G _ _) (@Arena.Pt.d_nonneg G _ _ _ _)) (Classical.byContradiction q248) :); (Tropic.Step.promo_sign _ _ _ _
       (Classical.byContradiction q173) q249 :) :); have q252 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q32 12 q22 37 rfl rfl) q251 :); have q253 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q27 _ q82)
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))) q252 :); have q261 := (fun (q163 : ¬Tropic.Cmp q9 q18 q27 q23) => have q254 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q32 11 q23 37 rfl rfl) q163 :);
       have q259 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 11)) q254 (Tropic.Pack.spot (Nat.pow 37 32)) q258 :); (Tropic.Lin.finish q9 q32 false q27 false (Tropic.Pack.spot (Nat.pow 37 17))
       (Tropic.spot_intro q9 q32 17 q27 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 26)) (Tropic.Pack.spot (Nat.pow 37 27)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 28)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 29)) (Tropic.Pack.spot (Nat.pow 37 30))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 37 31))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Pack.spot (Nat.pow 37 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 26)))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.spot (Nat.pow 37 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 27)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 37 11)) (Tropic.Pack.spot (Nat.pow 37 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 32)) (Tropic.Pack.spot (Nat.pow 37 31)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 28)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 11)) (Tropic.Pack.spot (Nat.pow 37 32))))
       (Tropic.Lin.plus _ _ _ _ _ q253 _ q259) 0 (@Tropic.checked q9 q32 _ 37 rfl rfl) q93 :) :); have q272 := (Tropic.Lin.ofGood _ _ false q21 true _ _ (@Tropic.spot_intro q9 q32 13 _ 37 rfl rfl) (@Tropic.Op.maxComp q9 q21 _
       (@Tropic.Step.cmp_link q9 q18 q27 q23 (Classical.byContradiction q261) q93)) :); have q285 := (fun (q270 : ¬Tropic.Cmp q9 q18 q21 q22) => have q271 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q9 q32 12 q22 37 rfl rfl) q270 :); have q273 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 12)) q271 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 13))) q272 :);
       (Tropic.Lin.finish q9 q32 false q21 true (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.spot_intro q9 q32 9 q21 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 37 8)) (Tropic.Pack.spot (Nat.pow 37 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 13)) (Tropic.Pack.spot (Nat.pow 37 8)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 13)))))
       (Tropic.Lin.plus _ _ _ _ _ q72 _ q273) 0 (@Tropic.checked q9 q32 _ 37 rfl rfl) q283 :) :); have q288 := (fun (q269 : Tropic.Good q9 true true q22) => have q286 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q103) q269 :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q285) q283 q286 :) :); have q290 := (fun (q265 : ¬Tropic.Promo q9 true q22 q25) => have q266 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q9 q32 15 q25 37 rfl rfl) q265 :); have q267 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))) q266 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14)))
       (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q61 q65) :); have q268 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q32 _ q22 _ (@Tropic.Lin.radd q9 q32 _ _ q61 q25 _ (Tropic.spot_intro q9 q32 15 q25 37 rfl rfl) q22 _
       (Tropic.spot_intro q9 q32 12 q22 37 rfl rfl) (@Tropic.Op.subRow q9 q22 q25))) _ q267 :); (Tropic.Lin.finish q9 q32 true q22 true (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.spot_intro q9 q32 12 q22 37 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 14)) (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))))) q268 0 (@Tropic.checked q9 q32 _ 37 rfl rfl) q288 :) :); have q291 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q290) :);
       have q292 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q285) q283 :); have q294 := (fun (q264 : Tropic.Good q9 false false q26) => have q293 := (Tropic.Step.prod_left q9 q28 q29 q25 rfl (@Iff.mp _ _
       (@Tropic.Step.pow_zero_link q9 q28 q26 1 rfl) q264) :); (Tropic.Step.cmp_link _ q18 _ _ q291 q292 q293 :) :); have q295 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q9 q32 q146 _ (@Tropic.Mag.ofMul q9 q32 q28 _
       (Tropic.spot_intro q9 q32 18 q28 37 rfl rfl) q29 _ (Tropic.spot_intro q9 q32 19 q29 37 rfl rfl) q25 _ (Tropic.spot_intro q9 q32 15 q25 37 rfl rfl) rfl (@Tropic.Step.cmp_link q9 q18 q22 q25 q291 q292))) 2 :); have q298 := (fun
       (q296 : Tropic.Good q9 false false q28) => Tropic.Step.cmp_link _ q18 _ _ q291 q292 (Tropic.Step.prod_left q9 q28 q29 q25 rfl q296) :); have q299 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q9 q32 18 q28 37 rfl rfl) _ _
       (Tropic.spot_intro q9 q32 16 q26 37 rfl rfl) _ rfl q298 :); have q300 := (Tropic.Mag.ofUnit _ _ q146 _ (Tropic.Mag.negUnit _ _ _ q299) :); have q301 := (Tropic.Mag.plus _ _ _ _ q153 _ (Tropic.Mag.plus _ _ _ _ q295 _ q300) :);
       have q310 := (fun (q307 : Tropic.Good q9 true true q29) => have q308 := (Tropic.Step.prod_sign q9 q28 q29 q25 rfl false true (@Iff.mp _ _ (@RTrop.le G _ _) (@Arena.Pt.d_nonneg G _ _ _ _)) q307 :); (Tropic.Step.promo_sign _ _ _ _
       (Classical.byContradiction q290) q308 :) :); have q312 := (fun (q303 : ¬Tropic.Cmp q9 q18 q29 q10) => have q304 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q32 1 q10 37 rfl rfl) q303 :);
       have q305 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1))) q304 2 :); have q306 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q29 _ q179) _ (Tropic.Lin.plus _ _ _ _ _ q305 _ q245) :);
       (Tropic.Lin.finish q9 q32 true q29 true (Tropic.Pack.spot (Nat.pow 37 19)) (Tropic.spot_intro q9 q32 19 q29 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 37 23)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 24)) 1) (Tropic.Pack.swap
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 25)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 23)) (Tropic.Pack.spot (Nat.pow 37 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 19))))))
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 25))) 2))) q306 0 (@Tropic.checked q9 q32 _ 37 rfl rfl) q310 :) :);
       have q315 := (fun (q313 : Tropic.Good q9 false false q29) => Tropic.Step.cmp_link _ q18 _ _ q291 q292 (Tropic.Step.prod_right q9 q28 q29 q25 rfl q313) :); have q316 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q9 q32 19 q29 37 rfl rfl) _ _ (Tropic.spot_intro q9 q32 1 q10 37 rfl rfl) (Classical.byContradiction q312) q315 (Tropic.Mag.twoMark q9 q146) :); have q317 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.times q9 q32 q146 _ (@Tropic.Mag.weak q9 q32 q146 q18 q22 _ (Tropic.spot_intro q9 q32 12 q22 37 rfl rfl) q25 _ (Tropic.spot_intro q9 q32 15 q25 37 rfl rfl) q291 q292 (Tropic.Mag.twoMark q9 q146)) 2) _
       (Tropic.Mag.times _ _ _ _ q316 2) :); have q321 := (fun (q263 : Tropic.Promo q9 true q23 q22) => have q302 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q9 q32 q146 _ (@Tropic.Mag.weak q9 q32 q146 q18 q27 _
       (Tropic.spot_intro q9 q32 17 q27 37 rfl rfl) q23 _ (Tropic.spot_intro q9 q32 11 q23 37 rfl rfl) (Classical.byContradiction q261) q93 (Tropic.Mag.twoMark q9 q146)) 2) _ (@Tropic.Mag.times q9 q32 q146 _
       (@Tropic.Mag.weak q9 q32 q146 q18 q23 _ (Tropic.spot_intro q9 q32 11 q23 37 rfl rfl) q22 _ (Tropic.spot_intro q9 q32 12 q22 37 rfl rfl) (@Tropic.Step.promo_cmp q9 q23 q22 _ q263) (@Tropic.Step.cmp_link q9 q18 q27 q23
       (Classical.byContradiction q261) q93) (Tropic.Mag.twoMark q9 q146)) 2) :); have q318 := (Tropic.Mag.plus _ _ _ _ q301 _ (Tropic.Mag.plus _ _ _ _ q302 _ q317) :); have q319 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q9 q32 16 q26 37 rfl rfl) _ _ (Tropic.spot_intro q9 q32 1 q10 37 rfl rfl) q57 q294 _ q318 (@Tropic.checked q9 q32 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q319 q239) :) :);
       have q322 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q32 12 q22 37 rfl rfl) q321 :); have q323 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))) q322 2 :);
       have q325 := (Tropic.Lin.plus _ _ _ _ _ q323 (Tropic.Pack.spot (Nat.pow 37 13)) q324 :); have q328 := (fun (q262 : ¬Tropic.Good q9 true true q23) => Tropic.Lin.finish q9 q32 true q23 true (Tropic.Pack.spot (Nat.pow 37 11))
       (Tropic.spot_intro q9 q32 11 q23 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 8)) (Tropic.Pack.spot (Nat.pow 37 9))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 37 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 11)) (Tropic.Pack.spot (Nat.pow 37 9))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 37 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 13)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))))))) (Tropic.Pack.spot
       (Nat.pow 37 10))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))) 2) (Tropic.Pack.spot (Nat.pow 37 13)))) (Tropic.Lin.plus _ _ _ _ _ q326 _ q325) 0
       (@Tropic.checked q9 q32 _ 37 rfl rfl) q262 :); have q329 := (Tropic.Step.sign_zero _ q23 (@Tropic.Op.maxX q9 q21 _) (Classical.byContradiction q328) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q261) q93 q329 :) :);
       have q333 := (Tropic.Mag.weak _ _ _ _ _ _ q161 _ _ (Tropic.spot_intro q9 q32 1 q10 37 rfl rfl) q332 q331 q151 :); have q449 := (fun (q340 : ¬Tropic.Good q9 true false (Scale.R.val (dim X))) =>
       have q378 := (Tropic.Lin.ofGood _ _ true q29 true _ _ q161 (Tropic.Step.sign_cover _ _ q340) :); have q379 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 25))) q378 2 :); have q385 := (fun
       (q342 : Tropic.Cmp q9 q18 q27 q22) => have q349 := (fun (q347 : Tropic.Good q9 true true q22) => have q348 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q103) q347 :); (Tropic.Step.cmp_link _ _ _ _ q342 q93 q348 :) :);
       have q351 := (fun (q343 : ¬Tropic.Promo q9 true q22 q25) => have q344 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q32 15 q25 37 rfl rfl) q343 :); have q345 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 37 15))) q344 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q61 q65) :); have q346 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q32 _ q22 _
       (@Tropic.Lin.radd q9 q32 _ _ q61 q25 _ (Tropic.spot_intro q9 q32 15 q25 37 rfl rfl) q22 _ (Tropic.spot_intro q9 q32 12 q22 37 rfl rfl) (@Tropic.Op.subRow q9 q22 q25))) _ q345 :); (Tropic.Lin.finish q9 q32 true q22 true
       (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.spot_intro q9 q32 12 q22 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 14)) (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 37 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))))) q346 0 (@Tropic.checked q9 q32 _ 37 rfl rfl) q349 :) :);
       have q355 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q351) :); have q358 := (fun (q354 : Tropic.Good q9 false false q26) => have q356 := (Tropic.Step.prod_left q9 q28 q29 q25 rfl (@Iff.mp _ _
       (@Tropic.Step.pow_zero_link q9 q28 q26 1 rfl) q354) :); (Tropic.Step.cmp_link _ q18 _ _ q355 (Tropic.Step.cmp_link _ _ _ _ q342 q93) q356 :) :); have q359 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q9 q32 q146 _
       (@Tropic.Mag.ofMul q9 q32 q28 _ (Tropic.spot_intro q9 q32 18 q28 37 rfl rfl) q29 _ (Tropic.spot_intro q9 q32 19 q29 37 rfl rfl) q25 _ (Tropic.spot_intro q9 q32 15 q25 37 rfl rfl) rfl (@Tropic.Step.cmp_link q9 q18 q22 q25 q355
       (Tropic.Step.cmp_link _ _ _ _ q342 q93)))) 2 :); have q360 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q152 2) _ q359 :); have q363 := (fun (q361 : Tropic.Good q9 false false q28) => Tropic.Step.cmp_link _ q18 _ _ q355
       (Tropic.Step.cmp_link _ _ _ _ q342 q93) (Tropic.Step.prod_left q9 q28 q29 q25 rfl q361) :); have q364 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q9 q32 18 q28 37 rfl rfl) _ _
       (Tropic.spot_intro q9 q32 16 q26 37 rfl rfl) _ rfl q363 :); have q365 := (Tropic.Mag.ofUnit _ _ q146 _ (Tropic.Mag.negUnit _ _ _ q364) :); have q366 := (Tropic.Mag.plus _ _ _ _ q365 _ (@Tropic.Mag.times q9 q32 q146 _
       (@Tropic.Mag.weak q9 q32 q146 q18 q22 _ (Tropic.spot_intro q9 q32 12 q22 37 rfl rfl) q25 _ (Tropic.spot_intro q9 q32 15 q25 37 rfl rfl) q355 (Tropic.Step.cmp_link _ _ _ _ q342 q93) (Tropic.Mag.twoMark q9 q146)) 2) :);
       have q369 := (fun (q367 : Tropic.Good q9 false false q29) => Tropic.Step.cmp_link _ q18 _ _ q355 (Tropic.Step.cmp_link _ _ _ _ q342 q93) (Tropic.Step.prod_right q9 q28 q29 q25 rfl q367) :); have q375 := (fun
       (q353 : Tropic.Cmp q9 q18 q29 q10) => have q370 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q32 19 q29 37 rfl rfl) _ _ (Tropic.spot_intro q9 q32 1 q10 37 rfl rfl) q353 q369 (Tropic.Mag.twoMark q9 q146) :);
       have q371 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q370 2) _ (@Tropic.Mag.times q9 q32 q146 _ (@Tropic.Mag.weak q9 q32 q146 q18 q27 _ (Tropic.spot_intro q9 q32 17 q27 37 rfl rfl) q22 _
       (Tropic.spot_intro q9 q32 12 q22 37 rfl rfl) q342 q93 (Tropic.Mag.twoMark q9 q146)) 2) :); have q372 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q186 _ q360) _ (Tropic.Mag.plus _ _ _ _ q366 _ q371) :);
       have q373 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q32 16 q26 37 rfl rfl) _ _ (Tropic.spot_intro q9 q32 1 q10 37 rfl rfl) q57 q358 _ q372 (@Tropic.checked q9 q32 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _
       (Tropic.Mag.joinOut _ _ _ _ q373 q239) :) :); have q376 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q32 1 q10 37 rfl rfl) q375 :); have q377 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 37 1))) q376 2 :); have q380 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q29 _ q179) _ (Tropic.Lin.plus _ _ _ _ _ q377 _ q379) :); have q382 := (fun (q352 : ¬Tropic.Good q9 true true q29) =>
       Tropic.Lin.finish q9 q32 true q29 true (Tropic.Pack.spot (Nat.pow 37 19)) (Tropic.spot_intro q9 q32 19 q29 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 37 23)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 24)) 1) (Tropic.Pack.swap
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 25)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 23)) (Tropic.Pack.spot (Nat.pow 37 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 19))))))
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 25))) 2))) q380 0 (@Tropic.checked q9 q32 _ 37 rfl rfl) q352 :);
       have q383 := (Tropic.Step.prod_sign q9 q28 q29 q25 rfl false true (@Iff.mp _ _ (@RTrop.le G _ _) (@Arena.Pt.d_nonneg G _ _ _ _)) (Classical.byContradiction q382) :); (Tropic.Step.promo_sign _ _ _ _
       (Classical.byContradiction q351) q383 :) :); have q386 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q32 12 q22 37 rfl rfl) q385 :); have q387 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q27 _ q82)
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))) q386 :); have q391 := (fun (q341 : ¬Tropic.Cmp q9 q18 q27 q23) => have q388 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q32 11 q23 37 rfl rfl) q341 :);
       have q389 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 11)) q388 (Tropic.Pack.spot (Nat.pow 37 32)) q258 :); (Tropic.Lin.finish q9 q32 false q27 false (Tropic.Pack.spot (Nat.pow 37 17))
       (Tropic.spot_intro q9 q32 17 q27 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 26)) (Tropic.Pack.spot (Nat.pow 37 27)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 28)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 29)) (Tropic.Pack.spot (Nat.pow 37 30))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 37 31))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Pack.spot (Nat.pow 37 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 26)))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.spot (Nat.pow 37 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 27)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 37 11)) (Tropic.Pack.spot (Nat.pow 37 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 32)) (Tropic.Pack.spot (Nat.pow 37 31)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 28)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 11)) (Tropic.Pack.spot (Nat.pow 37 32))))
       (Tropic.Lin.plus _ _ _ _ _ q387 _ q389) 0 (@Tropic.checked q9 q32 _ 37 rfl rfl) q93 :) :); have q402 := (Tropic.Lin.ofGood _ _ false q21 true _ _ (@Tropic.spot_intro q9 q32 13 _ 37 rfl rfl) (@Tropic.Op.maxComp q9 q21 _
       (@Tropic.Step.cmp_link q9 q18 q27 q23 (Classical.byContradiction q391) q93)) :); have q405 := (fun (q400 : ¬Tropic.Cmp q9 q18 q21 q22) => have q401 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q9 q32 12 q22 37 rfl rfl) q400 :); have q403 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 12)) q401 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 13))) q402 :);
       (Tropic.Lin.finish q9 q32 false q21 true (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.spot_intro q9 q32 9 q21 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 37 8)) (Tropic.Pack.spot (Nat.pow 37 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 13)) (Tropic.Pack.spot (Nat.pow 37 8)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 13)))))
       (Tropic.Lin.plus _ _ _ _ _ q72 _ q403) 0 (@Tropic.checked q9 q32 _ 37 rfl rfl) q283 :) :); have q408 := (fun (q399 : Tropic.Good q9 true true q22) => have q406 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q103) q399 :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q405) q283 q406 :) :); have q410 := (fun (q395 : ¬Tropic.Promo q9 true q22 q25) => have q396 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q9 q32 15 q25 37 rfl rfl) q395 :); have q397 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))) q396 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14)))
       (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q61 q65) :); have q398 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q32 _ q22 _ (@Tropic.Lin.radd q9 q32 _ _ q61 q25 _ (Tropic.spot_intro q9 q32 15 q25 37 rfl rfl) q22 _
       (Tropic.spot_intro q9 q32 12 q22 37 rfl rfl) (@Tropic.Op.subRow q9 q22 q25))) _ q397 :); (Tropic.Lin.finish q9 q32 true q22 true (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.spot_intro q9 q32 12 q22 37 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 14)) (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))))) q398 0 (@Tropic.checked q9 q32 _ 37 rfl rfl) q408 :) :); have q411 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q410) :);
       have q412 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q405) q283 :); have q414 := (fun (q394 : Tropic.Good q9 false false q26) => have q413 := (Tropic.Step.prod_left q9 q28 q29 q25 rfl (@Iff.mp _ _
       (@Tropic.Step.pow_zero_link q9 q28 q26 1 rfl) q394) :); (Tropic.Step.cmp_link _ q18 _ _ q411 q412 q413 :) :); have q415 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q9 q32 q146 _ (@Tropic.Mag.ofMul q9 q32 q28 _
       (Tropic.spot_intro q9 q32 18 q28 37 rfl rfl) q29 _ (Tropic.spot_intro q9 q32 19 q29 37 rfl rfl) q25 _ (Tropic.spot_intro q9 q32 15 q25 37 rfl rfl) rfl (@Tropic.Step.cmp_link q9 q18 q22 q25 q411 q412))) 2 :); have q418 := (fun
       (q416 : Tropic.Good q9 false false q28) => Tropic.Step.cmp_link _ q18 _ _ q411 q412 (Tropic.Step.prod_left q9 q28 q29 q25 rfl q416) :); have q419 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q9 q32 18 q28 37 rfl rfl) _ _
       (Tropic.spot_intro q9 q32 16 q26 37 rfl rfl) _ rfl q418 :); have q420 := (Tropic.Mag.ofUnit _ _ q146 _ (Tropic.Mag.negUnit _ _ _ q419) :); have q421 := (Tropic.Mag.plus _ _ _ _ q153 _ (Tropic.Mag.plus _ _ _ _ q415 _ q420) :);
       have q430 := (fun (q427 : Tropic.Good q9 true true q29) => have q428 := (Tropic.Step.prod_sign q9 q28 q29 q25 rfl false true (@Iff.mp _ _ (@RTrop.le G _ _) (@Arena.Pt.d_nonneg G _ _ _ _)) q427 :); (Tropic.Step.promo_sign _ _ _ _
       (Classical.byContradiction q410) q428 :) :); have q432 := (fun (q423 : ¬Tropic.Cmp q9 q18 q29 q10) => have q424 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q32 1 q10 37 rfl rfl) q423 :);
       have q425 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1))) q424 2 :); have q426 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q29 _ q179) _ (Tropic.Lin.plus _ _ _ _ _ q425 _ q379) :);
       (Tropic.Lin.finish q9 q32 true q29 true (Tropic.Pack.spot (Nat.pow 37 19)) (Tropic.spot_intro q9 q32 19 q29 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 37 23)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 24)) 1) (Tropic.Pack.swap
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 25)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 23)) (Tropic.Pack.spot (Nat.pow 37 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 19))))))
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 25))) 2))) q426 0 (@Tropic.checked q9 q32 _ 37 rfl rfl) q430 :) :);
       have q435 := (fun (q433 : Tropic.Good q9 false false q29) => Tropic.Step.cmp_link _ q18 _ _ q411 q412 (Tropic.Step.prod_right q9 q28 q29 q25 rfl q433) :); have q436 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q9 q32 19 q29 37 rfl rfl) _ _ (Tropic.spot_intro q9 q32 1 q10 37 rfl rfl) (Classical.byContradiction q432) q435 (Tropic.Mag.twoMark q9 q146) :); have q437 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.times q9 q32 q146 _ (@Tropic.Mag.weak q9 q32 q146 q18 q22 _ (Tropic.spot_intro q9 q32 12 q22 37 rfl rfl) q25 _ (Tropic.spot_intro q9 q32 15 q25 37 rfl rfl) q411 q412 (Tropic.Mag.twoMark q9 q146)) 2) _
       (Tropic.Mag.times _ _ _ _ q436 2) :); have q441 := (fun (q393 : Tropic.Promo q9 true q23 q22) => have q422 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q9 q32 q146 _ (@Tropic.Mag.weak q9 q32 q146 q18 q27 _
       (Tropic.spot_intro q9 q32 17 q27 37 rfl rfl) q23 _ (Tropic.spot_intro q9 q32 11 q23 37 rfl rfl) (Classical.byContradiction q391) q93 (Tropic.Mag.twoMark q9 q146)) 2) _ (@Tropic.Mag.times q9 q32 q146 _
       (@Tropic.Mag.weak q9 q32 q146 q18 q23 _ (Tropic.spot_intro q9 q32 11 q23 37 rfl rfl) q22 _ (Tropic.spot_intro q9 q32 12 q22 37 rfl rfl) (@Tropic.Step.promo_cmp q9 q23 q22 _ q393) (@Tropic.Step.cmp_link q9 q18 q27 q23
       (Classical.byContradiction q391) q93) (Tropic.Mag.twoMark q9 q146)) 2) :); have q438 := (Tropic.Mag.plus _ _ _ _ q421 _ (Tropic.Mag.plus _ _ _ _ q422 _ q437) :); have q439 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q9 q32 16 q26 37 rfl rfl) _ _ (Tropic.spot_intro q9 q32 1 q10 37 rfl rfl) q57 q414 _ q438 (@Tropic.checked q9 q32 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q439 q239) :) :);
       have q442 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q32 12 q22 37 rfl rfl) q441 :); have q443 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))) q442 2 :);
       have q444 := (Tropic.Lin.plus _ _ _ _ _ q443 (Tropic.Pack.spot (Nat.pow 37 13)) q324 :); have q446 := (fun (q392 : ¬Tropic.Good q9 true true q23) => Tropic.Lin.finish q9 q32 true q23 true (Tropic.Pack.spot (Nat.pow 37 11))
       (Tropic.spot_intro q9 q32 11 q23 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 8)) (Tropic.Pack.spot (Nat.pow 37 9))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 37 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 11)) (Tropic.Pack.spot (Nat.pow 37 9))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 37 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 13)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))))))) (Tropic.Pack.spot
       (Nat.pow 37 10))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))) 2) (Tropic.Pack.spot (Nat.pow 37 13)))) (Tropic.Lin.plus _ _ _ _ _ q326 _ q444) 0
       (@Tropic.checked q9 q32 _ 37 rfl rfl) q392 :); have q447 := (Tropic.Step.sign_zero _ q23 (@Tropic.Op.maxX q9 q21 _) (Classical.byContradiction q446) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q391) q93 q447 :) :);
       have q451 := (fun (q339 : Tropic.Promo q9 false q10 (Scale.R.val (dim X))) => Tropic.Step.promo_sign _ _ _ _ q339 (Classical.byContradiction q449) :); have q452 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 25))
       (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q161 q451) 2 :); have q456 := (fun (q337 : ¬Tropic.Promo q9 true q10 q29) => have q453 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q32 19 q29 37 rfl rfl) q337 :);
       have q454 := (Tropic.Lin.plus _ _ _ _ _ q452 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 19))) q453 :); (Tropic.Lin.finish q9 q32 true q10 true (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.spot_intro q9 q32 1 q10 37 rfl rfl)
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 23)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 24)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 25)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 23))
       (Tropic.Pack.spot (Nat.pow 37 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 19))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 25)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 19)))))
       (Tropic.Lin.plus _ _ _ _ _ q338 _ q454) 1 (@Tropic.checked q9 q32 _ 37 rfl rfl) (Tropic.Step.pos_one q9) :) :); have q457 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q456) :);
       have q458 := (Tropic.Step.cmp_link _ q18 _ _ q457 (Tropic.Step.cmp_z _ _ _ _ q15) :); have q478 := (fun (q83 : Tropic.Cmp q9 q18 q27 q22) => have q105 := (fun (q89 : Tropic.Good q9 true true q22) =>
       have q104 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q103) q89 :); (Tropic.Step.cmp_link _ _ _ _ q83 q93 q104 :) :); have q107 := (fun (q85 : ¬Tropic.Promo q9 true q22 q25) =>
       have q86 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q32 15 q25 37 rfl rfl) q85 :); have q87 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))) q86 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 37 14))) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q61 q65) :); have q88 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q32 _ q22 _ (@Tropic.Lin.radd q9 q32 _ _ q61 q25 _ (Tropic.spot_intro q9 q32 15 q25 37 rfl rfl) q22 _
       (Tropic.spot_intro q9 q32 12 q22 37 rfl rfl) (@Tropic.Op.subRow q9 q22 q25))) _ q87 :); (Tropic.Lin.finish q9 q32 true q22 true (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.spot_intro q9 q32 12 q22 37 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 14)) (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))))) q88 0 (@Tropic.checked q9 q32 _ 37 rfl rfl) q105 :) :); have q108 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q107) :); have q111 := (fun
       (q84 : Tropic.Good q9 false false q26) => have q109 := (Tropic.Step.prod_left q9 q28 q29 q25 rfl (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q9 q28 q26 1 rfl) q84) :); (Tropic.Step.cmp_link _ q18 _ _ q108
       (Tropic.Step.cmp_link _ _ _ _ q83 q93) q109 :) :); have q154 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q9 q32 q146 _ (@Tropic.Mag.ofMul q9 q32 q28 _ (@Tropic.spot_intro q9 q32 18 q28 37 rfl rfl) q29 _
       (@Tropic.spot_intro q9 q32 19 q29 37 rfl rfl) q25 _ (Tropic.spot_intro q9 q32 15 q25 37 rfl rfl) rfl (@Tropic.Step.cmp_link q9 q18 q22 q25 q108 (Tropic.Step.cmp_link _ _ _ _ q83 q93)))) 2 :); have q157 := (fun
       (q155 : Tropic.Good q9 false false q28) => Tropic.Step.cmp_link _ q18 _ _ q108 (Tropic.Step.cmp_link _ _ _ _ q83 q93) (Tropic.Step.prod_left q9 q28 q29 q25 rfl q155) :); have q158 := (Tropic.Mag.ofPow _ _ _ _
       (Tropic.spot_intro q9 q32 18 q28 37 rfl rfl) _ _ (Tropic.spot_intro q9 q32 16 q26 37 rfl rfl) _ rfl q157 :); have q159 := (Tropic.Mag.ofUnit _ _ q146 _ (Tropic.Mag.negUnit _ _ _ q158) :); have q160 := (Tropic.Mag.plus _ _ _ _ q153 _
       (Tropic.Mag.plus _ _ _ _ q154 _ q159) :); have q334 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q333 2) _ (@Tropic.Mag.times q9 q32 q146 _ (@Tropic.Mag.weak q9 q32 q146 q18 q22 _
       (Tropic.spot_intro q9 q32 12 q22 37 rfl rfl) q25 _ (Tropic.spot_intro q9 q32 15 q25 37 rfl rfl) q108 (Tropic.Step.cmp_link _ _ _ _ q83 q93) (Tropic.Mag.twoMark q9 q146)) 2) :); have q465 := (fun (q336 : Tropic.Cmp q9 q18 q29 q10) =>
       have q459 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q32 19 q29 37 rfl rfl) _ _ (Tropic.spot_intro q9 q32 1 q10 37 rfl rfl) q336 q458 (Tropic.Mag.twoMark q9 q146) :); have q460 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.times _ _ _ _ q459 2) _ (@Tropic.Mag.times q9 q32 q146 _ (@Tropic.Mag.weak q9 q32 q146 q18 q27 _ (Tropic.spot_intro q9 q32 17 q27 37 rfl rfl) q22 _ (Tropic.spot_intro q9 q32 12 q22 37 rfl rfl) q83 q93
       (Tropic.Mag.twoMark q9 q146)) 2) :); have q461 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q32 q146 _ q159 _ (@Tropic.Mag.times q9 q32 q146 _ (@Tropic.Mag.weak q9 q32 q146 q18 q22 _
       (Tropic.spot_intro q9 q32 12 q22 37 rfl rfl) q25 _ (Tropic.spot_intro q9 q32 15 q25 37 rfl rfl) q108 (Tropic.Step.cmp_link _ _ _ _ q83 q93) (Tropic.Mag.twoMark q9 q146)) 2)) _ q460 :); have q462 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.plus q9 q32 q146 _ q186 _ (@Tropic.Mag.plus q9 q32 q146 _ (Tropic.Mag.times _ _ _ _ q152 2) _ q154)) _ q461 :); have q463 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q32 16 q26 37 rfl rfl) _ _
       (Tropic.spot_intro q9 q32 1 q10 37 rfl rfl) q57 q111 _ q462 (@Tropic.checked q9 q32 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q463 q239) :) :); have q466 := (Tropic.Lin.ofSmall _ _ false _ true _ _
       (Tropic.spot_intro q9 q32 1 q10 37 rfl rfl) q465 :); have q467 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1))) q466 2 :); have q472 := (fun (q335 : ¬Tropic.Cmp q9 q18 q29 (Scale.R.val (dim X))) =>
       have q468 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q161 q335 :); have q469 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 25))) q468 2 :); have q470 := (Tropic.Lin.plus _ _ _ _ _
       (@Tropic.Lin.ofZero q9 q32 _ q29 _ q179) _ (Tropic.Lin.plus _ _ _ _ _ q467 _ q469) :); (Tropic.Lin.finish q9 q32 false q29 true (Tropic.Pack.spot (Nat.pow 37 19)) (Tropic.spot_intro q9 q32 19 q29 37 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 23)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 24)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 25)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 23))
       (Tropic.Pack.spot (Nat.pow 37 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 19)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1))) 2) (Tropic.Pack.times (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 37 25))) 2))) q470 0 (@Tropic.checked q9 q32 _ 37 rfl rfl) q458 :) :); have q473 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q32 19 q29 37 rfl rfl) _ _ q161 (Classical.byContradiction q472) q458
       (Tropic.Mag.twoMark q9 q146) :); have q474 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q9 q32 q146 _ (@Tropic.Mag.weak q9 q32 q146 q18 q27 _ (Tropic.spot_intro q9 q32 17 q27 37 rfl rfl) q22 _
       (Tropic.spot_intro q9 q32 12 q22 37 rfl rfl) q83 q93 (Tropic.Mag.twoMark q9 q146)) 2) _ (Tropic.Mag.times _ _ _ _ q473 2) :); have q475 := (Tropic.Mag.plus _ _ _ _ q160 _ (Tropic.Mag.plus _ _ _ _ q334 _ q474) :);
       have q476 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q32 16 q26 37 rfl rfl) _ _ (Tropic.spot_intro q9 q32 1 q10 37 rfl rfl) q57 q111 _ q475 (@Tropic.checked q9 q32 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _
       (Tropic.Mag.joinOut _ _ _ _ q476 q239) :) :); have q479 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q32 12 q22 37 rfl rfl) q478 :); have q480 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q27 _ q82)
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))) q479 :); have q484 := (fun (q74 : ¬Tropic.Cmp q9 q18 q27 q23) => have q481 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q32 11 q23 37 rfl rfl) q74 :);
       have q482 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 11)) q481 (Tropic.Pack.spot (Nat.pow 37 32)) q258 :); (Tropic.Lin.finish q9 q32 false q27 false (Tropic.Pack.spot (Nat.pow 37 17))
       (Tropic.spot_intro q9 q32 17 q27 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 26)) (Tropic.Pack.spot (Nat.pow 37 27)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 28)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 29)) (Tropic.Pack.spot (Nat.pow 37 30))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 37 31))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Pack.spot (Nat.pow 37 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 26)))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.spot (Nat.pow 37 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 27)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 37 11)) (Tropic.Pack.spot (Nat.pow 37 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 32)) (Tropic.Pack.spot (Nat.pow 37 31)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 28)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 11)) (Tropic.Pack.spot (Nat.pow 37 32))))
       (Tropic.Lin.plus _ _ _ _ _ q480 _ q482) 0 (@Tropic.checked q9 q32 _ 37 rfl rfl) q93 :) :); have q485 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q484) q93 :); have q486 := (Tropic.Op.maxComp q9 q21
       (Tropic.Op.neg q9 q21) q485 :); have q487 := (Tropic.Lin.ofGood _ _ false q21 true _ _ (@Tropic.spot_intro q9 q32 13 _ 37 rfl rfl) q486 :); have q490 := (fun (q69 : ¬Tropic.Cmp q9 q18 q21 q22) =>
       have q73 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q32 12 q22 37 rfl rfl) q69 :); have q488 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 12)) q73 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 37 13))) q487 :); (Tropic.Lin.finish q9 q32 false q21 true (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.spot_intro q9 q32 9 q21 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 8)) (Tropic.Pack.spot (Nat.pow 37 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 13))
       (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 37 13))))) (Tropic.Lin.plus _ _ _ _ _ q72 _ q488) 0 (@Tropic.checked q9 q32 _ 37 rfl rfl) q283 :) :); have q493 := (fun (q68 : Tropic.Good q9 true true q22) => have q491 := (Tropic.Step.sign_zero _ _
       (Classical.byContradiction q103) q68 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q490) q283 q491 :) :); have q495 := (fun (q59 : ¬Tropic.Promo q9 true q22 q25) => have q60 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q9 q32 15 q25 37 rfl rfl) q59 :); have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))) q60 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14)))
       (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q61 q65) :); have q67 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q32 _ q22 _ (@Tropic.Lin.radd q9 q32 _ _ (@Tropic.spot_intro q9 q32 14 _ 37 rfl rfl) q25 _
       (@Tropic.spot_intro q9 q32 15 q25 37 rfl rfl) q22 _ (Tropic.spot_intro q9 q32 12 q22 37 rfl rfl) (@Tropic.Op.subRow q9 q22 q25))) _ q66 :); (Tropic.Lin.finish q9 q32 true q22 true (Tropic.Pack.spot (Nat.pow 37 12))
       (Tropic.spot_intro q9 q32 12 q22 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 14)) (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))))) q67 0 (@Tropic.checked q9 q32 _ 37 rfl rfl) q493 :) :); have q496 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction q495) :); have q497 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q490) q283 :); have q499 := (fun (q58 : Tropic.Good q9 false false q26) =>
       have q498 := (Tropic.Step.prod_left q9 q28 q29 q25 rfl (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q9 q28 q26 1 rfl) q58) :); (Tropic.Step.cmp_link _ q18 _ _ q496 q497 q498 :) :); have q500 := (Tropic.Mag.times _ _ _ _
       (@Tropic.Mag.ofUnit q9 q32 q146 _ (@Tropic.Mag.ofMul q9 q32 q28 _ (Tropic.spot_intro q9 q32 18 q28 37 rfl rfl) q29 _ (Tropic.spot_intro q9 q32 19 q29 37 rfl rfl) q25 _ (Tropic.spot_intro q9 q32 15 q25 37 rfl rfl) rfl
       (@Tropic.Step.cmp_link q9 q18 q22 q25 q496 q497))) 2 :); have q503 := (fun (q501 : Tropic.Good q9 false false q28) => Tropic.Step.cmp_link _ q18 _ _ q496 q497 (Tropic.Step.prod_left q9 q28 q29 q25 rfl q501) :);
       have q504 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q9 q32 18 q28 37 rfl rfl) _ _ (Tropic.spot_intro q9 q32 16 q26 37 rfl rfl) _ rfl q503 :); have q505 := (Tropic.Mag.ofUnit _ _ q146 _ (Tropic.Mag.negUnit _ _ _ q504) :);
       have q506 := (Tropic.Mag.plus _ _ _ _ q153 _ (Tropic.Mag.plus _ _ _ _ q500 _ q505) :); have q514 := (fun (q511 : Tropic.Good q9 true true q23) => have q512 := (Tropic.Step.sign_zero _ q23 (@Tropic.Op.maxX q9 q21 _) q511 :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q484) q93 q512 :) :); have q516 := (fun (q507 : ¬Tropic.Promo q9 true q23 q22) => have q508 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q9 q32 12 q22 37 rfl rfl) q507 :); have q509 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))) q508 2 :); have q510 := (Tropic.Lin.plus _ _ _ _ _ q509 (Tropic.Pack.spot
       (Nat.pow 37 13)) q324 :); (Tropic.Lin.finish q9 q32 true q23 true (Tropic.Pack.spot (Nat.pow 37 11)) (Tropic.spot_intro q9 q32 11 q23 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 8)) (Tropic.Pack.spot (Nat.pow 37 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 37 11)) (Tropic.Pack.spot (Nat.pow 37 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 13)) (Tropic.Pack.spot (Nat.pow 37 8)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))))))) (Tropic.Pack.spot (Nat.pow 37 10))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))) 2) (Tropic.Pack.spot (Nat.pow 37 13))))
       (Tropic.Lin.plus _ _ _ _ _ q326 _ q510) 0 (@Tropic.checked q9 q32 _ 37 rfl rfl) q514 :) :); have q517 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q516) :); have q518 := (Tropic.Mag.weak _ _ _ q18 _ _
       (Tropic.spot_intro q9 q32 11 q23 37 rfl rfl) _ _ (Tropic.spot_intro q9 q32 12 q22 37 rfl rfl) q517 q485 (Tropic.Mag.twoMark q9 q146) :); have q524 := (fun (q520 : Tropic.Cmp q9 q18 q29 q10) => have q521 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.plus q9 q32 q146 _ (@Tropic.Mag.times q9 q32 q146 _ (@Tropic.Mag.weak q9 q32 q146 q18 q27 _ (Tropic.spot_intro q9 q32 17 q27 37 rfl rfl) q23 _ (Tropic.spot_intro q9 q32 11 q23 37 rfl rfl)
       (Classical.byContradiction q484) q93 (Tropic.Mag.twoMark q9 q146)) 2) _ (Tropic.Mag.times _ _ _ _ q518 2)) _ (@Tropic.Mag.plus q9 q32 q146 _ (@Tropic.Mag.times q9 q32 q146 _ (@Tropic.Mag.weak q9 q32 q146 q18 q22 _
       (Tropic.spot_intro q9 q32 12 q22 37 rfl rfl) q25 _ (Tropic.spot_intro q9 q32 15 q25 37 rfl rfl) q496 q497 (Tropic.Mag.twoMark q9 q146)) 2) _ (@Tropic.Mag.times q9 q32 q146 _ (@Tropic.Mag.weak q9 q32 q146 q18 q29 _
       (Tropic.spot_intro q9 q32 19 q29 37 rfl rfl) q10 _ (Tropic.spot_intro q9 q32 1 q10 37 rfl rfl) q520 q458 (Tropic.Mag.twoMark q9 q146)) 2)) :); have q522 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q9 q32 16 q26 37 rfl rfl) _ _ (Tropic.spot_intro q9 q32 1 q10 37 rfl rfl) q57 q499 _ (Tropic.Mag.plus _ _ _ _ q506 _ q521) (@Tropic.checked q9 q32 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _
       (Tropic.Mag.joinOut _ _ _ _ q522 q239) :) :); have q525 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q32 1 q10 37 rfl rfl) q524 :); have q526 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 37 1))) q525 2 :); have q531 := (fun (q519 : ¬Tropic.Cmp q9 q18 q29 (Scale.R.val (dim X))) => have q527 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q161 q519 :); have q528 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 37 25))) q527 2 :); have q529 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q32 _ q29 _ q179) _ (Tropic.Lin.plus _ _ _ _ _ q526 _ q528) :); (Tropic.Lin.finish q9 q32 false q29 true (Tropic.Pack.spot
       (Nat.pow 37 19)) (Tropic.spot_intro q9 q32 19 q29 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 23)) 1) (Tropic.Pack.swap (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 37 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 24)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 25)) 2))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 23)) (Tropic.Pack.spot (Nat.pow 37 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 19)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 37 1))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 25))) 2))) q529 0 (@Tropic.checked q9 q32 _ 37 rfl rfl) q458 :) :); have q532 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q9 q32 19 q29 37 rfl rfl) _ _ q161 (Classical.byContradiction q531) q458 (Tropic.Mag.twoMark q9 q146) :); have q533 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q9 q32 q146 _
       (@Tropic.Mag.weak q9 q32 q146 q18 q22 _ (Tropic.spot_intro q9 q32 12 q22 37 rfl rfl) q25 _ (Tropic.spot_intro q9 q32 15 q25 37 rfl rfl) q496 q497 (Tropic.Mag.twoMark q9 q146)) 2) _ (Tropic.Mag.times _ _ _ _ q532 2) :);
       have q534 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q518 2) _ q533 :); have q535 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q32 q146 _ (Tropic.Mag.times _ _ _ _ q333 2) _ (@Tropic.Mag.times q9 q32 q146 _
       (@Tropic.Mag.weak q9 q32 q146 q18 q27 _ (Tropic.spot_intro q9 q32 17 q27 37 rfl rfl) q23 _ (Tropic.spot_intro q9 q32 11 q23 37 rfl rfl) (Classical.byContradiction q484) q93 (Tropic.Mag.twoMark q9 q146)) 2)) _ q534 :);
       have q536 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q32 16 q26 37 rfl rfl) _ _ (Tropic.spot_intro q9 q32 1 q10 37 rfl rfl) q57 q499 _ (Tropic.Mag.plus _ _ _ _ q506 _ q535) (@Tropic.checked q9 q32 _ 37 rfl rfl) :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q536 q239) :) :); have q539 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q32 6 q6 37 rfl rfl) q538 :); have q544 := (fun (q52 : ¬Tropic.Promo q9 false q12 q19) =>
       have q540 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q32 0 q19 37 rfl rfl) q52 :); have q541 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))) q539 (Tropic.Pack.spot
       (Nat.pow 37 0)) q540 :); (Tropic.Lin.finish q9 q32 true q12 true (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.spot_intro q9 q32 3 q12 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))) (Tropic.Pack.spot (Nat.pow 37 0))))
       (Tropic.Lin.plus _ _ _ _ _ q53 _ q541) 0 (@Tropic.checked q9 q32 _ 37 rfl rfl) q542 :) :); have q545 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q544) :); have q548 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q546 _ q547) _ (@Tropic.Mag.plus q9 q32 _ _ (@Tropic.Mag.weak q9 q32 _ q18 q20 _ (Tropic.spot_intro q9 q32 2 q20 37 rfl rfl) q12 _ (Tropic.spot_intro q9 q32 3 q12 37 rfl rfl)
       (Tropic.Step.cost_ub _ _ q145) q117 (Tropic.Mag.twoMark q9 (Scale.v G))) _ (@Tropic.Mag.weak q9 q32 _ q18 q12 _ (Tropic.spot_intro q9 q32 3 q12 37 rfl rfl) q19 _ (Tropic.spot_intro q9 q32 0 q19 37 rfl rfl) q545 q140
       (Tropic.Mag.twoMark q9 (Scale.v G)))) :); have q550 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q32 0 q19 37 rfl rfl) _ _ (Tropic.spot_intro q9 q32 1 q10 37 rfl rfl) q51
       (Tropic.Step.cmp_link _ q18 _ _ q545 q140) _ q548 q549 :); (Tropic.Mag.finish _ _ q550 :)
     exact Classical.byContradiction q551)

theorem fee_elastic (mod : P ≼ₐ[(c.q:ℝˢ)] 1) (room : Room c B)
    {w} (pose : Pose c P B w) :
    Elastic c (fun F => -r.fee w F) where
  mid F H := by
    unfold fee width
    linarith only [mid_pair F H (r.warm w),mid_pair F H (r.cold w)]
  near {F H} e := by
    have mw : (r.warm w).norm ≼ₐ[G.res c.S] 1 := by
      (set_option backward.isDefEq.respectTransparency false in
       let q2 : (Hy ℝ) := hnatCast (Clock.S c)
       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
       let q6 := Scale.R.val (Flag.norm (Rig.warm r w)) ^ 2
       let q8 := Scale.R.val (Scale.res G q2)
       let q9 := Tropic.Step.one q5
       have q14 := @Iff.mp _ (¬Tropic.Cmp q5 q2 (Scale.v G) q9) (@Iff.refl _) (@And.left _ _ (@Clock.S_trigger G c))
       let q15 := Tropic.Step.two q5
       let q16 := Scale.R.val (Scale.res G P)
       let q17 := Scale.R.val (Scale.res G B)
       let q18 := q2 - q8
       let q19 : (Tropic.Basis q5) := { base := 29, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => Scale.v G) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Scale.v G)) fun h =>
                                          P - q16)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Scale.R.val (Arena.Pt.norm (finePt (Rig.warm r w)))) fun h => q6) (Tropic.fork q5 6 (fun h => q17) (Tropic.fork q5 7 (fun h => q17 ^ 2)
                                          fun h => q16)))) (Tropic.fork q5 13 (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => Scale.R.val (Scale.res G B ^ 2) * q16) fun h => B) (Tropic.fork q5 11 (fun h => P) (Tropic.fork q5 12 (fun h =>
         Tropic.Op.sub q5 q6 (Scale.R.val (Scale.res G B ^ 2) * q16)) fun h => Tropic.Step.cost q5 q2))) (Tropic.fork q5 15 (Tropic.fork q5 14 (fun h => Tropic.Step.cost q5 q8) fun h => q8) (Tropic.fork q5 16 (fun h => q2)
         (Tropic.fork q5 17 (fun h => q18) fun h => B - q17)))) }
       have q20 := Tropic.spot_intro q5 q19 1 (Scale.v G) 29 rfl rfl
       have q21 := Tropic.spot_intro q5 q19 2 (Tropic.Step.cost q5 (Scale.v G)) 29 rfl rfl
       let q22 := Tropic.Mag.join q5 q2 (Scale.v G)
       have q23 := Tropic.Mag.weak _ _ _ q15 _ _ q20 _ _ q21 (Tropic.Step.cost_lb q5 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.twoMark q5 q22)
       have q24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 2 _ 29 rfl rfl) (@Tropic.Mag.rightMark q5 _ q2 _ (@Tropic.Mag.rootMark q5 _))) _ q23
       have q25 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q9 29 rfl rfl))) _ q24
       have q26 := Tropic.checked q5 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.plus
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1))))))) 29 rfl rfl
       have q29 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Scale.v G) (hnatCast (Clock.q c)))
       have q31 := Tropic.checked q5 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 29 11))))) 29 rfl rfl
       have q33 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q19 _ _ (@Tropic.Mag.ofOne q5 q19 _ (Tropic.spot_intro q5 q19 0 q9 29 rfl rfl))) _ (@Tropic.Mag.plus q5 q19 _ _ (@Tropic.Mag.marked q5 q19 _ _ _ q21
         (@Tropic.Mag.leftMark q5 _ _ _ q29)) _ (@Tropic.Mag.weak q5 q19 _ q15 _ _ q20 _ _ q21 (Tropic.Step.cost_lb q5 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q14) (@Tropic.Mag.twoMark q5 _)))
       have q40 := Tropic.Lin.ofZero _ _ true q16 _ (@Tropic.Lin.rzNeg q5 q19 _ (@Tropic.Lin.radd q5 q19 _ _ (Tropic.spot_intro q5 q19 3 (P - q16) 29 rfl rfl) q16 _ (Tropic.spot_intro q5 q19 8 q16 29 rfl rfl) P _
         (Tropic.spot_intro q5 q19 11 P 29 rfl rfl) (@Tropic.Op.subRow q5 P q16)))
       have q42 := Tropic.spot_intro q5 q19 4 (Scale.R.val (Arena.Pt.norm (finePt (Rig.warm r w)))) 29 rfl rfl
       have q43 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q19 0 q9 29 rfl rfl)
       let q44 := Tropic.Mag.join q5 q8 (hnatCast (Clock.q c))
       have q45 := Tropic.Mag.ofUnit _ _ q44 _ (Tropic.Mag.negUnit _ _ _ q43)
       have q49 := Tropic.spot_intro q5 q19 12 (Tropic.Op.sub q5 q6 (Scale.R.val (Scale.res G B ^ 2) * q16) :) 29 rfl rfl
       have q50 := @Iff.mp (Scale.R.val (Flag.norm (Rig.warm r w) ^ 2) ≤ Scale.R.val (Scale.res G B ^ 2 * Scale.res G P) :) (Tropic.Good q5 true true (Tropic.Op.sub q5 q6 (Scale.R.val (Scale.res G B ^ 2) * q16)) :)
         (@Tropic.Op.leSub q5 q6 _) (@Iff.mp _ _ (@RTrop.le G _ _) (@warm_norm G kx C I D X Z c P p B h r L w room pose))
       have q62 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q44)
       have q65 := Tropic.spot_intro q5 q19 7 (q17 ^ 2 :) 29 rfl rfl
       have q73 := Tropic.Lin.ofZero _ _ false q17 _ (@Tropic.Lin.rzNeg q5 q19 _ (@Tropic.Lin.radd q5 q19 _ _ (@Tropic.spot_intro q5 q19 18 _ 29 rfl rfl) q17 _ (Tropic.spot_intro q5 q19 6 q17 29 rfl rfl) B _
         (Tropic.spot_intro q5 q19 10 B 29 rfl rfl) (@Tropic.Op.subRow q5 B q17)))
       have q77 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q22)
       have q101 := Tropic.spot_intro q5 q19 13 (Tropic.Step.cost q5 q2) 29 rfl rfl
       have q102 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q44)
       have q103 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q19 14 _ 29 rfl rfl) q102
       have q108 := @Iff.mp _ (¬Tropic.Cmp q5 (hnatCast (Clock.q c)) q2 q9) (@Iff.refl _) (@And.right _ _ (@Clock.S_trigger G c))
       have q109 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q5 q19 16 q2 29 rfl rfl) _ _ q101 (Tropic.Step.cost_lb q5 q2) (Tropic.Step.cmp_z _ _ _ _ q108) (Tropic.Mag.twoMark q5 q22)
       have q110 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q101 q77) _ q109
       have q111 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q22 _ q43) _ q110
       have q118 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q43)
       have q119 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ q101
       have q121 := Tropic.Mag.ofUnit _ _ (hnatCast (Clock.q c)) _ q43
       have q122 := Tropic.Mag.ofUnit _ _ (hnatCast (Clock.q c)) _ (Tropic.Mag.negUnit _ _ _ q43)
       have q123 := Tropic.Step.cmp_link _ q15 _ _ (Tropic.Step.cost_lb q5 q2) (Tropic.Step.cmp_z _ _ _ _ q108)
       have q125 := Tropic.checked q5 q19 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 29 13)))))) 29 rfl rfl
       have q127 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q5 q19 16 q2 29 rfl rfl) _ _ q101 (Tropic.Step.cost_lb q5 q2) (Tropic.Step.cmp_z _ _ _ _ q108) (Tropic.Mag.twoMark q5 (hnatCast (Clock.q c)))
       have q141 := fun (q139 : Tropic.Good q5 true true q2) => have q140 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (Clock.S c)) q139 :); (Tropic.Step.cmp_z _ _ _ _ q108 q140 :)
       have q175 := fun (q1 : ¬Grow (Scale.res G q2) (Flag.norm (Rig.warm r w)) 1) => have q10 := (fun (q7 : Tropic.Cmp q5 q8 (Scale.R.val (Arena.Pt.norm (finePt (Rig.warm r w)))) q9) => q1 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q7) :);
         have q12 := (fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.cmp_z _ _ _ _ q10 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 _ q6 1 rfl) q3) :); have q13 := (Tropic.Step.cmp_link q5 (Scale.v G) q6 q9 (@Scale.R.mod G
         (Flag.norm (Rig.warm r w) ^ 2 :)) q12 :); have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 0 q9 29 rfl rfl) _ _ q20 q14 q13 _ q25 q26 :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (Tropic.spot_intro q5 q19 0 q9 29 rfl rfl) _ _ q20 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))) q13 _ q33 q26 :); have q36 := (fun (q28 : ¬Tropic.Cmp q5 (Scale.v G) P q9) =>
         have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 11 P 29 rfl rfl) _ _ (Tropic.spot_intro q5 q19 0 q9 29 rfl rfl) mod (Tropic.Step.cmp_z _ _ _ _ q28) (Tropic.Mag.rightMark _ _ _ _ q29) :);
         have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 0 q9 29 rfl rfl) _ _ (Tropic.spot_intro q5 q19 11 P 29 rfl rfl) q28 q13 _ q30 q31 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q34) :) :);
         have q37 := (Tropic.Op.impApp _ _ (@Scale.res_approx G P) (Classical.byContradiction q36) :); have q38 := (@Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q9 (P - q16)) (@Iff.refl _) q37 :); have q46 := (Tropic.Mag.strong _ _ q44 _ _ _
         (Tropic.spot_intro q5 q19 0 q9 29 rfl rfl) _ _ q42 q10 q13 :); have q55 := (fun (q53 : Tropic.Good q5 true true q6) => Tropic.Step.cmp_z _ _ _ _ q10 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 _ q6 1 rfl)
         (@Tropic.Step.sign_zero q5 q6 (@Tropic.Step.pow_even q5 _ q6 1 rfl) q53)) :); have q57 := (fun (q48 : (¬Tropic.Promo q5 true q6 (Scale.R.val (Scale.res G B ^ 2) * q16) :)) => have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 29 9))) (@Tropic.Lin.ofNotPromo q5 q19 q6 _ _ _ (@Tropic.spot_intro q5 q19 9 _ 29 rfl rfl) q48) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q49 q50) :);
         have q52 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q19 _ q6 _ (@Tropic.Lin.radd q5 q19 _ _ (@Tropic.spot_intro q5 q19 12 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 9 _ 29 rfl rfl) q6 _
         (Tropic.spot_intro q5 q19 5 q6 29 rfl rfl) (@Tropic.Op.subRow q5 q6 _))) _ q51 :); (Tropic.Lin.finish q5 q19 true q6 true (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.spot_intro q5 q19 5 q6 29 rfl rfl) (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9)))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))))) q52 0 (@Tropic.checked q5 q19 _ 29 rfl rfl) q55 :) :); have q58 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q57) :); have q60 := (fun
         (q47 : Tropic.Good q5 false false q16) => Tropic.Step.cmp_link _ q15 _ _ q58 q12 (@Tropic.Step.prod_right q5 _ q16 _ rfl q47) :); have q64 := (Tropic.Mag.ofUnit _ _ q44 _ (@Tropic.Mag.negUnit q5 q19 _
         (@Tropic.Mag.ofPow q5 q19 _ _ q42 q6 _ (Tropic.spot_intro q5 q19 5 q6 29 rfl rfl) 2 rfl (@Tropic.Step.cmp_z q5 q8 _ q9 q10))) :); have q68 := (fun (q66 : Tropic.Good q5 false false q17) => Tropic.Step.cmp_link _ q15 _ _ q58 q12
         (@Tropic.Step.prod_left q5 _ q16 _ rfl (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q5 q17 _ 1 rfl) q66)) :); have q69 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q19 6 q17 29 rfl rfl) _ _ q65 _ rfl q68 :);
         have q70 := (Tropic.Mag.plus _ _ _ _ q64 _ (Tropic.Mag.ofUnit _ _ q44 _ q69) :); have q81 := (fun (q76 : ¬Tropic.Cmp q5 (Scale.v G) B q9) => have q78 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 10 B 29 rfl rfl) _ _
         (Tropic.spot_intro q5 q19 0 q9 29 rfl rfl) (Room.mod room) (Tropic.Step.cmp_z _ _ _ _ q76) q77 :); have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 0 q9 29 rfl rfl) _ _
         (Tropic.spot_intro q5 q19 10 B 29 rfl rfl) q76 q13 _ q78 (@Tropic.checked q5 q19 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q27 q79) :) :); have q82 := (Tropic.Op.impApp _ _ (@Scale.res_approx G B)
         (Classical.byContradiction q81) :); have q83 := (@Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q9 (B - q17)) (@Iff.refl _) q82 :); have q84 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q5 q19 _
         (@Tropic.Mag.ofPow q5 q19 _ _ q42 q6 _ (Tropic.spot_intro q5 q19 5 q6 29 rfl rfl) 2 rfl (@Tropic.Step.cmp_z q5 q8 _ q9 q10))) :); have q85 := (Tropic.Mag.plus _ _ _ _ q84 _ (@Tropic.Mag.ofUnit q5 q19 _ _ q69) :);
         have q86 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q19 _ _ (@Tropic.Mag.ofUnit q5 q19 _ _ (Tropic.Mag.negUnit _ _ _ q43)) _ (@Tropic.Mag.times q5 q19 _ _ (@Tropic.Mag.strong q5 q19 _ q8 q9 _
         (Tropic.spot_intro q5 q19 0 q9 29 rfl rfl) _ _ q42 q10 q13) 2)) _ q85 :); have q89 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 8 q16 29 rfl rfl) _ _ (Tropic.spot_intro q5 q19 0 q9 29 rfl rfl) (@Scale.R.mod G
         (Scale.res G P)) q60 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q90 := (Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q5 q19 5 q6 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 9 _ 29 rfl rfl) q58 q12 (Tropic.Mag.twoMark q5
         (Scale.v G)) :); have q95 := (fun (q75 : Tropic.Cmp q5 q15 q17 (B - q17)) => have q87 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q5 q19 18 (B - q17) 29 rfl rfl) _ _ (Tropic.spot_intro q5 q19 0 q9 29 rfl rfl) q83
         (Tropic.Step.cmp_link _ _ _ _ q75 q68) :); have q88 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q19 _ _ (@Tropic.Mag.ofMul q5 q19 _ _ q65 q16 _ (Tropic.spot_intro q5 q19 8 q16 29 rfl rfl) _ _
         (@Tropic.spot_intro q5 q19 9 _ 29 rfl rfl) rfl (@Tropic.Step.cmp_link q5 q15 q6 _ q58 q12))) _ q87 :); have q91 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 6 q17 29 rfl rfl) _ _ (Tropic.spot_intro q5 q19 18
         (B - q17) 29 rfl rfl) q75 q68 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q92 := (Tropic.Mag.plus _ _ _ _ q90 _ (Tropic.Mag.times _ _ _ _ q91 2) :); have q93 := (Tropic.Mag.plus _ _ _ _ q88 _
         (Tropic.Mag.plus _ _ _ _ q89 _ q92) :); have q94 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 18 (B - q17) 29 rfl rfl) _ _ (Tropic.spot_intro q5 q19 0 q9 29 rfl rfl) q83 (Tropic.Step.cmp_link _ _ _ _ q75 q68) _
         (Tropic.Mag.plus _ _ _ _ q86 _ q93) (@Tropic.checked q5 q19 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q94 :) :); have q96 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q19 18 (B - q17) 29 rfl rfl) q95 :);
         have q99 := (fun (q72 : ¬Tropic.Cmp q5 q15 q17 B) => have q74 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q19 10 B 29 rfl rfl) q72 :); have q97 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 29 10))) q74 (Tropic.Pack.spot (Nat.pow 29 18)) q96 :); (Tropic.Lin.finish q5 q19 false q17 true (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.spot_intro q5 q19 6 q17 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 18)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 29 10))) (Tropic.Pack.spot (Nat.pow 29 18)))) (Tropic.Lin.plus _ _ _ _ _ q73 _ q97) 0 (@Tropic.checked q5 q19 _ 29 rfl rfl) q68 :) :); have q100 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q99) q68 :);
         have q114 := (fun (q107 : ¬Tropic.Cmp q5 (Scale.v G) q2 q9) => have q112 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 0 q9 29 rfl rfl) _ _ (Tropic.spot_intro q5 q19 16 q2 29 rfl rfl) q107 q13 _ q111
         (@Tropic.checked q5 q19 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q27 q112) :) :); have q115 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q114) :); have q116 := (@Iff.mp _
         (¬Tropic.Cmp q5 (Scale.v G) q9 q18) (@Iff.refl _) q115 :); have q130 := (fun (q120 : Tropic.Cmp q5 q15 (Tropic.Step.cost q5 q2) q9) => have q124 := (Tropic.Mag.weak _ _ _ _ _ _ q101 _ _
         (Tropic.spot_intro q5 q19 0 q9 29 rfl rfl) q120 q123 (Tropic.Mag.twoMark q5 (hnatCast (Clock.q c))) :); have q126 := (Tropic.Mag.forceMark _ _ _ _ _ q101 _ (Tropic.Mag.plus _ _ _ _ q122 _ q124) q125 :);
         have q128 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q101 q126) _ q127 :); have q129 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 0 q9 29 rfl rfl) _ _
         (Tropic.spot_intro q5 q19 16 q2 29 rfl rfl) q108 q13 _ (Tropic.Mag.plus _ _ _ _ q121 _ q128) (@Tropic.checked q5 q19 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q129 :) :); have q131 := (Tropic.Mag.weak _ _ _ q15 _ _ q101 _ _
         (Tropic.spot_intro q5 q19 16 q2 29 rfl rfl) (Tropic.Step.cost_ub _ _ q130) q123 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q135 := (fun (q106 : Tropic.Promo q5 true q2 q18) => have q117 := (Tropic.Step.cmp_link _ q15 _ _
         (Tropic.Step.promo_cmp _ _ _ _ q106) (Tropic.Step.cmp_z _ _ _ _ q108) :); have q132 := (Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q5 q19 16 q2 29 rfl rfl) _ _ (Tropic.spot_intro q5 q19 17 q18 29 rfl rfl)
         (Tropic.Step.promo_cmp _ _ _ _ q106) (Tropic.Step.cmp_z _ _ _ _ q108) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q133 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q118 _ q119) _ (Tropic.Mag.plus _ _ _ _ q131 _ q132) :);
         have q134 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 17 q18 29 rfl rfl) _ _ (Tropic.spot_intro q5 q19 0 q9 29 rfl rfl) q116 q117 _ q133 (@Tropic.checked q5 q19 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q134 :) :);
         have q136 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q19 17 q18 29 rfl rfl) q135 :); have q143 := (fun (q104 : ¬Tropic.Promo q5 true q2 q8) => have q105 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
         (Tropic.spot_intro q5 q19 15 q8 29 rfl rfl) q104 :); have q137 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15))) q105 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 17))) q136 :);
         have q138 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q19 _ q2 _ (@Tropic.Lin.radd q5 q19 q18 _ (@Tropic.spot_intro q5 q19 17 q18 29 rfl rfl) q8 _ (Tropic.spot_intro q5 q19 15 q8 29 rfl rfl) q2 _
         (Tropic.spot_intro q5 q19 16 q2 29 rfl rfl) (@Tropic.Op.subRow q5 q2 q8))) _ q137 :); (Tropic.Lin.finish q5 q19 true q2 true (Tropic.Pack.spot (Nat.pow 29 16)) (Tropic.spot_intro q5 q19 16 q2 29 rfl rfl) (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 17)) (Tropic.Pack.spot (Nat.pow 29 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 29 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 17))))) q138 0 (@Tropic.checked q5 q19 _ 29 rfl rfl) q141 :) :); have q144 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q143) :);
         have q145 := (Tropic.Step.cmp_link _ q15 _ _ q144 (Tropic.Step.cmp_z _ _ _ _ q108) :); have q146 := (Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q5 q19 15 q8 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 14 _ 29 rfl rfl)
         (Tropic.Step.cost_lb q5 q8) q145 (Tropic.Mag.twoMark q5 q44) :); have q147 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q103 _ q146) _ (@Tropic.Mag.plus q5 q19 q44 _ (@Tropic.Mag.weak q5 q19 q44 q15 _ _ q101 q2 _
         (Tropic.spot_intro q5 q19 16 q2 29 rfl rfl) (Tropic.Step.cost_ub _ _ q130) q123 (Tropic.Mag.twoMark q5 q44)) _ (@Tropic.Mag.weak q5 q19 q44 q15 q2 _ (Tropic.spot_intro q5 q19 16 q2 29 rfl rfl) q8 _
         (Tropic.spot_intro q5 q19 15 q8 29 rfl rfl) q144 (Tropic.Step.cmp_z _ _ _ _ q108) (Tropic.Mag.twoMark q5 q44))) :); have q148 := (Tropic.Mag.forceMark _ _ _ _ _ q101 _ q147 (@Tropic.checked q5 q19 _ 29 rfl rfl) :);
         have q149 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 10 B 29 rfl rfl) _ _ (Tropic.spot_intro q5 q19 0 q9 29 rfl rfl) (Room.mod room) q100 q148 :); have q150 := (Tropic.Mag.plus _ _ _ _
         (@Tropic.Mag.ofUnit q5 q19 q44 _ (@Tropic.Mag.ofMul q5 q19 _ _ q65 q16 _ (Tropic.spot_intro q5 q19 8 q16 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 9 _ 29 rfl rfl) rfl (@Tropic.Step.cmp_link q5 q15 q6 _ q58 q12))) _
         (Tropic.Mag.times _ _ _ _ q149 2) :); have q154 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 0 q9 29 rfl rfl) _ _ (Tropic.spot_intro q5 q19 16 q2 29 rfl rfl) q108 q13 _ (@Tropic.Mag.plus q5 q19 q44 _
         (@Tropic.Mag.plus q5 q19 q44 _ (@Tropic.Mag.ofUnit q5 q19 q44 _ q43) _ q103) _ (@Tropic.Mag.plus q5 q19 q44 _ q146 _ (@Tropic.Mag.weak q5 q19 q44 q15 q2 _ (Tropic.spot_intro q5 q19 16 q2 29 rfl rfl) q8 _
         (Tropic.spot_intro q5 q19 15 q8 29 rfl rfl) q144 (Tropic.Step.cmp_z _ _ _ _ q108) (Tropic.Mag.twoMark q5 q44)))) (@Tropic.checked q5 q19 _ 29 rfl rfl) :); have q156 := (fun (q41 : Tropic.Promo q5 true q16 P) =>
         have q61 := (Tropic.Step.cmp_link _ q15 _ _ (Tropic.Step.promo_cmp _ _ _ _ q41) q60 :); have q63 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 11 P 29 rfl rfl) _ _
         (Tropic.spot_intro q5 q19 0 q9 29 rfl rfl) mod q61 q62 :); have q71 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q45 _ q46) _ (Tropic.Mag.plus _ _ _ _ q63 _ q70) :); have q151 := (Tropic.Mag.plus _ _ _ _
         (@Tropic.Mag.weak q5 q19 q44 q15 q6 _ (Tropic.spot_intro q5 q19 5 q6 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 9 _ 29 rfl rfl) q58 q12 (Tropic.Mag.twoMark q5 q44)) _ (@Tropic.Mag.plus q5 q19 q44 _ (@Tropic.Mag.times q5 q19 q44 _
         (@Tropic.Mag.weak q5 q19 q44 q15 q17 _ (Tropic.spot_intro q5 q19 6 q17 29 rfl rfl) B _ (Tropic.spot_intro q5 q19 10 B 29 rfl rfl) (Classical.byContradiction q99) q68 (Tropic.Mag.twoMark q5 q44)) 2) _
         (@Tropic.Mag.weak q5 q19 q44 q15 q16 _ (Tropic.spot_intro q5 q19 8 q16 29 rfl rfl) P _ (Tropic.spot_intro q5 q19 11 P 29 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q41) q60 (Tropic.Mag.twoMark q5 q44))) :);
         have q152 := (Tropic.Mag.plus _ _ _ _ q71 _ (Tropic.Mag.plus _ _ _ _ q150 _ q151) :); have q153 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 0 q9 29 rfl rfl) _ _ q42 q10 q13 _ q152
         (@Tropic.checked q5 q19 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q153 q154) :) :); have q157 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q19 11 P 29 rfl rfl) q156 :); have q163 := (fun
         (q160 : Tropic.Good q5 true true q16) => have q161 := (Tropic.Step.prod_sign q5 (q17 ^ 2 :) q16 (Scale.R.val (Scale.res G B ^ 2) * q16 :) rfl false true (Tropic.Step.pow_even q5 q17 (q17 ^ 2 :) 1 rfl) q160 :);
         (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q57) q161 :) :); have q165 := (fun (q39 : ¬Tropic.Promo q5 false q16 (P - q16)) => have q158 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q19 3
         (P - q16) 29 rfl rfl) q39 :); have q159 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))) q157 (Tropic.Pack.spot (Nat.pow 29 3)) q158 :); (Tropic.Lin.finish q5 q19 true q16 true (Tropic.Pack.spot
         (Nat.pow 29 8)) (Tropic.spot_intro q5 q19 8 q16 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 29 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q159) 0
         (@Tropic.checked q5 q19 _ 29 rfl rfl) q163 :) :); have q166 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q165) :); have q167 := (Tropic.Mag.ofUnit _ _ q22 _ (@Tropic.Mag.negUnit q5 q19 _
         (@Tropic.Mag.ofPow q5 q19 _ _ q42 q6 _ (Tropic.spot_intro q5 q19 5 q6 29 rfl rfl) 2 rfl (@Tropic.Step.cmp_z q5 q8 _ q9 q10))) :); have q168 := (Tropic.Mag.plus _ _ _ _ q167 _ (@Tropic.Mag.ofUnit q5 q19 q22 _ q69) :);
         have q169 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q19 q22 _ (@Tropic.Mag.ofUnit q5 q19 q22 _ (Tropic.Mag.negUnit _ _ _ q43)) _ (@Tropic.Mag.times q5 q19 q22 _ (@Tropic.Mag.strong q5 q19 q22 q8 q9 _
         (Tropic.spot_intro q5 q19 0 q9 29 rfl rfl) _ _ q42 q10 q13) 2)) _ q168 :); have q170 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q19 q22 _ (@Tropic.Mag.ofMul q5 q19 _ _ q65 q16 _
         (Tropic.spot_intro q5 q19 8 q16 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 9 _ 29 rfl rfl) rfl (@Tropic.Step.cmp_link q5 q15 q6 _ q58 q12))) _ (@Tropic.Mag.times q5 q19 q22 _ (@Tropic.Mag.weak q5 q19 q22 q2 B _
         (Tropic.spot_intro q5 q19 10 B 29 rfl rfl) q9 _ (Tropic.spot_intro q5 q19 0 q9 29 rfl rfl) (Room.mod room) q100 q77) 2) :); have q171 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q19 q22 q15 q6 _
         (Tropic.spot_intro q5 q19 5 q6 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 9 _ 29 rfl rfl) q58 q12 (Tropic.Mag.twoMark q5 q22)) _ (@Tropic.Mag.plus q5 q19 q22 _ (@Tropic.Mag.times q5 q19 q22 _ (@Tropic.Mag.weak q5 q19 q22 q15 q17 _
         (Tropic.spot_intro q5 q19 6 q17 29 rfl rfl) B _ (Tropic.spot_intro q5 q19 10 B 29 rfl rfl) (Classical.byContradiction q99) q68 (Tropic.Mag.twoMark q5 q22)) 2) _ (@Tropic.Mag.weak q5 q19 q22 q15 q16 _
         (Tropic.spot_intro q5 q19 8 q16 29 rfl rfl) _ _ (Tropic.spot_intro q5 q19 3 (P - q16) 29 rfl rfl) q166 q60 (Tropic.Mag.twoMark q5 q22))) :); have q172 := (Tropic.Mag.plus _ _ _ _ q169 _ (Tropic.Mag.plus _ _ _ _ q170 _ q171) :);
         have q173 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 3 (P - q16) 29 rfl rfl) _ _ (Tropic.spot_intro q5 q19 0 q9 29 rfl rfl) q38 (Tropic.Step.cmp_link _ q15 _ _ q166 q60) _ q172
         (@Tropic.checked q5 q19 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q27 q173) :)
       exact Classical.byContradiction q175)
    have l := pair_lip F H (r.cold w)
    rw [←(r.axis _).norm_eq] at l
    unfold fee width
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Rig.warm r w
     let q3 := -(-pair F q2 - pair F (Rig.cold r w))
     let q4 := -(-pair H q2 - pair H (Rig.cold r w))
     let q5 : (Hy ℝ) := hnatCast (Clock.q c)
     have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
     let q9 := Tropic.Step.one q8
     let q11 : (Hy ℝ) := hnatCast (Clock.S c)
     let q12 := Scale.R.val (Scale.res G q11)
     let q13 := Scale.R.val (d F H) ^ 2
     have q15 := fun (q10 : Tropic.Cmp q8 q12 q9 q13) => Iff.mp (@Iff.refl _) e (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q10)
     have q16 := @Iff.mp _ (¬Tropic.Cmp q8 q11 (Scale.v G) q9) (@Iff.refl _) (@And.left _ _ (@Clock.S_trigger G c))
     let q17 := Tropic.Step.two q8
     let q18 := Scale.R.val (Scale.res G q5)
     let q19 := q5 - q18
     let q20 := Tropic.Step.cost q8 q18
     let q21 := Scale.R.val q3 - Scale.R.val q4
     let q22 := Scale.R.val (Arena.Pt.d (finePt F) (finePt H))
     let q23 := Scale.R.val (Arena.Pt.norm (finePt q2))
     let q24 := Scale.R.val (d F H) * Scale.R.val (Flag.norm q2)
     let q25 := |Scale.R.val (pair F q2 - pair H q2)|
     let q26 := Tropic.Op.sub q8 q25 q24
     let q27 := Tropic.Op.sub q8 q25 (Scale.R.val (pair F q2) - Scale.R.val (pair H q2))
     let q28 := |Scale.R.val (pair F (Rig.cold r w) - pair H (Rig.cold r w))|
     let q29 := Tropic.Op.sub q8 q28 (Scale.R.val (pair F (Rig.cold r w)) - Scale.R.val (pair H (Rig.cold r w)))
     let q30 := Tropic.Op.sub q8 q28 q24
     let q31 := q11 - q12
     let q32 : (Tropic.Basis q8) := { base := 47, env := Tropic.fork q8 19 (Tropic.fork q8 9 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q19) fun h => q9) (Tropic.fork q8 2 (fun h => q20) (Tropic.fork q8 3 (fun h => q18)
                                        fun h => Scale.v G))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => Tropic.Step.cost q8 (Scale.v G)) fun h => q5) (Tropic.fork q8 7 (fun h => Tropic.Step.cost q8 q5) (Tropic.fork q8 8 (fun h => q13)
                                        fun h => q21)))) (Tropic.fork q8 14 (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q22) fun h => q23) (Tropic.fork q8 12 (fun h => q24) (Tropic.fork q8 13 (fun h => q25) fun h => q11)))
                                        (Tropic.fork q8 16 (Tropic.fork q8 15 (fun h => Tropic.Step.cost q8 q12) fun h => q12) (Tropic.fork q8 17 (fun h => q26) (Tropic.fork q8 18 (fun h => Tropic.Op.neg q8 (Scale.R.val
                                        (pair F q2) - Scale.R.val (pair H q2))) fun h => Scale.R.val (pair F q2) - Scale.R.val (pair H q2)))))) (Tropic.fork q8 29 (Tropic.fork q8 24 (Tropic.fork q8 21 (Tropic.fork q8 20 (fun h =>
       Tropic.Step.zero q8) fun h => q27) (Tropic.fork q8 22 (fun h => Tropic.Op.sub q8 q25 (Tropic.Op.neg q8 (Scale.R.val (pair F q2) - Scale.R.val (pair H q2)))) (Tropic.fork q8 23 (fun h => q29) fun h => Tropic.Op.neg q8 (Scale.R.val
       (pair F (Rig.cold r w)) - Scale.R.val (pair H (Rig.cold r w)))))) (Tropic.fork q8 26 (Tropic.fork q8 25 (fun h => Scale.R.val (pair F (Rig.cold r w)) - Scale.R.val (pair H (Rig.cold r w))) fun h => q28) (Tropic.fork q8 27 (fun h =>
       Tropic.Op.sub q8 q28 (Tropic.Op.neg q8 (Scale.R.val (pair F (Rig.cold r w)) - Scale.R.val (pair H (Rig.cold r w))))) (Tropic.fork q8 28 (fun h => q30) fun h => -Scale.R.val (pair F q2))))) (Tropic.fork q8 34 (Tropic.fork q8 31
       (Tropic.fork q8 30 (fun h => Scale.R.val (pair F q2)) fun h => Scale.R.val (-pair F q2) - Scale.R.val (pair F (Rig.cold r w))) (Tropic.fork q8 32 (fun h => Scale.R.val (pair F (Rig.cold r w))) (Tropic.fork q8 33 (fun h =>
       -Scale.R.val (-pair F q2 - pair F (Rig.cold r w))) fun h => -Scale.R.val (pair H q2)))) (Tropic.fork q8 37 (Tropic.fork q8 35 (fun h => Scale.R.val (pair H q2)) (Tropic.fork q8 36 (fun h => Scale.R.val (-pair H q2) - Scale.R.val
       (pair H (Rig.cold r w))) fun h => Scale.R.val (pair H (Rig.cold r w)))) (Tropic.fork q8 38 (fun h => -Scale.R.val (-pair H q2 - pair H (Rig.cold r w))) (Tropic.fork q8 39 (fun h => q31) fun h => Tropic.Step.cost q8 q11))))) }
     have q33 := Tropic.spot_intro q8 q32 4 (Scale.v G) 47 rfl rfl
     have q34 := Tropic.spot_intro q8 q32 5 (Tropic.Step.cost q8 (Scale.v G)) 47 rfl rfl
     have q35 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 q5 (Scale.v G))
     have q36 := Tropic.Mag.weak _ _ _ q17 _ _ q33 _ _ q34 (Tropic.Step.cost_lb q8 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q16) q35
     have q37 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 _ _ _ _ (@Tropic.spot_intro q8 _ 5 _ 47 rfl rfl) (@Tropic.Mag.rightMark q8 _ q5 _ (@Tropic.Mag.rootMark q8 _))) _ q36
     have q38 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ (@Tropic.spot_intro q8 _ 1 q9 47 rfl rfl))) _ q37
     have q39 := @Iff.mp _ (¬Tropic.Cmp q8 q5 (Scale.v G) q9) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
     have q40 := Tropic.checked q8 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 1)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 4))))))) 47 rfl rfl
     have q41 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q32 1 q9 47 rfl rfl) _ _ q33 q39 (Tropic.Step.cmp_z _ _ _ _ q15) _ q38 q40
     have q42 := Tropic.spot_intro q8 q32 7 (Tropic.Step.cost q8 q5) 47 rfl rfl
     have q43 := @Iff.mp _ (¬Tropic.Cmp q8 q17 q5 q9) (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))
     have q44 := Tropic.Mag.weak _ _ _ q17 _ _ (Tropic.spot_intro q8 q32 6 q5 47 rfl rfl) _ _ q42 (Tropic.Step.cost_lb q8 q5) (Tropic.Step.cmp_z _ _ _ _ q43) q35
     have q45 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 q32 _ q5 _ (@Tropic.spot_intro q8 q32 7 _ 47 rfl rfl) (@Tropic.Mag.leftMark q8 _ q5 _ (@Tropic.Mag.rootMark q8 _))) _ q44
     have q46 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q32 _ _ (@Tropic.Mag.ofOne q8 q32 _ (Tropic.spot_intro q8 q32 1 q9 47 rfl rfl))) _ q45
     have q49 := fun (q6 : ¬Tropic.Cmp q8 (Scale.v G) q5 q9) => have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q32 1 q9 47 rfl rfl) _ _ (Tropic.spot_intro q8 q32 6 q5 47 rfl rfl) q6 (Tropic.Step.cmp_z _ _ _ _ q15) _ q46
       (@Tropic.checked q8 q32 _ 47 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q41 q47) :)
     have q50 := Tropic.Op.impApp _ _ (@Scale.res_approx G q5) (Classical.byContradiction q49)
     have q51 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q9 q19) (@Iff.refl _) q50
     have q53 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzNeg q8 q32 _ (@Tropic.Lin.radd q8 q32 q19 _ (@Tropic.spot_intro q8 q32 0 q19 47 rfl rfl) q18 _ (Tropic.spot_intro q8 q32 3 q18 47 rfl rfl) q5 _
       (Tropic.spot_intro q8 q32 6 q5 47 rfl rfl) (@Tropic.Op.subRow q8 q5 q18)))
     have q56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q32 _ _ (@Tropic.spot_intro q8 q32 18 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q8 q32 19 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q8 q32 20 _ 47 rfl rfl) (@Tropic.Op.negRow q8 _)) _
       (@Tropic.Lin.rzNeg q8 q32 _ (@Tropic.Lin.radd q8 q32 q27 _ (@Tropic.spot_intro q8 q32 21 q27 47 rfl rfl) _ _ (@Tropic.spot_intro q8 q32 19 _ 47 rfl rfl) q25 _ (@Tropic.spot_intro q8 q32 13 q25 47 rfl rfl)
       (@Tropic.Op.subRow q8 q25 _)))
     have q57 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q32 _ (@Tropic.Lin.radd q8 q32 _ _ (@Tropic.spot_intro q8 q32 22 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q8 q32 18 _ 47 rfl rfl) q25 _
       (@Tropic.spot_intro q8 q32 13 q25 47 rfl rfl) (@Tropic.Op.subRow q8 q25 _))) _ (@Tropic.Lin.rzTimes q8 q32 _ (@Tropic.Lin.radd q8 q32 q26 _ (Tropic.spot_intro q8 q32 17 q26 47 rfl rfl) q24 _
       (@Tropic.spot_intro q8 q32 12 q24 47 rfl rfl) q25 _ (@Tropic.spot_intro q8 q32 13 q25 47 rfl rfl) (@Tropic.Op.subRow q8 q25 q24)) 2)
     have q58 := Tropic.Lin.ofZero _ _ true q26 _ (Tropic.Lin.rzPlus _ _ _ q56 _ q57)
     have q59 := Tropic.spot_intro q8 q32 20 (Tropic.Step.zero q8) 47 rfl rfl
     have q60 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q8))
     have q61 := Tropic.Lin.plus _ _ _ _ _ q58 (Tropic.Pack.spot (Nat.pow 47 20)) (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q59 q60)
     have q62 := Tropic.Lin.ofGood _ _ true q26 false _ _ (Tropic.spot_intro q8 q32 21 q27 47 rfl rfl) (@Tropic.Op.maxX q8 _ _)
     have q65 := Tropic.Lin.ofGood _ _ true q26 false _ _ (@Tropic.spot_intro q8 q32 22 _ 47 rfl rfl) (@Tropic.Op.maxY q8 _ _)
     have q70 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q32 28 q30 47 rfl rfl) _ _ (Tropic.spot_intro q8 q32 12 q24 47 rfl rfl) _ _ (Tropic.spot_intro q8 q32 26 q28 47 rfl rfl) (Tropic.Op.subRow q8 q28 q24)
     have q71 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q32 _ (@Tropic.Lin.radd q8 q32 q26 _ (Tropic.spot_intro q8 q32 17 q26 47 rfl rfl) q24 _ (Tropic.spot_intro q8 q32 12 q24 47 rfl rfl) q25 _
       (@Tropic.spot_intro q8 q32 13 q25 47 rfl rfl) (@Tropic.Op.subRow q8 q25 q24))) _ q70
     have q82 := Tropic.Lin.ofZero _ _ false q25 _ (@Tropic.Lin.rzNeg q8 q32 _ (@Tropic.Lin.radd q8 q32 q26 _ (Tropic.spot_intro q8 q32 17 q26 47 rfl rfl) q24 _ (Tropic.spot_intro q8 q32 12 q24 47 rfl rfl) q25 _
       (Tropic.spot_intro q8 q32 13 q25 47 rfl rfl) (@Tropic.Op.subRow q8 q25 q24)))
     have q93 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q32 1 q9 47 rfl rfl)
     have q94 := Tropic.Mag.ofUnit _ _ q17 _ (Tropic.Mag.negUnit _ _ _ q93)
     have q97 := fun (q95 : Tropic.Good q8 false false q20) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q95)
     have q106 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q8 q32 1 q9 47 rfl rfl) _ _ (Tropic.spot_intro q8 q32 6 q5 47 rfl rfl) q43 (Tropic.Step.cmp_z _ _ _ _ q15)
     have q108 := Tropic.checked q8 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 6))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 6)))))) 47 rfl rfl
     have q110 := fun (q104 : Tropic.Promo q8 true q5 q19) => have q105 := (Tropic.Step.cmp_link _ q17 _ _ (Tropic.Step.promo_cmp _ _ _ _ q104) (Tropic.Step.cmp_z _ _ _ _ q43) :); have q107 := (Tropic.Mag.weak _ _ _ q17 _ _
       (Tropic.spot_intro q8 q32 6 q5 47 rfl rfl) _ _ (Tropic.spot_intro q8 q32 0 q19 47 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q104) (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Mag.twoMark q8 (Scale.v G)) :);
       have q109 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q32 0 q19 47 rfl rfl) _ _ (Tropic.spot_intro q8 q32 1 q9 47 rfl rfl) q51 q105 _ (Tropic.Mag.plus _ _ _ _ q106 _ q107) q108 :); (Tropic.Mag.finish _ _ q109 :)
     have q111 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q32 0 q19 47 rfl rfl) q110
     have q116 := fun (q114 : Tropic.Good q8 true true q5) => have q115 := (Tropic.Step.sign_zero q8 q5 (trop_hnatCast (Clock.q c)) q114 :); (Tropic.Step.cmp_z _ _ _ _ q43 q115 :)
     have q118 := fun (q102 : ¬Tropic.Promo q8 true q5 q18) => have q103 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q32 3 q18 47 rfl rfl) q102 :); have q112 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 47 3))) q103 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0))) q111 :); have q113 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q32 _ q5 _ (@Tropic.Lin.radd q8 q32 q19 _
       (@Tropic.spot_intro q8 q32 0 q19 47 rfl rfl) q18 _ (Tropic.spot_intro q8 q32 3 q18 47 rfl rfl) q5 _ (Tropic.spot_intro q8 q32 6 q5 47 rfl rfl) (@Tropic.Op.subRow q8 q5 q18))) _ q112 :);
       (Tropic.Lin.finish q8 q32 true q5 true (Tropic.Pack.spot (Nat.pow 47 6)) (Tropic.spot_intro q8 q32 6 q5 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 0)) (Tropic.Pack.spot
          (Nat.pow 47 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0))))) q113 0
          (@Tropic.checked q8 q32 _ 47 rfl rfl) q116 :)
     have q119 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q118)
     have q120 := Tropic.Step.cmp_link _ q17 _ _ q119 (Tropic.Step.cmp_z _ _ _ _ q43)
     have q121 := Tropic.Mag.weak _ _ _ q17 _ _ (Tropic.spot_intro q8 q32 3 q18 47 rfl rfl) _ _ (Tropic.spot_intro q8 q32 2 q20 47 rfl rfl) (Tropic.Step.cost_lb q8 q18) q120 (Tropic.Mag.rootMark q8 q17)
     have q122 := Tropic.Mag.weak _ _ _ q17 _ _ (Tropic.spot_intro q8 q32 6 q5 47 rfl rfl) _ _ (Tropic.spot_intro q8 q32 3 q18 47 rfl rfl) q119 (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Mag.rootMark q8 q17)
     have q125 := fun (q92 : Tropic.Cmp q8 q17 q20 q9) => have q98 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q32 2 q20 47 rfl rfl) _ _ (Tropic.spot_intro q8 q32 1 q9 47 rfl rfl) q92 q97 (Tropic.Mag.rootMark q8 q17) :);
       have q99 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q32 2 q20 47 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q94 _ q98) (@Tropic.checked q8 q32 _ 47 rfl rfl) :); have q100 := (Tropic.Mag.marked _ _ _ _ _
       (Tropic.spot_intro q8 q32 2 q20 47 rfl rfl) q99 :); have q101 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q17 _ q93) _ q100 :); have q123 := (Tropic.Mag.plus _ _ _ _ q101 _ (Tropic.Mag.plus _ _ _ _ q121 _ q122) :);
       have q124 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q32 1 q9 47 rfl rfl) _ _ (Tropic.spot_intro q8 q32 6 q5 47 rfl rfl) q43 (Tropic.Step.cmp_z _ _ _ _ q15) _ q123 (@Tropic.checked q8 q32 _ 47 rfl rfl) :);
       (Tropic.Mag.finish _ _ q124 :)
     let q126 := Tropic.Mag.join q8 q12 q5
     have q127 := Tropic.Mag.weak _ _ _ q17 _ _ (Tropic.spot_intro q8 q32 2 q20 47 rfl rfl) _ _ (Tropic.spot_intro q8 q32 3 q18 47 rfl rfl) (Tropic.Step.cost_ub _ _ q125) q97 (Tropic.Mag.twoMark q8 q126)
     have q128 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q8 q126)
     have q129 := Tropic.Mag.plus _ _ _ _ q127 _ (Tropic.Mag.marked _ _ _ _ _ q42 q128)
     have q139 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q8 q126)
     have q140 := @Iff.mp _ (Tropic.Cmp q8 q12 q23 q9) (@RTrop.grow G (Scale.res G q11) (Flag.norm q2) 1) mw
     have q150 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q32 15 _ 47 rfl rfl) q139
     have q151 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q126 _ q93) _ q150
     have q156 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 q32 _ _ _ q34 (@Tropic.Mag.rightMark q8 _ q11 _ (@Tropic.Mag.rootMark q8 _))) _ (@Tropic.Mag.weak q8 q32 _ q17 _ _ q33 _ _ q34 (Tropic.Step.cost_lb q8 (Scale.v G))
       (Tropic.Step.cmp_z _ _ _ _ q16) (@Tropic.Mag.twoMark q8 _))
     have q157 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q32 _ _ q93) _ q156
     have q158 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q32 1 q9 47 rfl rfl) _ _ q33 q16 (Tropic.Step.cmp_z _ _ _ _ q15) _ q157 q40
     have q159 := Tropic.spot_intro q8 q32 40 (Tropic.Step.cost q8 q11) 47 rfl rfl
     have q160 := @Iff.mp _ (¬Tropic.Cmp q8 q5 q11 q9) (@Iff.refl _) (@And.right _ _ (@Clock.S_trigger G c))
     have q161 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 q11 (Scale.v G))
     have q162 := Tropic.Mag.weak _ _ _ q17 _ _ (Tropic.spot_intro q8 q32 14 q11 47 rfl rfl) _ _ q159 (Tropic.Step.cost_lb q8 q11) (Tropic.Step.cmp_z _ _ _ _ q160) q161
     have q163 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 q32 _ q11 _ (@Tropic.spot_intro q8 q32 40 _ 47 rfl rfl) (@Tropic.Mag.leftMark q8 _ q11 _ (@Tropic.Mag.rootMark q8 _))) _ q162
     have q164 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q32 _ _ q93) _ q163
     have q167 := fun (q155 : ¬Tropic.Cmp q8 (Scale.v G) q11 q9) => have q165 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q32 1 q9 47 rfl rfl) _ _ (Tropic.spot_intro q8 q32 14 q11 47 rfl rfl) q155
       (Tropic.Step.cmp_z _ _ _ _ q15) _ q164 (@Tropic.checked q8 q32 _ 47 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q158 q165) :)
     have q168 := Tropic.Op.impApp _ _ (@Scale.res_approx G q11) (Classical.byContradiction q167)
     have q169 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q9 q31) (@Iff.refl _) q168
     have q172 := fun (q154 : Tropic.Promo q8 true q11 q31) => have q170 := (Tropic.Step.cmp_link _ q17 _ _ (Tropic.Step.promo_cmp _ _ _ _ q154) (Tropic.Step.cmp_z _ _ _ _ q160) :); have q171 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q8 q32 39 q31 47 rfl rfl) _ _ (Tropic.spot_intro q8 q32 1 q9 47 rfl rfl) q169 q170 _ (@Tropic.Mag.plus q8 q32 _ _ (@Tropic.Mag.strong q8 q32 _ q5 q9 _ (Tropic.spot_intro q8 q32 1 q9 47 rfl rfl) q11 _
       (Tropic.spot_intro q8 q32 14 q11 47 rfl rfl) q160 (Tropic.Step.cmp_z _ _ _ _ q15)) _ (@Tropic.Mag.weak q8 q32 _ q17 q11 _ (Tropic.spot_intro q8 q32 14 q11 47 rfl rfl) q31 _ (Tropic.spot_intro q8 q32 39 q31 47 rfl rfl)
       (Tropic.Step.promo_cmp _ _ _ _ q154) (Tropic.Step.cmp_z _ _ _ _ q160) (Tropic.Mag.twoMark q8 (Scale.v G)))) (@Tropic.checked q8 q32 _ 47 rfl rfl) :); (Tropic.Mag.finish _ _ q171 :)
     have q173 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q32 39 q31 47 rfl rfl) q172
     have q178 := fun (q176 : Tropic.Good q8 true true q11) => have q177 := (Tropic.Step.sign_zero q8 q11 (trop_hnatCast (Clock.S c)) q176 :); (Tropic.Step.cmp_z _ _ _ _ q160 q177 :)
     have q180 := fun (q152 : ¬Tropic.Promo q8 true q11 q12) => have q153 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q32 16 q12 47 rfl rfl) q152 :); have q174 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 47 16))) q153 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 39))) q173 :); have q175 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q32 _ q11 _ (@Tropic.Lin.radd q8 q32 q31 _
       (@Tropic.spot_intro q8 q32 39 q31 47 rfl rfl) q12 _ (Tropic.spot_intro q8 q32 16 q12 47 rfl rfl) q11 _ (Tropic.spot_intro q8 q32 14 q11 47 rfl rfl) (@Tropic.Op.subRow q8 q11 q12))) _ q174 :);
       (Tropic.Lin.finish q8 q32 true q11 true (Tropic.Pack.spot (Nat.pow 47 14)) (Tropic.spot_intro q8 q32 14 q11 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 39)) (Tropic.Pack.spot
          (Nat.pow 47 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 39))))) q175 0
          (@Tropic.checked q8 q32 _ 47 rfl rfl) q178 :)
     have q181 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q180)
     have q182 := Tropic.Step.cmp_link _ q17 _ _ q181 (Tropic.Step.cmp_z _ _ _ _ q160)
     have q183 := Tropic.Mag.weak _ _ _ q17 _ _ (Tropic.spot_intro q8 q32 16 q12 47 rfl rfl) _ _ (@Tropic.spot_intro q8 q32 15 _ 47 rfl rfl) (Tropic.Step.cost_lb q8 q12) q182 (Tropic.Mag.twoMark q8 q126)
     have q184 := Tropic.Mag.weak _ _ _ q17 _ _ (Tropic.spot_intro q8 q32 14 q11 47 rfl rfl) _ _ (Tropic.spot_intro q8 q32 16 q12 47 rfl rfl) q181 (Tropic.Step.cmp_z _ _ _ _ q160) (Tropic.Mag.twoMark q8 q126)
     have q185 := Tropic.Mag.plus _ _ _ _ q151 _ (Tropic.Mag.plus _ _ _ _ q183 _ q184)
     have q186 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q32 1 q9 47 rfl rfl) _ _ (Tropic.spot_intro q8 q32 14 q11 47 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Clock.S_trigger G c)))
       (Tropic.Step.cmp_z _ _ _ _ q15) _ q185 (@Tropic.checked q8 q32 _ 47 rfl rfl)
     have q221 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q32 _ (@Tropic.Lin.radd q8 q32 _ _ (@Tropic.spot_intro q8 q32 31 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q8 q32 32 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q8 q32 29 _ 47 rfl rfl)
       (@Tropic.Op.subRow q8 _ _))) _ (@Tropic.Lin.radd q8 q32 _ _ (@Tropic.spot_intro q8 q32 33 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q8 q32 31 _ 47 rfl rfl) _ _ q59 (@Tropic.Op.negRow q8 _))
     have q222 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q32 _ (@Tropic.Lin.radd q8 q32 _ _ (@Tropic.spot_intro q8 q32 29 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q8 q32 30 _ 47 rfl rfl) _ _ q59 (@Tropic.Op.negRow q8 _))) _ q221
     have q223 := Tropic.spot_intro q8 q32 34 (-Scale.R.val (pair H q2)) 47 rfl rfl
     have q224 := Tropic.spot_intro q8 q32 35 (Scale.R.val (pair H q2)) 47 rfl rfl
     have q225 := Tropic.Lin.radd _ _ _ _ q223 _ _ q224 _ _ q59 (Tropic.Op.negRow q8 (Scale.R.val (pair H q2)))
     have q226 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q32 _ _ (@Tropic.spot_intro q8 q32 36 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q8 q32 37 _ 47 rfl rfl) _ _ q223 (@Tropic.Op.subRow q8 _ _)) _ (@Tropic.Lin.rzNeg q8 q32 _
       (@Tropic.Lin.radd q8 q32 _ _ (@Tropic.spot_intro q8 q32 38 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q8 q32 36 _ 47 rfl rfl) _ _ q59 (@Tropic.Op.negRow q8 _)))
     have q227 := Tropic.Lin.rzPlus _ _ _ q222 _ (Tropic.Lin.rzPlus _ _ _ q225 _ q226)
     have q228 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q32 _ (@Tropic.Lin.radd q8 q32 _ _ (@Tropic.spot_intro q8 q32 19 _ 47 rfl rfl) _ _ q224 _ _ (@Tropic.spot_intro q8 q32 30 _ 47 rfl rfl) (@Tropic.Op.subRow q8 _ _))) _
       (@Tropic.Lin.radd q8 q32 q27 _ (Tropic.spot_intro q8 q32 21 q27 47 rfl rfl) _ _ (@Tropic.spot_intro q8 q32 19 _ 47 rfl rfl) q25 _ (Tropic.spot_intro q8 q32 13 q25 47 rfl rfl) (@Tropic.Op.subRow q8 q25 _))
     have q229 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q32 q21 _ (Tropic.spot_intro q8 q32 9 q21 47 rfl rfl) _ _ (@Tropic.spot_intro q8 q32 38 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q8 q32 33 _ 47 rfl rfl)
       (@Tropic.Op.subRow q8 _ _)) _ q228
     have q230 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q32 _ (@Tropic.Lin.radd q8 q32 q26 _ (Tropic.spot_intro q8 q32 17 q26 47 rfl rfl) q24 _ (Tropic.spot_intro q8 q32 12 q24 47 rfl rfl) q25 _
       (Tropic.spot_intro q8 q32 13 q25 47 rfl rfl) (@Tropic.Op.subRow q8 q25 q24))) _ (@Tropic.Lin.rzNeg q8 q32 _ (@Tropic.Lin.radd q8 q32 _ _ (@Tropic.spot_intro q8 q32 25 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q8 q32 37 _ 47 rfl rfl) _ _
       (@Tropic.spot_intro q8 q32 32 _ 47 rfl rfl) (@Tropic.Op.subRow q8 _ _)))
     have q231 := Tropic.Lin.rzPlus _ _ _ q230 _ (@Tropic.Lin.rzPlus q8 q32 _ (@Tropic.Lin.radd q8 q32 q29 _ (@Tropic.spot_intro q8 q32 23 q29 47 rfl rfl) _ _ (@Tropic.spot_intro q8 q32 25 _ 47 rfl rfl) q28 _
       (Tropic.spot_intro q8 q32 26 q28 47 rfl rfl) (@Tropic.Op.subRow q8 q28 _)) _ (@Tropic.Lin.rzNeg q8 q32 _ q70))
     have q232 := Tropic.Lin.rzPlus _ _ _ q227 _ (Tropic.Lin.rzPlus _ _ _ q229 _ q231)
     have q238 := @Iff.mp (Scale.R.val |pair F q2 - pair H q2| ≤ Scale.R.val (d F H * Flag.norm q2)) (Tropic.Good q8 true true q26) (Tropic.Op.leSub q8 q25 q24) (@Iff.mp _ _ (@RTrop.le G _ _) (@pair_lip G kx C X F H q2))
     have q239 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q8 q32 17 q26 47 rfl rfl) q238
     have q240 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 17))) q239 2
     have q241 := Tropic.Lin.ofGood _ _ true q27 false _ _ (@Tropic.spot_intro q8 q32 22 _ 47 rfl rfl) (@Tropic.Op.maxY q8 _ _)
     have q243 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q32 _ q27 _ (Tropic.Lin.rzPlus _ _ _ q56 _ q57)) (Tropic.Pack.spot (Nat.pow 47 20)) (Tropic.Lin.ofGood _ _ _ q27 _ _ _ q59 q60)
     have q252 := Tropic.Mag.ofUnit _ _ q126 _ (Tropic.Mag.negUnit _ _ _ q93)
     have q338 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q8 q32 _ (@Tropic.Lin.radd q8 q32 q26 _ (Tropic.spot_intro q8 q32 17 q26 47 rfl rfl) q24 _ (Tropic.spot_intro q8 q32 12 q24 47 rfl rfl) q25 _
       (Tropic.spot_intro q8 q32 13 q25 47 rfl rfl) (@Tropic.Op.subRow q8 q25 q24))) 2
     have q339 := Tropic.Lin.rzPlus _ _ _ q338 _ (@Tropic.Lin.radd q8 q32 _ _ (@Tropic.spot_intro q8 q32 24 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q8 q32 25 _ 47 rfl rfl) _ _ q59 (@Tropic.Op.negRow q8 _))
     have q340 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q32 _ (@Tropic.Lin.radd q8 q32 _ _ (@Tropic.spot_intro q8 q32 27 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q8 q32 24 _ 47 rfl rfl) q28 _
       (Tropic.spot_intro q8 q32 26 q28 47 rfl rfl) (@Tropic.Op.subRow q8 q28 _))) _ (@Tropic.Lin.rzTimes q8 q32 _ q70 2)
     have q341 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q32 _ (@Tropic.Lin.radd q8 q32 q29 _ (Tropic.spot_intro q8 q32 23 q29 47 rfl rfl) _ _ (@Tropic.spot_intro q8 q32 25 _ 47 rfl rfl) q28 _
       (Tropic.spot_intro q8 q32 26 q28 47 rfl rfl) (@Tropic.Op.subRow q8 q28 _))) _ q340
     have q342 := Tropic.Lin.ofZero _ _ true q29 _ (Tropic.Lin.rzPlus _ _ _ q339 _ q341)
     have q352 := @Iff.mp (Scale.R.val |pair F (Rig.cold r w) - pair H (Rig.cold r w)| ≤ Scale.R.val (d F H * Flag.norm q2)) (Tropic.Good q8 true true q30) (Tropic.Op.leSub q8 q28 q24) (@Iff.mp _ _ (@RTrop.le G _ _) l)
     have q353 := Tropic.Lin.ofGood _ _ _ q29 _ _ _ (Tropic.spot_intro q8 q32 28 q30 47 rfl rfl) q352
     have q354 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 28))) q353 2
     have q355 := Tropic.Lin.ofGood _ _ true q29 false _ _ (@Tropic.spot_intro q8 q32 27 _ 47 rfl rfl) (@Tropic.Op.maxY q8 _ _)
     have q356 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 27)) q355 _ q354
     have q403 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q32 _ (@Tropic.Lin.radd q8 q32 q29 _ (Tropic.spot_intro q8 q32 23 q29 47 rfl rfl) _ _ (@Tropic.spot_intro q8 q32 25 _ 47 rfl rfl) q28 _
       (Tropic.spot_intro q8 q32 26 q28 47 rfl rfl) (@Tropic.Op.subRow q8 q28 _))) _ (@Tropic.Lin.rzNeg q8 q32 _ (@Tropic.Lin.radd q8 q32 _ _ (@Tropic.spot_intro q8 q32 27 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q8 q32 24 _ 47 rfl rfl) q28 _
       (Tropic.spot_intro q8 q32 26 q28 47 rfl rfl) (@Tropic.Op.subRow q8 q28 _)))
     have q404 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q32 _ _ (@Tropic.spot_intro q8 q32 24 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q8 q32 25 _ 47 rfl rfl) _ _ q59 (@Tropic.Op.negRow q8 _)) _ q403
     have q405 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q28 _ q404) (Tropic.Pack.spot (Nat.pow 47 20)) (Tropic.Lin.ofGood _ _ _ q28 _ _ _ q59 q60)
     have q406 := Tropic.Lin.ofGood _ _ true q28 false _ _ (Tropic.spot_intro q8 q32 23 q29 47 rfl rfl) (@Tropic.Op.maxX q8 _ _)
     have q407 := Tropic.Lin.ofGood _ _ true q28 false _ _ (@Tropic.spot_intro q8 q32 27 _ 47 rfl rfl) (@Tropic.Op.maxY q8 _ _)
     have q408 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 23)) q406 (Tropic.Pack.spot (Nat.pow 47 27)) q407
     have q410 := fun (q402 : ¬Tropic.Good q8 true false q28) => Tropic.Lin.finish q8 q32 true q28 false (Tropic.Pack.spot (Nat.pow 47 26)) (Tropic.spot_intro q8 q32 26 q28 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 24)) (Tropic.Pack.spot (Nat.pow 47 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 20)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 47 23)) (Tropic.Pack.spot (Nat.pow 47 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 26))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 27)) (Tropic.Pack.spot
       (Nat.pow 47 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 26))))))) (Tropic.Pack.spot (Nat.pow 47 20))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 23)) (Tropic.Pack.spot (Nat.pow 47 27))))
       (Tropic.Lin.plus _ _ _ _ _ q405 _ q408) 1 (@Tropic.checked q8 q32 _ 47 rfl rfl) q402
     have q412 := fun (q401 : Tropic.Promo q8 false q30 q28) => Tropic.Step.promo_sign _ _ _ _ q401 (Classical.byContradiction q410)
     have q413 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q32 26 q28 47 rfl rfl) q412
     have q449 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q118)
     have q453 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q93)
     have q454 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q8 q32 2 q20 47 rfl rfl)
     have q456 := Tropic.checked q8 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 47 1))) (Tropic.Pack.spot (Nat.pow 47 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3))))))) 47 rfl rfl
     have q458 := fun (q1 : ¬AlmostEq (Clock.d c) q3 q4) => have q86 := (fun (q85 : ¬Grow (Clock.d c) 1 (q3 - q4)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q85) :); have q87 := (@Iff.mp _ (Tropic.Cmp q8 q18 q9 q21) (@RTrop.grow G _ _ _)
       (Classical.byContradiction q86) :); have q88 := (Tropic.Step.cmp_link _ _ _ _ q87 (Tropic.Step.cmp_z _ _ _ _ q15) :); have q445 := (fun (q54 : Tropic.Cmp q8 q17 q18 q5) => have q130 := (Tropic.Mag.plus _ _ _ _ q129 _
       (@Tropic.Mag.plus q8 q32 q126 _ (@Tropic.Mag.weak q8 q32 q126 q17 q5 _ (Tropic.spot_intro q8 q32 6 q5 47 rfl rfl) _ _ q42 (Tropic.Step.cost_lb q8 q5) (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Mag.twoMark q8 q126)) _
       (@Tropic.Mag.weak q8 q32 q126 q17 q18 _ (Tropic.spot_intro q8 q32 3 q18 47 rfl rfl) q5 _ (Tropic.spot_intro q8 q32 6 q5 47 rfl rfl) q54 q120 (Tropic.Mag.twoMark q8 q126))) :); have q131 := (Tropic.Mag.forceMark _ _ _ _ _
       (Tropic.spot_intro q8 q32 2 q20 47 rfl rfl) _ q130 (@Tropic.checked q8 q32 _ 47 rfl rfl) :); have q132 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q32 1 q9 47 rfl rfl) _ _ (Tropic.spot_intro q8 q32 9 q21 47 rfl rfl) q87
       (Tropic.Step.cmp_z _ _ _ _ q15) q131 :); have q219 := (fun (q73 : Tropic.Cmp q8 q17 q21 q25) => have q188 := (fun (q83 : Tropic.Cmp q8 q17 q25 q24) => have q91 := (fun (q84 : Tropic.Good q8 false false q13) =>
       have q89 := (Tropic.Step.prod_left q8 q22 q23 q24 rfl (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q8 q22 q13 1 rfl) q84) :); (Tropic.Step.cmp_link _ _ _ _ q83 (Tropic.Step.cmp_link _ _ _ _ q73 q88) q89 :) :);
       have q133 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q8 q32 q126 _ (@Tropic.Mag.ofMul q8 q32 q22 _ (@Tropic.spot_intro q8 q32 10 q22 47 rfl rfl) q23 _ (@Tropic.spot_intro q8 q32 11 q23 47 rfl rfl) q24 _
       (Tropic.spot_intro q8 q32 12 q24 47 rfl rfl) rfl (@Tropic.Step.cmp_link q8 q17 q25 q24 q83 (Tropic.Step.cmp_link _ _ _ _ q73 q88)))) 2 :); have q134 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q132 2) _ q133 :);
       have q135 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q32 _ _ (@Tropic.Mag.negUnit q8 q32 _ (@Tropic.Mag.ofOne q8 q32 _ (Tropic.spot_intro q8 q32 1 q9 47 rfl rfl)))) _ q134 :); have q138 := (fun
       (q136 : Tropic.Good q8 false false q23) => Tropic.Step.cmp_link _ _ _ _ q83 (Tropic.Step.cmp_link _ _ _ _ q73 q88) (Tropic.Step.prod_right q8 q22 q23 q24 rfl q136) :); have q141 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q8 q32 11 q23 47 rfl rfl) _ _ (Tropic.spot_intro q8 q32 1 q9 47 rfl rfl) q140 q138 q139 :); have q144 := (fun (q142 : Tropic.Good q8 false false q22) => Tropic.Step.cmp_link _ _ _ _ q83
       (Tropic.Step.cmp_link _ _ _ _ q73 q88) (Tropic.Step.prod_left q8 q22 q23 q24 rfl q142) :); have q145 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q8 q32 10 q22 47 rfl rfl) _ _
       (Tropic.spot_intro q8 q32 8 q13 47 rfl rfl) _ rfl q144 :); have q146 := (Tropic.Mag.ofUnit _ _ q126 _ (Tropic.Mag.negUnit _ _ _ q145) :); have q147 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q141 2) _ q146 :);
       have q148 := (Tropic.Mag.plus _ _ _ _ q147 _ (@Tropic.Mag.plus q8 q32 q126 _ (@Tropic.Mag.times q8 q32 q126 _ (@Tropic.Mag.weak q8 q32 q126 q17 q21 _ (Tropic.spot_intro q8 q32 9 q21 47 rfl rfl) q25 _
       (Tropic.spot_intro q8 q32 13 q25 47 rfl rfl) q73 q88 (Tropic.Mag.twoMark q8 q126)) 2) _ (@Tropic.Mag.times q8 q32 q126 _ (@Tropic.Mag.weak q8 q32 q126 q17 q25 _ (Tropic.spot_intro q8 q32 13 q25 47 rfl rfl) q24 _
       (Tropic.spot_intro q8 q32 12 q24 47 rfl rfl) q83 (Tropic.Step.cmp_link _ _ _ _ q73 q88) (Tropic.Mag.twoMark q8 q126)) 2)) :); have q149 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q32 8 q13 47 rfl rfl) _ _
       (Tropic.spot_intro q8 q32 1 q9 47 rfl rfl) q15 q91 _ (Tropic.Mag.plus _ _ _ _ q135 _ q148) (@Tropic.checked q8 q32 _ 47 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q149 q186) :) :);
       have q189 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q32 12 q24 47 rfl rfl) q188 :); have q193 := (fun (q81 : ¬Tropic.Cmp q8 q17 q25 q26) => have q190 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q8 q32 17 q26 47 rfl rfl) q81 :); have q191 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 12)) q189 (Tropic.Pack.spot (Nat.pow 47 17)) q190 :); (Tropic.Lin.finish q8 q32 false q25 false
       (Tropic.Pack.spot (Nat.pow 47 13)) (Tropic.spot_intro q8 q32 13 q25 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 17)) (Tropic.Pack.spot (Nat.pow 47 12)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 13))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 12)) (Tropic.Pack.spot (Nat.pow 47 17)))) (Tropic.Lin.plus _ _ _ _ _ q82 _ q191) 0 (@Tropic.checked q8 q32 _ 47 rfl rfl)
       (Tropic.Step.cmp_link _ _ _ _ q73 q88) :) :); have q196 := (fun (q80 : Tropic.Good q8 true false q26) => have q194 := (Tropic.Step.sign_zero _ _ q80 (@Iff.mp _ _ (@Tropic.Op.leSub q8 q25 q24) (@Iff.mp _ _ (@RTrop.le G _ _)
       (@pair_lip G kx C X F H q2))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q193) (Tropic.Step.cmp_link _ _ _ _ q73 q88) q194 :) :); have q198 := (fun (q75 : ¬Tropic.Cmp q8 q17 q26 q24) =>
       have q76 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q32 12 q24 47 rfl rfl) q75 :); have q77 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 12))) q76 2 :);
       have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 22)) q65 _ q77 :); have q79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 21)) q62 _ q78 :); (Tropic.Lin.finish q8 q32 true q26 false (Tropic.Pack.spot
       (Nat.pow 47 17)) (Tropic.spot_intro q8 q32 17 q26 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 18)) (Tropic.Pack.spot
       (Nat.pow 47 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 20)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 21)) (Tropic.Pack.spot (Nat.pow 47 19))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 47 13)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 22)) (Tropic.Pack.spot (Nat.pow 47 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 13)))))
       (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 17)) (Tropic.Pack.spot (Nat.pow 47 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 13)))) 2))) (Tropic.Pack.spot (Nat.pow 47 20)))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 21)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 22)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 12))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q61 _ q79) 1
       (@Tropic.checked q8 q32 _ 47 rfl rfl) q196 :) :); have q199 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q193) (Tropic.Step.cmp_link _ _ _ _ q73 q88) :); have q202 := (fun (q74 : Tropic.Good q8 false false q13) =>
       have q200 := (Tropic.Step.prod_left q8 q22 q23 q24 rfl (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q8 q22 q13 1 rfl) q74) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q198) q199 q200 :) :);
       have q203 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q8 q32 q126 _ (@Tropic.Mag.ofMul q8 q32 q22 _ (Tropic.spot_intro q8 q32 10 q22 47 rfl rfl) q23 _ (Tropic.spot_intro q8 q32 11 q23 47 rfl rfl) q24 _
       (Tropic.spot_intro q8 q32 12 q24 47 rfl rfl) rfl (@Tropic.Step.cmp_link q8 q17 q26 q24 (Classical.byContradiction q198) q199))) 2 :); have q206 := (fun (q204 : Tropic.Good q8 false false q23) => Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q198) q199 (Tropic.Step.prod_right q8 q22 q23 q24 rfl q204) :); have q207 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q32 11 q23 47 rfl rfl) _ _
       (Tropic.spot_intro q8 q32 1 q9 47 rfl rfl) q140 q206 q139 :); have q208 := (Tropic.Mag.plus _ _ _ _ q203 _ (Tropic.Mag.times _ _ _ _ q207 2) :); have q209 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q32 q126 _
       (@Tropic.Mag.ofUnit q8 q32 q126 _ (Tropic.Mag.negUnit _ _ _ q93)) _ (Tropic.Mag.times _ _ _ _ q132 2)) _ q208 :); have q212 := (fun (q210 : Tropic.Good q8 false false q22) => Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q198) q199 (Tropic.Step.prod_left q8 q22 q23 q24 rfl q210) :); have q213 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q8 q32 10 q22 47 rfl rfl) _ _
       (Tropic.spot_intro q8 q32 8 q13 47 rfl rfl) _ rfl q212 :); have q214 := (Tropic.Mag.ofUnit _ _ q126 _ (Tropic.Mag.negUnit _ _ _ q213) :); have q215 := (Tropic.Mag.plus _ _ _ _ q214 _ (@Tropic.Mag.times q8 q32 q126 _
       (@Tropic.Mag.weak q8 q32 q126 q17 q21 _ (Tropic.spot_intro q8 q32 9 q21 47 rfl rfl) q25 _ (Tropic.spot_intro q8 q32 13 q25 47 rfl rfl) q73 q88 (Tropic.Mag.twoMark q8 q126)) 2) :); have q216 := (Tropic.Mag.plus _ _ _ _ q215 _
       (@Tropic.Mag.plus q8 q32 q126 _ (@Tropic.Mag.times q8 q32 q126 _ (@Tropic.Mag.weak q8 q32 q126 q17 q25 _ (Tropic.spot_intro q8 q32 13 q25 47 rfl rfl) q26 _ (Tropic.spot_intro q8 q32 17 q26 47 rfl rfl) (Classical.byContradiction q193)
       (Tropic.Step.cmp_link _ _ _ _ q73 q88) (Tropic.Mag.twoMark q8 q126)) 2) _ (@Tropic.Mag.times q8 q32 q126 _ (@Tropic.Mag.weak q8 q32 q126 q17 q26 _ (Tropic.spot_intro q8 q32 17 q26 47 rfl rfl) q24 _
       (Tropic.spot_intro q8 q32 12 q24 47 rfl rfl) (Classical.byContradiction q198) q199 (Tropic.Mag.twoMark q8 q126)) 2)) :); have q217 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q32 8 q13 47 rfl rfl) _ _
       (Tropic.spot_intro q8 q32 1 q9 47 rfl rfl) q15 q202 _ (Tropic.Mag.plus _ _ _ _ q209 _ q216) (@Tropic.checked q8 q32 _ 47 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q217 q186) :) :); have q269 := (fun
       (q233 : Tropic.Cmp q8 q17 q21 q27) => have q246 := (fun (q244 : Tropic.Good q8 true true q27) => have q245 := (Tropic.Step.sign_zero _ q27 (@Tropic.Op.maxX q8 _ _) q244 :); (Tropic.Step.cmp_link _ _ _ _ q233 q88 q245 :) :);
       have q248 := (fun (q235 : ¬Tropic.Cmp q8 q17 q27 q24) => have q236 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q32 12 q24 47 rfl rfl) q235 :); have q237 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 47 12))) q236 2 :); have q242 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 22)) q241 _ (Tropic.Lin.plus _ _ _ _ _ q237 _ q240) :); (Tropic.Lin.finish q8 q32 true q27 true (Tropic.Pack.spot
       (Nat.pow 47 21)) (Tropic.spot_intro q8 q32 21 q27 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 18)) (Tropic.Pack.spot
       (Nat.pow 47 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 20)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 21)) (Tropic.Pack.spot (Nat.pow 47 19))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 47 13)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 22)) (Tropic.Pack.spot (Nat.pow 47 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 13)))))
       (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 17)) (Tropic.Pack.spot (Nat.pow 47 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 13)))) 2))) (Tropic.Pack.spot (Nat.pow 47 20)))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 22)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 12))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 17))) 2))))
       (Tropic.Lin.plus _ _ _ _ _ q243 _ q242) 0 (@Tropic.checked q8 q32 _ 47 rfl rfl) q246 :) :); have q251 := (fun (q234 : Tropic.Good q8 false false q13) => have q249 := (Tropic.Step.prod_left q8 q22 q23 q24 rfl (@Iff.mp _ _
       (@Tropic.Step.pow_zero_link q8 q22 q13 1 rfl) q234) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q248) (Tropic.Step.cmp_link _ _ _ _ q233 q88) q249 :) :); have q253 := (Tropic.Mag.times _ _ _ _
       (@Tropic.Mag.ofUnit q8 q32 q126 _ (@Tropic.Mag.ofMul q8 q32 q22 _ (Tropic.spot_intro q8 q32 10 q22 47 rfl rfl) q23 _ (Tropic.spot_intro q8 q32 11 q23 47 rfl rfl) q24 _ (Tropic.spot_intro q8 q32 12 q24 47 rfl rfl) rfl
       (@Tropic.Step.cmp_link q8 q17 q27 q24 (Classical.byContradiction q248) (Tropic.Step.cmp_link _ _ _ _ q233 q88)))) 2 :); have q254 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q132 2) _ q253 :); have q257 := (fun
       (q255 : Tropic.Good q8 false false q23) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q248) (Tropic.Step.cmp_link _ _ _ _ q233 q88) (Tropic.Step.prod_right q8 q22 q23 q24 rfl q255) :);
       have q258 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q32 11 q23 47 rfl rfl) _ _ (Tropic.spot_intro q8 q32 1 q9 47 rfl rfl) q140 q257 q139 :); have q261 := (fun (q259 : Tropic.Good q8 false false q22) =>
       Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q248) (Tropic.Step.cmp_link _ _ _ _ q233 q88) (Tropic.Step.prod_left q8 q22 q23 q24 rfl q259) :); have q262 := (Tropic.Mag.ofPow _ _ _ _
       (Tropic.spot_intro q8 q32 10 q22 47 rfl rfl) _ _ (Tropic.spot_intro q8 q32 8 q13 47 rfl rfl) _ rfl q261 :); have q263 := (Tropic.Mag.ofUnit _ _ q126 _ (Tropic.Mag.negUnit _ _ _ q262) :); have q264 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.times _ _ _ _ q258 2) _ q263 :); have q265 := (Tropic.Mag.plus _ _ _ _ q264 _ (@Tropic.Mag.plus q8 q32 q126 _ (@Tropic.Mag.times q8 q32 q126 _ (@Tropic.Mag.weak q8 q32 q126 q17 q21 _
       (Tropic.spot_intro q8 q32 9 q21 47 rfl rfl) q27 _ (Tropic.spot_intro q8 q32 21 q27 47 rfl rfl) q233 q88 (Tropic.Mag.twoMark q8 q126)) 2) _ (@Tropic.Mag.times q8 q32 q126 _ (@Tropic.Mag.weak q8 q32 q126 q17 q27 _
       (Tropic.spot_intro q8 q32 21 q27 47 rfl rfl) q24 _ (Tropic.spot_intro q8 q32 12 q24 47 rfl rfl) (Classical.byContradiction q248) (Tropic.Step.cmp_link _ _ _ _ q233 q88) (Tropic.Mag.twoMark q8 q126)) 2)) :);
       have q266 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q252 _ q254) _ q265 :); have q267 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q32 8 q13 47 rfl rfl) _ _
       (Tropic.spot_intro q8 q32 1 q9 47 rfl rfl) q15 q251 _ q266 (@Tropic.checked q8 q32 _ 47 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q267 q186) :) :); have q270 := (Tropic.Lin.ofSmall _ _ false _ true _ _
       (Tropic.spot_intro q8 q32 21 q27 47 rfl rfl) q269 :); have q291 := (fun (q271 : Tropic.Cmp q8 q17 q21 q24) => have q274 := (fun (q272 : Tropic.Good q8 false false q13) => have q273 := (Tropic.Step.prod_left q8 q22 q23 q24 rfl
       (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q8 q22 q13 1 rfl) q272) :); (Tropic.Step.cmp_link _ _ _ _ q271 q88 q273 :) :); have q275 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q8 q32 q126 _ (@Tropic.Mag.ofMul q8 q32 q22 _
       (Tropic.spot_intro q8 q32 10 q22 47 rfl rfl) q23 _ (Tropic.spot_intro q8 q32 11 q23 47 rfl rfl) q24 _ (Tropic.spot_intro q8 q32 12 q24 47 rfl rfl) rfl (@Tropic.Step.cmp_link q8 q17 q21 q24 q271 q88))) 2 :);
       have q276 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q132 2) _ q275 :); have q279 := (fun (q277 : Tropic.Good q8 false false q23) => Tropic.Step.cmp_link _ _ _ _ q271 q88
       (Tropic.Step.prod_right q8 q22 q23 q24 rfl q277) :); have q280 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q32 11 q23 47 rfl rfl) _ _ (Tropic.spot_intro q8 q32 1 q9 47 rfl rfl) q140 q279 q139 :); have q283 := (fun
       (q281 : Tropic.Good q8 false false q22) => Tropic.Step.cmp_link _ _ _ _ q271 q88 (Tropic.Step.prod_left q8 q22 q23 q24 rfl q281) :); have q284 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q8 q32 10 q22 47 rfl rfl) _ _
       (Tropic.spot_intro q8 q32 8 q13 47 rfl rfl) _ rfl q283 :); have q285 := (Tropic.Mag.ofUnit _ _ q126 _ (Tropic.Mag.negUnit _ _ _ q284) :); have q286 := (Tropic.Mag.plus _ _ _ _ q285 _ (@Tropic.Mag.times q8 q32 q126 _
       (@Tropic.Mag.weak q8 q32 q126 q17 q21 _ (Tropic.spot_intro q8 q32 9 q21 47 rfl rfl) q24 _ (Tropic.spot_intro q8 q32 12 q24 47 rfl rfl) q271 q88 (Tropic.Mag.twoMark q8 q126)) 2) :); have q287 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.times _ _ _ _ q280 2) _ q286 :); have q288 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q252 _ q276) _ q287 :); have q289 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q32 8 q13 47 rfl rfl) _ _
       (Tropic.spot_intro q8 q32 1 q9 47 rfl rfl) q15 q274 _ q288 (@Tropic.checked q8 q32 _ 47 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q289 q186) :) :); have q292 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q8 q32 12 q24 47 rfl rfl) q291 :); have q293 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 12)) q292 2 :); have q294 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 47 21))) q270 _ q293 :); have q295 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q21 _ q232) _ q294 :); have q327 := (fun (q296 : Tropic.Cmp q8 q17 q21 q26) => have q305 := (fun
       (q303 : Tropic.Good q8 true false q26) => Tropic.Step.cmp_link _ _ _ _ q296 q88 (Tropic.Step.sign_zero _ _ q303 q238) :); have q307 := (fun (q298 : ¬Tropic.Cmp q8 q17 q26 q24) => have q299 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q8 q32 12 q24 47 rfl rfl) q298 :); have q300 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 12))) q299 2 :); have q301 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 47 22)) q65 _ q300 :); have q302 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 21)) q62 _ q301 :); (Tropic.Lin.finish q8 q32 true q26 false (Tropic.Pack.spot (Nat.pow 47 17))
       (Tropic.spot_intro q8 q32 17 q26 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 18)) (Tropic.Pack.spot (Nat.pow 47 19)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 20)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 21)) (Tropic.Pack.spot (Nat.pow 47 19))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 47 13)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 22)) (Tropic.Pack.spot (Nat.pow 47 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 13)))))
       (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 17)) (Tropic.Pack.spot (Nat.pow 47 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 13)))) 2))) (Tropic.Pack.spot (Nat.pow 47 20)))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 21)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 22)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 12))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q61 _ q302) 1
       (@Tropic.checked q8 q32 _ 47 rfl rfl) q305 :) :); have q310 := (fun (q297 : Tropic.Good q8 false false q13) => have q308 := (Tropic.Step.prod_left q8 q22 q23 q24 rfl (@Iff.mp _ _
       (@Tropic.Step.pow_zero_link q8 q22 q13 1 rfl) q297) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q307) (Tropic.Step.cmp_link _ _ _ _ q296 q88) q308 :) :); have q311 := (Tropic.Mag.times _ _ _ _
       (@Tropic.Mag.ofUnit q8 q32 q126 _ (@Tropic.Mag.ofMul q8 q32 q22 _ (Tropic.spot_intro q8 q32 10 q22 47 rfl rfl) q23 _ (Tropic.spot_intro q8 q32 11 q23 47 rfl rfl) q24 _ (Tropic.spot_intro q8 q32 12 q24 47 rfl rfl) rfl
       (@Tropic.Step.cmp_link q8 q17 q26 q24 (Classical.byContradiction q307) (Tropic.Step.cmp_link _ _ _ _ q296 q88)))) 2 :); have q312 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q132 2) _ q311 :); have q315 := (fun
       (q313 : Tropic.Good q8 false false q23) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q307) (Tropic.Step.cmp_link _ _ _ _ q296 q88) (Tropic.Step.prod_right q8 q22 q23 q24 rfl q313) :);
       have q316 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q32 11 q23 47 rfl rfl) _ _ (Tropic.spot_intro q8 q32 1 q9 47 rfl rfl) q140 q315 q139 :); have q319 := (fun (q317 : Tropic.Good q8 false false q22) =>
       Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q307) (Tropic.Step.cmp_link _ _ _ _ q296 q88) (Tropic.Step.prod_left q8 q22 q23 q24 rfl q317) :); have q320 := (Tropic.Mag.ofPow _ _ _ _
       (Tropic.spot_intro q8 q32 10 q22 47 rfl rfl) _ _ (Tropic.spot_intro q8 q32 8 q13 47 rfl rfl) _ rfl q319 :); have q321 := (Tropic.Mag.ofUnit _ _ q126 _ (Tropic.Mag.negUnit _ _ _ q320) :); have q322 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.times _ _ _ _ q316 2) _ q321 :); have q323 := (Tropic.Mag.plus _ _ _ _ q322 _ (@Tropic.Mag.plus q8 q32 q126 _ (@Tropic.Mag.times q8 q32 q126 _ (@Tropic.Mag.weak q8 q32 q126 q17 q21 _
       (Tropic.spot_intro q8 q32 9 q21 47 rfl rfl) q26 _ (Tropic.spot_intro q8 q32 17 q26 47 rfl rfl) q296 q88 (Tropic.Mag.twoMark q8 q126)) 2) _ (@Tropic.Mag.times q8 q32 q126 _ (@Tropic.Mag.weak q8 q32 q126 q17 q26 _
       (Tropic.spot_intro q8 q32 17 q26 47 rfl rfl) q24 _ (Tropic.spot_intro q8 q32 12 q24 47 rfl rfl) (Classical.byContradiction q307) (Tropic.Step.cmp_link _ _ _ _ q296 q88) (Tropic.Mag.twoMark q8 q126)) 2)) :);
       have q324 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q252 _ q312) _ q323 :); have q325 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q32 8 q13 47 rfl rfl) _ _
       (Tropic.spot_intro q8 q32 1 q9 47 rfl rfl) q15 q310 _ q324 (@Tropic.checked q8 q32 _ 47 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q325 q186) :) :); have q328 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q8 q32 17 q26 47 rfl rfl) q327 :); have q387 := (fun (q329 : Tropic.Cmp q8 q17 q21 q29) => have q346 := (fun (q343 : Tropic.Promo q8 true q29 q25) => have q344 := (Tropic.Step.cmp_link _ q17 _ _
       (Tropic.Step.promo_cmp _ _ _ _ q343) (Tropic.Step.cmp_link _ _ _ _ q329 q88) :); have q345 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q32 13 q25 47 rfl rfl) _ _ (Tropic.spot_intro q8 q32 9 q21 47 rfl rfl) q219 q344 _
       (@Tropic.Mag.plus q8 q32 q17 _ (@Tropic.Mag.weak q8 q32 q17 q17 q21 _ (Tropic.spot_intro q8 q32 9 q21 47 rfl rfl) q29 _ (Tropic.spot_intro q8 q32 23 q29 47 rfl rfl) q329 q88 (Tropic.Mag.rootMark q8 q17)) _
       (@Tropic.Mag.weak q8 q32 q17 q17 q29 _ (Tropic.spot_intro q8 q32 23 q29 47 rfl rfl) q25 _ (Tropic.spot_intro q8 q32 13 q25 47 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q343) (Tropic.Step.cmp_link _ _ _ _ q329 q88)
       (Tropic.Mag.rootMark q8 q17))) (@Tropic.checked q8 q32 _ 47 rfl rfl) :); (Tropic.Mag.finish _ _ q345 :) :); have q347 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q32 13 q25 47 rfl rfl) q346 :);
       have q348 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 13))) q347 2 :); have q349 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 20)) (Tropic.Lin.ofGood _ _ _ q29 _ _ _ q59 q60) _ q348 :);
       have q360 := (fun (q358 : Tropic.Good q8 true true q29) => have q359 := (Tropic.Step.sign_zero _ q29 (@Tropic.Op.maxX q8 _ _) q358 :); (Tropic.Step.cmp_link _ _ _ _ q329 q88 q359 :) :); have q362 := (fun
       (q337 : ¬Tropic.Cmp q8 q17 q29 q26) => have q350 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q8 q32 17 q26 47 rfl rfl) q337 :); have q351 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 17)) q350 2 :);
       have q357 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q342 _ q349) _ (Tropic.Lin.plus _ _ _ _ _ q351 _ q356) :); (Tropic.Lin.finish q8 q32 true q29 true (Tropic.Pack.spot (Nat.pow 47 23))
       (Tropic.spot_intro q8 q32 23 q29 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 17))
       (Tropic.Pack.spot (Nat.pow 47 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 13))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 24)) (Tropic.Pack.spot (Nat.pow 47 25))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 47 20))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 23)) (Tropic.Pack.spot (Nat.pow 47 25))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 47 26))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 27)) (Tropic.Pack.spot (Nat.pow 47 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 26)))))
       (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 28)) (Tropic.Pack.spot (Nat.pow 47 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 26)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 47 20)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 13))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 17)) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 27))
       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 28))) 2)))) q357 0 (@Tropic.checked q8 q32 _ 47 rfl rfl) q360 :) :); have q364 := (fun (q336 : Tropic.Good q8 true false q26) => Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q362) (Tropic.Step.cmp_link _ _ _ _ q329 q88) (Tropic.Step.sign_zero _ _ q336 q238) :); have q366 := (fun (q331 : ¬Tropic.Cmp q8 q17 q26 q24) => have q332 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q8 q32 12 q24 47 rfl rfl) q331 :); have q333 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 12))) q332 2 :); have q334 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 47 22)) q65 _ q333 :); have q335 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 21)) q62 _ q334 :); (Tropic.Lin.finish q8 q32 true q26 false (Tropic.Pack.spot (Nat.pow 47 17))
       (Tropic.spot_intro q8 q32 17 q26 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 18)) (Tropic.Pack.spot (Nat.pow 47 19)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 20)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 21)) (Tropic.Pack.spot (Nat.pow 47 19))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 47 13)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 22)) (Tropic.Pack.spot (Nat.pow 47 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 13)))))
       (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 17)) (Tropic.Pack.spot (Nat.pow 47 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 13)))) 2))) (Tropic.Pack.spot (Nat.pow 47 20)))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 21)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 22)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 12))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q61 _ q335) 1
       (@Tropic.checked q8 q32 _ 47 rfl rfl) q364 :) :); have q367 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q362) (Tropic.Step.cmp_link _ _ _ _ q329 q88) :); have q370 := (fun (q330 : Tropic.Good q8 false false q13) =>
       have q368 := (Tropic.Step.prod_left q8 q22 q23 q24 rfl (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q8 q22 q13 1 rfl) q330) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q366) q367 q368 :) :);
       have q371 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q8 q32 q126 _ (@Tropic.Mag.ofMul q8 q32 q22 _ (Tropic.spot_intro q8 q32 10 q22 47 rfl rfl) q23 _ (Tropic.spot_intro q8 q32 11 q23 47 rfl rfl) q24 _
       (Tropic.spot_intro q8 q32 12 q24 47 rfl rfl) rfl (@Tropic.Step.cmp_link q8 q17 q26 q24 (Classical.byContradiction q366) q367))) 2 :); have q374 := (fun (q372 : Tropic.Good q8 false false q23) => Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q366) q367 (Tropic.Step.prod_right q8 q22 q23 q24 rfl q372) :); have q375 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q32 11 q23 47 rfl rfl) _ _
       (Tropic.spot_intro q8 q32 1 q9 47 rfl rfl) q140 q374 q139 :); have q376 := (Tropic.Mag.plus _ _ _ _ q371 _ (Tropic.Mag.times _ _ _ _ q375 2) :); have q377 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q32 q126 _ q252 _
       (Tropic.Mag.times _ _ _ _ q132 2)) _ q376 :); have q380 := (fun (q378 : Tropic.Good q8 false false q22) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q366) q367 (Tropic.Step.prod_left q8 q22 q23 q24 rfl q378) :);
       have q381 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q8 q32 10 q22 47 rfl rfl) _ _ (Tropic.spot_intro q8 q32 8 q13 47 rfl rfl) _ rfl q380 :); have q382 := (Tropic.Mag.ofUnit _ _ q126 _ (Tropic.Mag.negUnit _ _ _ q381) :);
       have q383 := (Tropic.Mag.plus _ _ _ _ q382 _ (@Tropic.Mag.times q8 q32 q126 _ (@Tropic.Mag.weak q8 q32 q126 q17 q26 _ (Tropic.spot_intro q8 q32 17 q26 47 rfl rfl) q24 _ (Tropic.spot_intro q8 q32 12 q24 47 rfl rfl)
       (Classical.byContradiction q366) q367 (Tropic.Mag.twoMark q8 q126)) 2) :); have q384 := (Tropic.Mag.plus _ _ _ _ q383 _ (@Tropic.Mag.plus q8 q32 q126 _ (@Tropic.Mag.times q8 q32 q126 _ (@Tropic.Mag.weak q8 q32 q126 q17 q21 _
       (Tropic.spot_intro q8 q32 9 q21 47 rfl rfl) q29 _ (Tropic.spot_intro q8 q32 23 q29 47 rfl rfl) q329 q88 (Tropic.Mag.twoMark q8 q126)) 2) _ (@Tropic.Mag.times q8 q32 q126 _ (@Tropic.Mag.weak q8 q32 q126 q17 q29 _
       (Tropic.spot_intro q8 q32 23 q29 47 rfl rfl) q26 _ (Tropic.spot_intro q8 q32 17 q26 47 rfl rfl) (Classical.byContradiction q362) (Tropic.Step.cmp_link _ _ _ _ q329 q88) (Tropic.Mag.twoMark q8 q126)) 2)) :);
       have q385 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q32 8 q13 47 rfl rfl) _ _ (Tropic.spot_intro q8 q32 1 q9 47 rfl rfl) q15 q370 _ (Tropic.Mag.plus _ _ _ _ q377 _ q384) (@Tropic.checked q8 q32 _ 47 rfl rfl) :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q385 q186) :) :); have q388 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q32 23 q29 47 rfl rfl) q387 :); have q393 := (fun (q220 : ¬Tropic.Cmp q8 q17 q21 q30) =>
       have q389 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q32 28 q30 47 rfl rfl) q220 :); have q390 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 23))) q388 (Tropic.Pack.spot
       (Nat.pow 47 28)) q389 :); have q391 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 17)) q328 _ q390 :); (Tropic.Lin.finish q8 q32 false q21 false (Tropic.Pack.spot (Nat.pow 47 9))
       (Tropic.spot_intro q8 q32 9 q21 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 29))
       (Tropic.Pack.spot (Nat.pow 47 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 20))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 31)) (Tropic.Pack.spot
       (Nat.pow 47 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 29))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 33)) (Tropic.Pack.spot (Nat.pow 47 31))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 47 20)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 34)) (Tropic.Pack.spot (Nat.pow 47 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 20)))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 36)) (Tropic.Pack.spot (Nat.pow 47 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 34)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 47 38)) (Tropic.Pack.spot (Nat.pow 47 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 20)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 9))
       (Tropic.Pack.spot (Nat.pow 47 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 33)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 19)) (Tropic.Pack.spot (Nat.pow 47 35)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 30))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 21)) (Tropic.Pack.spot (Nat.pow 47 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 13))))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 17)) (Tropic.Pack.spot (Nat.pow 47 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 13)))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 25)) (Tropic.Pack.spot (Nat.pow 47 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 32)))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 23)) (Tropic.Pack.spot (Nat.pow 47 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 26)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 28))
       (Tropic.Pack.spot (Nat.pow 47 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 26))))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 21))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 12)) 2)))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 17)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 23))) (Tropic.Pack.spot (Nat.pow 47 28))))) (Tropic.Lin.plus _ _ _ _ _ q295 _ q391) 0
       (@Tropic.checked q8 q32 _ 47 rfl rfl) q88 :) :); have q394 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q393) q88 :); have q397 := (fun (q72 : Tropic.Promo q8 true q30 q25) =>
       have q395 := (Tropic.Step.cmp_link _ q17 _ _ (Tropic.Step.promo_cmp _ _ _ _ q72) q394 :); have q396 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q32 13 q25 47 rfl rfl) _ _
       (Tropic.spot_intro q8 q32 9 q21 47 rfl rfl) q219 q395 _ (@Tropic.Mag.plus q8 q32 q17 _ (@Tropic.Mag.weak q8 q32 q17 q17 q21 _ (Tropic.spot_intro q8 q32 9 q21 47 rfl rfl) q30 _ (Tropic.spot_intro q8 q32 28 q30 47 rfl rfl)
       (Classical.byContradiction q393) q88 (Tropic.Mag.rootMark q8 q17)) _ (@Tropic.Mag.weak q8 q32 q17 q17 q30 _ (Tropic.spot_intro q8 q32 28 q30 47 rfl rfl) q25 _ (Tropic.spot_intro q8 q32 13 q25 47 rfl rfl)
       (Tropic.Step.promo_cmp _ _ _ _ q72) q394 (Tropic.Mag.rootMark q8 q17))) (@Tropic.checked q8 q32 _ 47 rfl rfl) :); (Tropic.Mag.finish _ _ q396 :) :); have q398 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q8 q32 13 q25 47 rfl rfl) q397 :); have q399 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q30 _ q71) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 13))) q398 :); have q417 := (fun
       (q415 : Tropic.Good q8 true false q30) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q393) q88 (Tropic.Step.sign_zero _ _ q415 q352) :); have q419 := (fun (q69 : ¬Tropic.Cmp q8 q17 q30 q26) =>
       have q400 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q8 q32 17 q26 47 rfl rfl) q69 :); have q414 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 17)) q400 (Tropic.Pack.spot (Nat.pow 47 26)) q413 :);
       (Tropic.Lin.finish q8 q32 true q30 false (Tropic.Pack.spot (Nat.pow 47 28)) (Tropic.spot_intro q8 q32 28 q30 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 47 17)) (Tropic.Pack.spot (Nat.pow 47 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 28)) (Tropic.Pack.spot (Nat.pow 47 12)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 26))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 13)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 17)) (Tropic.Pack.spot (Nat.pow 47 26))))
       (Tropic.Lin.plus _ _ _ _ _ q399 _ q414) 0 (@Tropic.checked q8 q32 _ 47 rfl rfl) q417 :) :); have q421 := (fun (q68 : Tropic.Good q8 true false q26) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q419) q394
       (Tropic.Step.sign_zero _ _ q68 q238) :); have q423 := (fun (q55 : ¬Tropic.Cmp q8 q17 q26 q24) => have q63 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q32 12 q24 47 rfl rfl) q55 :);
       have q64 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 12))) q63 2 :); have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 22)) q65 _ q64 :); have q67 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.spot (Nat.pow 47 21)) q62 _ q66 :); (Tropic.Lin.finish q8 q32 true q26 false (Tropic.Pack.spot (Nat.pow 47 17)) (Tropic.spot_intro q8 q32 17 q26 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 18)) (Tropic.Pack.spot (Nat.pow 47 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 20)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 47 21)) (Tropic.Pack.spot (Nat.pow 47 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 13)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 47 22)) (Tropic.Pack.spot (Nat.pow 47 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 13))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 17)) (Tropic.Pack.spot
       (Nat.pow 47 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 13)))) 2))) (Tropic.Pack.spot (Nat.pow 47 20))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 21)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 22))
       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 12))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q61 _ q67) 1 (@Tropic.checked q8 q32 _ 47 rfl rfl) q421 :) :); have q424 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q419) q394 :); have q429 := (fun (q426 : Tropic.Good q8 false false q13) => have q427 := (Tropic.Step.prod_left q8 q22 q23 q24 rfl (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q8 q22 q13 1 rfl) q426) :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q423) q424 q427 :) :); have q430 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q8 q32 q126 _ (@Tropic.Mag.ofMul q8 q32 q22 _
       (Tropic.spot_intro q8 q32 10 q22 47 rfl rfl) q23 _ (Tropic.spot_intro q8 q32 11 q23 47 rfl rfl) q24 _ (Tropic.spot_intro q8 q32 12 q24 47 rfl rfl) rfl (@Tropic.Step.cmp_link q8 q17 q26 q24
       (Classical.byContradiction q423) q424))) 2 :); have q435 := (fun (q433 : Tropic.Good q8 false false q22) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q423) q424 (Tropic.Step.prod_left q8 q22 q23 q24 rfl q433) :);
       have q436 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q8 q32 10 q22 47 rfl rfl) _ _ (Tropic.spot_intro q8 q32 8 q13 47 rfl rfl) _ rfl q435 :); have q437 := (Tropic.Mag.ofUnit _ _ q126 _ (Tropic.Mag.negUnit _ _ _ q436) :);
       have q438 := (Tropic.Mag.plus _ _ _ _ q437 _ (@Tropic.Mag.times q8 q32 q126 _ (@Tropic.Mag.weak q8 q32 q126 q17 q26 _ (Tropic.spot_intro q8 q32 17 q26 47 rfl rfl) q24 _ (Tropic.spot_intro q8 q32 12 q24 47 rfl rfl)
       (Classical.byContradiction q423) q424 (Tropic.Mag.twoMark q8 q126)) 2) :); have q439 := (Tropic.Mag.plus _ _ _ _ q438 _ (@Tropic.Mag.plus q8 q32 q126 _ (@Tropic.Mag.times q8 q32 q126 _ (@Tropic.Mag.weak q8 q32 q126 q17 q21 _
       (Tropic.spot_intro q8 q32 9 q21 47 rfl rfl) q30 _ (Tropic.spot_intro q8 q32 28 q30 47 rfl rfl) (Classical.byContradiction q393) q88 (Tropic.Mag.twoMark q8 q126)) 2) _ (@Tropic.Mag.times q8 q32 q126 _
       (@Tropic.Mag.weak q8 q32 q126 q17 q30 _ (Tropic.spot_intro q8 q32 28 q30 47 rfl rfl) q26 _ (Tropic.spot_intro q8 q32 17 q26 47 rfl rfl) (Classical.byContradiction q419) q394 (Tropic.Mag.twoMark q8 q126)) 2)) :); have q442 := (fun
       (q425 : ¬Tropic.Good q8 false false q23) => have q431 := (Tropic.Mag.plus _ _ _ _ q430 _ (@Tropic.Mag.times q8 q32 q126 _ (@Tropic.Mag.weak q8 q32 q126 q12 q23 _ (Tropic.spot_intro q8 q32 11 q23 47 rfl rfl) q9 _
       (Tropic.spot_intro q8 q32 1 q9 47 rfl rfl) q140 q425 q139) 2) :); have q432 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q32 q126 _ q252 _ (Tropic.Mag.times _ _ _ _ q132 2)) _ q431 :);
       have q440 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q32 8 q13 47 rfl rfl) _ _ (Tropic.spot_intro q8 q32 1 q9 47 rfl rfl) q15 q429 _ (Tropic.Mag.plus _ _ _ _ q432 _ q439) (@Tropic.checked q8 q32 _ 47 rfl rfl) :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q440 q186) :) :); have q443 := (Tropic.Step.prod_right q8 q22 q23 q24 rfl (Classical.byContradiction q442) :); (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q423) q424 q443 :) :); have q446 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q32 6 q5 47 rfl rfl) q445 :); have q451 := (fun (q52 : ¬Tropic.Promo q8 false q18 q19) =>
       have q447 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q32 0 q19 47 rfl rfl) q52 :); have q448 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 6))) q446 (Tropic.Pack.spot
       (Nat.pow 47 0)) q447 :); (Tropic.Lin.finish q8 q32 true q18 true (Tropic.Pack.spot (Nat.pow 47 3)) (Tropic.spot_intro q8 q32 3 q18 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 47 0)) (Tropic.Pack.spot (Nat.pow 47 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 6))) (Tropic.Pack.spot (Nat.pow 47 0))))
       (Tropic.Lin.plus _ _ _ _ _ q53 _ q448) 0 (@Tropic.checked q8 q32 _ 47 rfl rfl) q449 :) :); have q452 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q451) :); have q455 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q453 _ q454) _ (@Tropic.Mag.plus q8 q32 _ _ (@Tropic.Mag.weak q8 q32 _ q17 q20 _ (Tropic.spot_intro q8 q32 2 q20 47 rfl rfl) q18 _ (Tropic.spot_intro q8 q32 3 q18 47 rfl rfl)
       (Tropic.Step.cost_ub _ _ q125) q97 (Tropic.Mag.twoMark q8 (Scale.v G))) _ (@Tropic.Mag.weak q8 q32 _ q17 q18 _ (Tropic.spot_intro q8 q32 3 q18 47 rfl rfl) q19 _ (Tropic.spot_intro q8 q32 0 q19 47 rfl rfl) q452 q120
       (Tropic.Mag.twoMark q8 (Scale.v G)))) :); have q457 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q32 0 q19 47 rfl rfl) _ _ (Tropic.spot_intro q8 q32 1 q9 47 rfl rfl) q51
       (Tropic.Step.cmp_link _ q17 _ _ q452 q120) _ q455 q456 :); (Tropic.Mag.finish _ _ q457 :)
     exact Classical.byContradiction q458)

end Laser
end Rig

/-- New trial stream via ray twist; score compared to old at returns. -/
theorem push (T : Draw c (Play I D)) (R : Draw c (Ray I))
    (mod : P ≼ₐ[(c.q:ℝˢ)] 1) (room : Room c B)
    (pose : ∀ i, Pose c P B (R.read i)) :
    ∃ W : Draw c (Play I D), ∀ {X Z : C.Obj} (r : Rig I D c X Z) {p h},
      r.Laser P p h → ∀ {F}, r.u.Oak F →
      r.mark W p F ≤ₐ[c.d] ravg fun i => r.mark T p (r.spin (R.read i) F) := by
  obtain ⟨w,e⟩ : ∃ w : (R.U ×ᵢ (T.U ×ᵢ c.Time)) ⟶ᵢ Play I D,
      ∀ i j z, w (ipair i (ipair j z)) = reverb (T.read j) (R.read i) z := by
    suffices ∃ w : (R.U ×ᵢ (T.U ×ᵢ c.Time)) ⟶ᵢ Play I D, ∀ s,
        w s = reverb (T.read (ifst (isnd s))) (R.read (ifst s)) (isnd (isnd s)) by
      obtain ⟨w,e⟩ := this; exact ⟨w, by simp [e]⟩
    (suffices q0 : ∀ (capture capture_1 : Type) (capture_2 : ℕ) {D I : Type} (capture_3 : capture_1 → D × ((I → ℝ) → ℤ))
       (capture_4 : capture → ((I → ℝ) → ℕ) × ((I → ℝ) → ℕ)), ∃ (w : capture × capture_1 × Fin capture_2 → D × ((I → ℝ) → ℤ)), ∀ (s : capture × capture_1 × Fin capture_2), w s = ((capture_3 s.2.1).1, fun (y : I → ℝ) =>
       (capture_3 s.2.1).2 y + Nat.cast s.2.2.val * Nat.cast ((capture_4 s.1).2 y)) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := GermKit.U.standard Type
        let q7 := Play I D
        let q16 := Arr I (fixed ℝ)
        let q23 := Arr q16 (fixed ℤ)
        let q52 := ProdObj T.U (Clock.Time c)
        let q55 := ProdObj R.U q52
        let q69 := Arr q55 q7
        have q158 := fun (q1 : ShelfModel.Stage) => have q156 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 R.U q2) => have q154 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 T.U q5) => have q14 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ T.U _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q152 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 (Clock.N c) q8) => have q150 := (fun (q10 : ShelfModel.Sample → Type) (q11 : Rep q1 D q10) =>
          have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D _ q10 (@Transfer.Prog.models_empty q1) q11 :); have q148 := (fun (q12 : ShelfModel.Sample → Type) (q13 : Rep q1 I q12) => have q17 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ I _ q12 (@Transfer.Prog.models_empty q1) q13 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q17 (@Transfer.tr_std q1 Type ℝ) :);
          have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => q12 i → ℝ) (@Transfer.Prog.models_empty q1) q19 :);
          have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q20 (@Transfer.tr_std q1 Type ℤ) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :);
          have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q23 _ (fun i => (q12 i → ℝ) → ℤ) q15 q22 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q24 :); have q26 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ q7 _ (fun i => q10 i × ((q12 i → ℝ) → ℤ)) q14 q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q147 := (fun (q28 : Reidx q1) (q29 : (i : ShelfModel.Sample) → q5
          (q28.run i) → q10 (q28.run i) × ((q12 (q28.run i) → ℝ) → ℤ)) (q30 : Rep q28.stage T.read q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R.U _ (fun i => q2 (q28.run i)) (@Transfer.Prog.models_empty q28.stage)
          (Rep.reidx q3 q28) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q12 (q28.run i)) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx q13 q28) :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q32 (@Transfer.tr_std q28.stage Type ℝ) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Page I) _
          (fun i => q12 (q28.run i) → ℝ) (@Transfer.Prog.models_empty q28.stage) q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q35 (@Transfer.tr_std q28.stage Type ℕ) :);
          have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Meter I) _ (fun i => (q12 (q28.run i) → ℝ) → ℕ)
          (@Transfer.Prog.models_empty q28.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Meter I) _ (fun i => (q12 (q28.run i) → ℝ) → ℕ) q38 q37 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Ray I) _ (fun i => ((q12 (q28.run i) → ℝ) → ℕ) × ((q12 (q28.run i) → ℝ) → ℕ)) q31 q40 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q41 :); have q145 := (fun (q43 : Reidx q28.stage) (q44 : (i : ShelfModel.Sample) → q2 (q28.run (q43.run i)) → ((q12 (q28.run (q43.run i)) → ℝ) → ℕ) × ((q12 (q28.run (q43.run i)) → ℝ) → ℕ))
          (q45 : Rep q43.stage R.read q44) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R.U _ (fun i => q2 (q28.run (q43.run i))) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx (Rep.reidx q3 q28) q43) :);
          have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T.U _ (fun i => q5 (q28.run (q43.run i))) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx (Rep.reidx q6 q28) q43) :); have q48 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ (Clock.N c) _ (fun i => q8 (q28.run (q43.run i))) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx (Rep.reidx q9 q28) q43) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q48 :);
          have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Clock.Time c) _ (fun i => Fin (q8 (q28.run (q43.run i)))) q47 q49 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q50 :);
          have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q52 _ (fun i => q5 (q28.run (q43.run i)) × Fin (q8 (q28.run (q43.run i)))) q46 q51 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q53 :);
          have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q55 _ (fun i => q2 (q28.run (q43.run i)) × q5 (q28.run (q43.run i)) × Fin (q8 (q28.run (q43.run i)))) (@Transfer.Prog.models_empty q43.stage) q54 :);
          have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D _ (fun i => q10 (q28.run (q43.run i))) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx (Rep.reidx q11 q28) q43) :); have q58 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ I _ (fun i => q12 (q28.run (q43.run i))) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx (Rep.reidx q13 q28) q43) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i =>
          ℝ) q58 (@Transfer.tr_std q43.stage Type ℝ) :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => q12 (q28.run
          (q43.run i)) → ℝ) (@Transfer.Prog.models_empty q43.stage) q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q61 (@Transfer.tr_std q43.stage Type ℤ) :);
          have q63 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q23 _ (fun i => (q12 (q28.run (q43.run i)) → ℝ) → ℤ) q57 q63 :);
          have q65 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => q10 (q28.run (q43.run i)) × ((q12 (q28.run
          (q43.run i)) → ℝ) → ℤ)) q56 q65 :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q66 :); have q138 := (fun (q68 : NSA.Obj.El q69) (q70 : Reidx q43.stage) (q71 : (i : ShelfModel.Sample) → q2 (q28.run
          (q43.run (q70.run i))) × q5 (q28.run (q43.run (q70.run i))) × Fin (q8 (q28.run (q43.run (q70.run i)))) → q10 (q28.run (q43.run (q70.run i))) × ((q12 (q28.run (q43.run (q70.run i))) → ℝ) → ℤ)) (q72 : Rep q70.stage q68 q71) =>
          have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R.U _ (fun i => q2 (q28.run (q43.run (q70.run i)))) (@Transfer.Prog.models_empty q70.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q28) q43) q70) :);
          have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T.U _ (fun i => q5 (q28.run (q43.run (q70.run i)))) (@Transfer.Prog.models_empty q70.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q28) q43) q70) :);
          have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Clock.Time c) _ (fun i => Fin (q8 (q28.run (q43.run (q70.run i))))) q74 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty q70.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q9 q28) q43) q70))) :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q75 :); have q77 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ q52 _ (fun i => q5 (q28.run (q43.run (q70.run i))) × Fin (q8 (q28.run (q43.run (q70.run i))))) q73 q76 :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q77 :); have q95 := (Rep.reidx
          (Rep.reidx (Rep.reidx q13 q28) q43) q70 :); have q102 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q28) q43) q70 :);
          have q136 : (∀ (q79 : NSA.Obj.El q55) (q80 : Reidx q70.stage) (q81 : (i : ShelfModel.Sample) → q2 (q28.run (q43.run (q70.run (q80.run i)))) × q5 (q28.run (q43.run (q70.run (q80.run i)))) × Fin (q8 (q28.run (q43.run (q70.run
            (q80.run i)))))), Rep q80.stage (α := fun (i : ShelfModel.Sample) => q2 (q28.run (q43.run (q70.run (q80.run i)))) × q5 (q28.run (q43.run (q70.run (q80.run i)))) × Fin (q8 (q28.run (q43.run (q70.run
            (q80.run i)))))) q79 q81 → Transfer.Tr q80.stage (ieval q68 q79 = reverb (ieval T.read (ifst (isnd q79))) (ieval R.read (ifst q79)) (isnd (isnd q79))) fun (i : ShelfModel.Sample) => Eq (α := (Sigma.mk (β := fun
            (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type))) => ρ.fst (β := fun
            (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type)).fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd
            (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type))
            (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Type) (Sigma.mk (β := fun (ρ : Unit) => Type) () (q2 (q28.run (q43.run (q70.run (q80.run i)))) × q5 (q28.run (q43.run (q70.run (q80.run i)))) × Fin (q8 (q28.run (q43.run (q70.run
            (q80.run i))))))) (q10 (q28.run (q43.run (q70.run (q80.run i)))) × ((q12 (q28.run (q43.run (q70.run (q80.run i)))) → ℝ) → ℤ))) (q71 (q80.run i))) (q81 i)).1.1.2) ((Sigma.mk (β := fun
            (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type))) => ρ.fst (β := fun
            (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type)).fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd
            (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type))
            (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Type) (Sigma.mk (β := fun (ρ : Unit) => Type) () (q2 (q28.run (q43.run (q70.run (q80.run i)))) × q5 (q28.run (q43.run (q70.run (q80.run i)))) × Fin (q8 (q28.run (q43.run (q70.run
            (q80.run i))))))) (q10 (q28.run (q43.run (q70.run (q80.run i)))) × ((q12 (q28.run (q43.run (q70.run (q80.run i)))) → ℝ) → ℤ))) (q71 (q80.run i))) (q81 i) : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst (β := fun
            (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type))) × ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) =>
            Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type)).fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type)).1.2 (Sigma.mk (β := fun
            (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type))) => ρ.fst (β := fun
            (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type)).fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd
            (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type))
            (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Type) (Sigma.mk (β := fun (ρ : Unit) => Type) () (q2 (q28.run (q43.run (q70.run (q80.run i)))) × q5 (q28.run (q43.run (q70.run (q80.run i)))) × Fin (q8 (q28.run (q43.run (q70.run
            (q80.run i))))))) (q10 (q28.run (q43.run (q70.run (q80.run i)))) × ((q12 (q28.run (q43.run (q70.run (q80.run i)))) → ℝ) → ℤ))) (q71 (q80.run i))) (q81 i)).2) ((Sigma.mk (β := fun
            (ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) =>
            Type) → ℝ) → ℤ)) × ℕ) × Fin (ρ.snd (β := fun (x : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) => ℕ))) => ((ρ.fst (β := fun (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) =>
            Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) × ℕ) => Fin (ρ.snd (β := fun (x : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun
            (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) => ℕ))).fst (β := fun (x : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd
            (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) => ℕ).fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd
            (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)).snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℕ) × ((ρ.fst (β := fun
            (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) × ℕ) => Fin
            (ρ.snd (β := fun (x : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) =>
            Type) → ℝ) → ℤ)) => ℕ))).fst (β := fun (x : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) => ℕ).fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)).snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℕ)) (Sigma.mk (β := fun (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) × ℕ) => Fin (ρ.snd (β := fun
            (x : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) => ℕ))) (Sigma.mk
            (β := fun (x : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) => ℕ)
            (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ))
            (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q10 (q28.run (q43.run (q70.run (q80.run i)))))) (q12 (q28.run (q43.run (q70.run (q80.run i)))))) (q29 (q43.run
            (q70.run (q80.run i))) (q81 i).2.1)) (q8 (q28.run (q43.run (q70.run (q80.run i)))))) (q81 i).2.2) (q44 (q70.run (q80.run i)) (q81 i).1)).1.1.1.2.1, fun (y : (Sigma.mk (β := fun
            (ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) =>
            Type) → ℝ) → ℤ)) × ℕ) × Fin (ρ.snd (β := fun (x : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) => ℕ))) => ((ρ.fst (β := fun (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) =>
            Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) × ℕ) => Fin (ρ.snd (β := fun (x : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun
            (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) => ℕ))).fst (β := fun (x : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd
            (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) => ℕ).fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd
            (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)).snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℕ) × ((ρ.fst (β := fun
            (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) × ℕ) => Fin
            (ρ.snd (β := fun (x : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) =>
            Type) → ℝ) → ℤ)) => ℕ))).fst (β := fun (x : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) => ℕ).fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)).snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℕ)) (Sigma.mk (β := fun (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) × ℕ) => Fin (ρ.snd (β := fun
            (x : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) => ℕ))) (Sigma.mk
            (β := fun (x : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) => ℕ)
            (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ))
            (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q10 (q28.run (q43.run (q70.run (q80.run i)))))) (q12 (q28.run (q43.run (q70.run (q80.run i)))))) (q29 (q43.run
            (q70.run (q80.run i))) (q81 i).2.1)) (q8 (q28.run (q43.run (q70.run (q80.run i)))))) (q81 i).2.2) (q44 (q70.run (q80.run i)) (q81 i).1)).1.1.1.1.2 → ℝ) => (Sigma.mk (β := fun
            (ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) =>
            Type) → ℝ) → ℤ)) × ℕ) × Fin (ρ.snd (β := fun (x : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) => ℕ))) => ((ρ.fst (β := fun (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) =>
            Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) × ℕ) => Fin (ρ.snd (β := fun (x : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun
            (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) => ℕ))).fst (β := fun (x : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd
            (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) => ℕ).fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd
            (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)).snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℕ) × ((ρ.fst (β := fun
            (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) × ℕ) => Fin
            (ρ.snd (β := fun (x : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) =>
            Type) → ℝ) → ℤ)) => ℕ))).fst (β := fun (x : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) => ℕ).fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)).snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℕ)) (Sigma.mk (β := fun (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) × ℕ) => Fin (ρ.snd (β := fun
            (x : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) => ℕ))) (Sigma.mk
            (β := fun (x : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) => ℕ)
            (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ))
            (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q10 (q28.run (q43.run (q70.run (q80.run i)))))) (q12 (q28.run (q43.run (q70.run (q80.run i)))))) (q29 (q43.run
            (q70.run (q80.run i))) (q81 i).2.1)) (q8 (q28.run (q43.run (q70.run (q80.run i)))))) (q81 i).2.2) (q44 (q70.run (q80.run i)) (q81 i).1)).1.1.1.2.2 y + HMul.hMul (α := ℤ) (Nat.cast (Fin.val (n := (Sigma.mk (β := fun
            (ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) =>
            Type) → ℝ) → ℤ)) × ℕ) × Fin (ρ.snd (β := fun (x : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) => ℕ))) => ((ρ.fst (β := fun (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) =>
            Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) × ℕ) => Fin (ρ.snd (β := fun (x : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun
            (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) => ℕ))).fst (β := fun (x : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd
            (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) => ℕ).fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd
            (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)).snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℕ) × ((ρ.fst (β := fun
            (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) × ℕ) => Fin
            (ρ.snd (β := fun (x : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) =>
            Type) → ℝ) → ℤ)) => ℕ))).fst (β := fun (x : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) => ℕ).fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)).snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℕ)) (Sigma.mk (β := fun (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) × ℕ) => Fin (ρ.snd (β := fun
            (x : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) => ℕ))) (Sigma.mk
            (β := fun (x : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) => ℕ)
            (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ))
            (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q10 (q28.run (q43.run (q70.run (q80.run i)))))) (q12 (q28.run (q43.run (q70.run (q80.run i)))))) (q29 (q43.run
            (q70.run (q80.run i))) (q81 i).2.1)) (q8 (q28.run (q43.run (q70.run (q80.run i)))))) (q81 i).2.2) (q44 (q70.run (q80.run i)) (q81 i).1)).1.1.2) (Sigma.mk (β := fun (ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst
            (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) × ℕ) × Fin (ρ.snd (β := fun
            (x : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) => ℕ))) =>
            ((ρ.fst (β := fun (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) =>
            Type) → ℝ) → ℤ)) × ℕ) => Fin (ρ.snd (β := fun (x : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) => ℕ))).fst (β := fun (x : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd
            (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) => ℕ).fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd
            (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)).snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℕ) × ((ρ.fst (β := fun (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) × ℕ) => Fin (ρ.snd (β := fun
            (x : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) => ℕ))).fst
            (β := fun (x : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) =>
            ℕ).fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)).snd
            (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℕ)) (Sigma.mk (β := fun (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) =>
            Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) × ℕ) => Fin (ρ.snd (β := fun (x : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun
            (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) => ℕ))) (Sigma.mk (β := fun (x : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd
            (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) => ℕ) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) =>
            Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit
            (q10 (q28.run (q43.run (q70.run (q80.run i)))))) (q12 (q28.run (q43.run (q70.run (q80.run i)))))) (q29 (q43.run (q70.run (q80.run i))) (q81 i).2.1)) (q8 (q28.run (q43.run (q70.run (q80.run i)))))) (q81 i).2.2) (q44 (q70.run
            (q80.run i)) (q81 i).1)).1.2)) (Nat.cast ((Sigma.mk (β := fun (ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd
            (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) × ℕ) × Fin (ρ.snd (β := fun (x : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) =>
            Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) => ℕ))) => ((ρ.fst (β := fun (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun
            (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) × ℕ) => Fin (ρ.snd (β := fun (x : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) =>
            Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) => ℕ))).fst (β := fun (x : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) => ℕ).fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)).snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℕ) × ((ρ.fst (β := fun
            (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) × ℕ) => Fin
            (ρ.snd (β := fun (x : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) =>
            Type) → ℝ) → ℤ)) => ℕ))).fst (β := fun (x : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) => ℕ).fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)).snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℕ)) (Sigma.mk (β := fun (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) × ℕ) => Fin (ρ.snd (β := fun
            (x : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) => ℕ))) (Sigma.mk
            (β := fun (x : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ)) => ℕ)
            (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ((ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) → ℝ) → ℤ))
            (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q10 (q28.run (q43.run (q70.run (q80.run i)))))) (q12 (q28.run (q43.run (q70.run (q80.run i)))))) (q29 (q43.run
            (q70.run (q80.run i))) (q81 i).2.1)) (q8 (q28.run (q43.run (q70.run (q80.run i)))))) (q81 i).2.2) (q44 (q70.run (q80.run i)) (q81 i).1)).2.2 y)))) := (fun (q79 : NSA.Obj.El q55) (q80 : Reidx q70.stage)
          (q81 : (i : ShelfModel.Sample) → q2 (q28.run (q43.run (q70.run (q80.run i)))) × q5 (q28.run (q43.run (q70.run (q80.run i)))) × Fin (q8 (q28.run (q43.run (q70.run (q80.run i)))))) (q82 : Rep q80.stage q79 q81) =>
          have q83 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q9 q28) q43) q70) q80 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.N c) _ (fun i => q8 (q28.run (q43.run (q70.run (q80.run i)))))
          (@Transfer.Prog.models_empty q80.stage) q83 :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q84 :); have q86 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q28) q43) q70) q80 :);
          have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T.U _ (fun i => q5 (q28.run (q43.run (q70.run (q80.run i))))) (@Transfer.Prog.models_empty q80.stage) q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ (Clock.Time c) _ (fun i => Fin (q8 (q28.run (q43.run (q70.run (q80.run i)))))) q87 q85 :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q88 :); have q90 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q28) q43) q70) q80 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R.U _ (fun i => q2 (q28.run (q43.run (q70.run (q80.run i))))) (@Transfer.Prog.models_empty q80.stage) q90 :);
          have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q52 _ (fun i => q5 (q28.run (q43.run (q70.run (q80.run i)))) × Fin (q8 (q28.run (q43.run (q70.run (q80.run i)))))) q91 q89 :); have q93 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 × ρ.2) _ _ q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q55 _ (fun i => q2 (q28.run (q43.run (q70.run (q80.run i)))) × q5 (q28.run (q43.run (q70.run (q80.run i)))) × Fin (q8 (q28.run
          (q43.run (q70.run (q80.run i)))))) (@Transfer.Prog.models_empty q80.stage) q93 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q12 (q28.run (q43.run (q70.run (q80.run i)))))
          (@Transfer.Prog.models_empty q80.stage) (Rep.reidx q95 q80) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q96 (@Transfer.tr_std q80.stage Type ℝ) :);
          have q98 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => q12 (q28.run (q43.run (q70.run (q80.run i)))) → ℝ)
          (@Transfer.Prog.models_empty q80.stage) q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q99 (@Transfer.tr_std q80.stage Type ℤ) :); have q101 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 → ρ.2) _ _ q100 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D _ (fun i => q10 (q28.run (q43.run (q70.run (q80.run i))))) (@Transfer.Prog.models_empty q80.stage) (Rep.reidx q102 q80) :);
          have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q23 _ (fun i => (q12 (q28.run (q43.run (q70.run (q80.run i)))) → ℝ) → ℤ) q103 q101 :); have q105 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q104 :);
          have q106 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => q10 (q28.run (q43.run (q70.run (q80.run i)))) × ((q12 (q28.run (q43.run (q70.run (q80.run i)))) → ℝ) → ℤ)) q94 q105 :);
          have q107 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q69 _ q68 _ (fun i => q71 (q80.run i)) q106 (@Rep.reidx _ q69 _ q68 q71 q72 q80) :); have q108 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) q55 _ q79 _ q81 q107 q82 :); have q109 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q55 q7 q68 q79) _ q108 :); let q110 := (ieval T.read (ifst (isnd q79)) :); let q111 := (ieval R.read (ifst q79) :);
          have q112 := (@reverb._proof_1 G I D c q110 q111 (isnd (isnd q79)) :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => q10 (q28.run (q43.run (q70.run (q80.run i)))) × ((q12 (q28.run (q43.run (q70.run
          (q80.run i)))) → ℝ) → ℤ)) q87 q105 :); have q114 := (Rep.reidx (@Rep.reidx _ _ _ T.read _ (@Rep.reidx _ _ _ T.read q29 q30 q43) q70) q80 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr T.U q7) _ T.read _
          (fun i => q29 (q43.run (q70.run (q80.run i)))) q113 q114 :); have q116 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 R.U q52 q79) _ (@Transfer.Prog.models_push _ _ _ q55 _ q79 _ q81 q92 q82) :);
          have q117 := (@Transfer.Prog.models_push q80.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) q52 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q4 Transfer.Prog.empty T.U) (Clock.Time c)) (isnd q79) (fun i => ⟨⟨PUnit.unit, q5 (q28.run (q43.run (q70.run (q80.run i))))⟩, Fin (q8 (q28.run (q43.run (q70.run (q80.run i)))))⟩) (fun i => (q81 i).2) q88 q116 :);
          have q118 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 T.U (Clock.Time c) (isnd q79)) _ q117 :); have q119 := (@Transfer.Prog.models_push q80.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ =>
          ρ.1.1.2) T.U (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr T.U q7) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q4 Transfer.Prog.empty T.U) q7) T.read) (ifst (isnd q79)) (fun i => ⟨⟨⟨PUnit.unit, q5 (q28.run (q43.run (q70.run (q80.run i))))⟩, q10 (q28.run (q43.run (q70.run (q80.run i)))) × ((q12 (q28.run (q43.run (q70.run
          (q80.run i)))) → ℝ) → ℤ)⟩, q29 (q43.run (q70.run (q80.run i)))⟩) (fun i => (q81 i).2.1) q115 q118 :); have q120 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 T.U q7 T.read (ifst (isnd q79))) _ q119 :);
          have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q12 (q28.run (q43.run (q70.run (q80.run i))))) q103 (Rep.reidx q95 q80) :); have q122 := (@Transfer.Prog.models_push q80.stage
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D) I) q110 (fun i =>
          ⟨⟨PUnit.unit, q10 (q28.run (q43.run (q70.run (q80.run i))))⟩, q12 (q28.run (q43.run (q70.run (q80.run i))))⟩) (fun i => q29 (q43.run (q70.run (q80.run i))) (q81 i).2.1) q121 q120 :); have q123 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ (Clock.N c) _ (fun i => q8 (q28.run (q43.run (q70.run (q80.run i))))) q122 q83 :); have q124 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 T.U (Clock.Time c) (isnd q79)) _ q117 :);
          have q125 := (@Transfer.Prog.models_push q80.stage ((_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) × ℕ) (fun ρ => Fin ρ.2) (Clock.Time c) (Transfer.Prog.push
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) q7 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D) I) q110) (Clock.N c)) (isnd (isnd q79)) (fun i => ⟨⟨⟨⟨PUnit.unit, q10 (q28.run (q43.run (q70.run
          (q80.run i))))⟩, q12 (q28.run (q43.run (q70.run (q80.run i))))⟩, q29 (q43.run (q70.run (q80.run i))) (q81 i).2.1⟩, q8 (q28.run (q43.run (q70.run (q80.run i))))⟩) (fun i => (q81 i).2.2) q123 q124 :);
          have q126 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Meter I) _ (fun i => (q12 (q28.run (q43.run (q70.run (q80.run i)))) → ℝ) → ℕ) (@Transfer.Prog.models_empty q80.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q80.stage) q98) (@Transfer.tr_std _ Type ℕ))) :); have q127 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ (Meter I) _ (fun i => (q12 (q28.run (q43.run (q70.run (q80.run i)))) → ℝ) → ℕ) q126 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q80.stage) q98) (@Transfer.tr_std _ Type ℕ))) :); have q128 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q127 :); have q129 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ (Ray I) _ (fun i => ((q12 (q28.run (q43.run (q70.run (q80.run i)))) → ℝ) → ℕ) × ((q12 (q28.run (q43.run (q70.run (q80.run i)))) → ℝ) → ℕ)) q91 q128 :); have q130 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 → ρ.2) (Arr R.U (Ray I)) _ R.read _ (fun i => q44 (q70.run (q80.run i))) q129 (@Rep.reidx _ _ _ R.read _ (@Rep.reidx _ _ _ R.read q44 q45 q70) q80) :); have q131 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ifst._proof_1 R.U q52 q79) _ (@Transfer.Prog.models_push _ _ _ q55 _ q79 _ q81 q92 q82) :); have q132 := (@Transfer.Prog.models_push q80.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) R.U
          (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr R.U (Ray I)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q4 Transfer.Prog.empty R.U) (Ray I)) R.read) (ifst q79) (fun i => ⟨⟨⟨PUnit.unit, q2 (q28.run (q43.run (q70.run (q80.run i))))⟩, ((q12 (q28.run (q43.run (q70.run (q80.run i)))) → ℝ) → ℕ) × ((q12 (q28.run (q43.run (q70.run
          (q80.run i)))) → ℝ) → ℕ)⟩, q44 (q70.run (q80.run i))⟩) (fun i => (q81 i).1) q130 q131 :); have q133 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 R.U (Ray I) R.read (ifst q79)) _ q132 :);
          have q134 := (@Transfer.Prog.models_push q80.stage ((ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) × ℕ) × Fin ρ.2) (fun ρ => ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ)) (Ray I)
          (Transfer.Prog.push ((_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) × ℕ) (fun ρ => Fin ρ.2) (Clock.Time c) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ((ρ.2 → ℝ) → ℤ))
          (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q4 Transfer.Prog.empty D) I) q110) (Clock.N c)) (isnd (isnd q79))) q111 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q10 (q28.run (q43.run (q70.run (q80.run i))))⟩, q12 (q28.run (q43.run (q70.run (q80.run i))))⟩, q29 (q43.run (q70.run
          (q80.run i))) (q81 i).2.1⟩, q8 (q28.run (q43.run (q70.run (q80.run i))))⟩, (q81 i).2.2⟩) (fun i => q44 (q70.run (q80.run i)) (q81 i).1) q125 q133 :); (Transfer.tr_eq _ _ (ieval q68 q79) (reverb q110 q111 (isnd
          (isnd q79))) _ _ q109 (Transfer.Prog.rep_read _ _ _ _ _ q112 _ q134) :) :); (@Transfer.tr_all q70.stage q55 (fun i => q2 (q28.run (q43.run (q70.run i))) × q5 (q28.run (q43.run (q70.run i))) × Fin (q8 (q28.run (q43.run
          (q70.run i))))) (fun s => ieval q68 s = reverb (ieval T.read (ifst (isnd s))) (ieval R.read (ifst s)) (isnd (isnd s))) (fun i s => q71 i s = ((q29 (q43.run (q70.run i)) s.2.1).1, fun y => (q29 (q43.run
          (q70.run i)) s.2.1).2 y + Nat.cast s.2.2.val * Nat.cast ((q44 (q70.run i) s.1).2 y))) q78 q136 :) :); have q139 := (@Transfer.tr_ex q43.stage q69 (fun i => q2 (q28.run (q43.run i)) × q5 (q28.run (q43.run i)) × Fin (q8 (q28.run
          (q43.run i))) → q10 (q28.run (q43.run i)) × ((q12 (q28.run (q43.run i)) → ℝ) → ℤ)) (fun w => ∀ (s : NSA.Obj.El q55), ieval w s = reverb (ieval T.read (ifst (isnd s))) (ieval R.read (ifst s)) (isnd (isnd s))) (fun i w => ∀ (s : q2
          (q28.run (q43.run i)) × q5 (q28.run (q43.run i)) × Fin (q8 (q28.run (q43.run i)))), w s = ((q29 (q43.run i) s.2.1).1, fun y => (q29 (q43.run i) s.2.1).2 y + Nat.cast s.2.2.val * Nat.cast ((q44 i s.1).2 y))) q67 q138 :);
          have q143 : (∀ (q140 : ShelfModel.Sample), ∃ (w : q2 (q28.run (q43.run q140)) × q5 (q28.run (q43.run q140)) × Fin (q8 (q28.run (q43.run q140))) → q10 (q28.run (q43.run q140)) × ((q12 (q28.run (q43.run q140)) → ℝ) → ℤ)), ∀ (s : q2
            (q28.run (q43.run q140)) × q5 (q28.run (q43.run q140)) × Fin (q8 (q28.run (q43.run q140)))), w s = ((q29 (q43.run q140) s.2.1).1, fun (y : q12 (q28.run (q43.run q140)) → ℝ) => (q29
            (q43.run q140) s.2.1).2 y + Nat.cast s.2.2.val * Nat.cast ((q44 q140 s.1).2 y))) := (fun (q140 : ShelfModel.Sample) => let q141 := (q28.run (q43.run q140) :); (@q0 (q2 q141) (q5 q141) (q8 q141) (q10 q141) (q12 q141) (q29
          (q43.run q140)) (q44 q140) :) :); (Transfer.doneBase q43.stage _ (Transfer.finish _ _ q139 q143) :) :); (Transfer.discharge _ _ (Arr R.U (Ray I)) _ _ q42 q145 :) :); (Transfer.discharge _ _ (Arr T.U q7) _ _ q27 q147 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q148 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q150 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q1 Type ℕ) q152 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q154 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q156 :)
        exact Transfer.doneClose _ _ q158); clear I D push T R pose; intro capture capture capture D I capture capture); exact ⟨_,fun _ => rfl⟩
  refine ⟨⟨_,R.slim.prod (T.slim.prod (tiny_N c).slim),w⟩, ?_⟩
  intro X Z r p h L F oak
  simp only [Rig.mark,r.spin_tr]
  rw [ravg_pair (hf := by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_fill J) (legal_auto X J)) (legal_auto Z J)) (Plot.app (Rig.legal_eval r J) (Plot.app (legal_ieval_const w J) ‹Plot x›)))
                            (legal_auto F J)) _]
  (suffices q0 : ∀ (i : NSA.Obj.El R.U), @AlmostLE (Scale.R G) _ _ (Clock.d c) (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (Scale.res G p * Flag.tr F) (@ravg G (ProdObj T.U (HFin (Clock.N c))) instHFiniteOfTestable _ (fun
     (j : NSA.Obj.El (ProdObj T.U (HFin (Clock.N c)))) => @fill G kx C X Z (@Rig.eval G kx C c X Z I D r (@ieval (ProdObj R.U (ProdObj T.U (HFin (Clock.N c)))) (Play I D) w (ipair i j))) F))) (@HSub.hSub (Scale.R G) (Scale.R G)
     (Scale.R G) _ (Scale.res G p * Flag.tr F) (@ravg G T.U (Rig.mark._proof_1 T) (Rig.mark._proof_2 T) (fun z => fill (Rig.eval r (ieval T.read z)) (Rig.spin r (ieval R.read i) F)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @instHFiniteOfTestable _ (@instTestableU G c (Ray I) R)
      have q2 := @instNonemptyElU G c (Ray I) R
      let q3 := HDist.measure (HDist.unif R.U)
      have q4 := @HMeasure.slim_of_testable _ q3 (@instTestableU G c (Ray I) R)
      have q5 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q4) (Scale.res G p * Flag.tr F) rfl
      let q9 : (Space.{1}) := internalSpace Dyn
      let q10 := ProdObj T.U (HFin (Clock.N c))
      have q13 := @Scale.Small.testable _ _ (@Clock.small_Time G c)
      have q14 := @testable_prod _ _ (@instTestableU G c (Play I D) T) q13
      have q20 := @instNonemptyElProdObj _ _ (@instNonemptyElU G c (Play I D) T) (@Clock.instNonemptyElTime G c)
      have q33 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
      let q42 := Space.witness q9
      have q44 := fun (q6 : Probe) (q7 : NSA.Obj.El q6.obj → NSA.Obj.El R.U) (q8 : Plot q7) => have q11 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) q10 q6 :); have q15 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
        (@legal_ravg.{0} G q6) q11) (fun (q12 : NSA.Obj.El q6.obj) => q14) (@plot_proof q6 _ (fun (q12 : NSA.Obj.El q6.obj) => q14)) :); have q17 := (fun (q16 : NSA.Obj.El q6.obj) => @instHFiniteOfTestable _ q14 :);
        have q18 := (@Plot.app _ _ _ _ _ _ _ _ q15 q17 (@plot_proof q6 _ q17) :); have q21 := (@Plot.app _ _ _ _ _ _ _ _ q18 (fun (q19 : NSA.Obj.El q6.obj) => q20) (@plot_proof q6 _ (fun (q19 : NSA.Obj.El q6.obj) => q20)) :);
        have q41 := (fun (q22 : Probe) (q23 : NSA.Obj.El (Arr q22.obj q6.obj)) (q24 : NSA.Obj.El q22.obj → NSA.Obj.El q10) (q25 : Plot q24) => have q26 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) X q22 :);
        have q27 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) Z q22 :); have q28 := (Plot.app (Plot.app (@legal_fill G kx C q22) q26) q27 :); have q29 := (@legal_ieval_const (ProdObj R.U q10) (Play I D) w q22 :); have q32 := (fun
        (q30 : NSA.Obj.El q22.obj) => @ipair._proof_1 R.U q10 (q7 (ieval q23 q30)) (q24 q30) :); have q34 := (@legal_auto _ _ _ q33 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty R.U) q10) q22 :); have q35 := (Plot.app (@legal_ieval_const q22.obj q6.obj q23 q22) (plot_id q22) :); have q36 := (Transfer.Prog.plot_push _
        (fun ρ => ρ.1.2) q34 (Plot.app (Plot.asLegal q8 q22) q35) :); have q37 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q36 q25 :); have q38 := (@Plot.app _ _ _ _ _ _ _ _ q29 (fun i => ipair (q7 (ieval q23 i)) (q24 i))
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q32 q37) :); have q39 := (Plot.app (@Rig.legal_eval G kx C c X Z I D r q22) q38 :); have q40 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C X) F q22 :); (Plot.app (Plot.app q28 q39) q40 :) :);
        have q43 := (@plot_fun q6 (fun i => NSA.Obj.El q10) (fun i x => Scale.R G) q9 q42 (fun i => instLawElInternalSpaceDyn q10) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => fill (Rig.eval r (ieval w (ipair
        (q7 i) j))) F) q41 :); (Plot.app q21 q43 :)
      have q45 := @instHFiniteOfTestable _ q14
      have q46 := @legal_fun (NSA.Obj.El R.U) (fun x => Scale.R G) q9 q42 (instLawElInternalSpaceDyn R.U) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun j => fill (Rig.eval r (ieval w (ipair i j))) F) q44
      have q47 := @instModMassMeasure R.U G (HDist.unif R.U)
      have q48 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El R.U) ravg (instSummatorRElReval q3) (fun i => ravg fun j => fill (Rig.eval r (ieval w (ipair i j))) F) q46
      have q58 := @instHFiniteOfTestable _ (@instTestableU G c (Play I D) T)
      have q80 := fun (q49 : Probe) (q50 : NSA.Obj.El q49.obj → NSA.Obj.El R.U) (q51 : Plot q50) => have q52 := (@legal_auto _ _ _ (Scale.instAllLegalR G) (Scale.res G p * Flag.tr F) q49 :); have q53 := (@legal_auto _ _ _
        (NSA.instAllLegalEl (GermKit.U.standard Type)) T.U q49 :); have q55 := (fun (q54 : NSA.Obj.El q49.obj) => @instTestableU G c (Play I D) T :); have q56 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q49) q53) q55
        (plot_proof q55) :); have q59 := (plot_proof (fun (q57 : NSA.Obj.El q49.obj) => q58) :); have q60 := (@Plot.app _ _ _ _ _ _ _ _ q56 (fun (q57 : NSA.Obj.El q49.obj) => q58) q59 :); have q62 := (fun (q61 : NSA.Obj.El q49.obj) =>
        @instNonemptyElU G c (Play I D) T :); have q63 := (@Plot.app _ _ _ _ _ _ _ _ q60 q62 (plot_proof q62) :); have q77 := (fun (q64 : Probe) (q65 : NSA.Obj.El (Arr q64.obj q49.obj)) (q66 : NSA.Obj.El q64.obj → NSA.Obj.El T.U)
        (q67 : Plot q66) => have q68 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) X q64 :); have q69 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) Z q64 :); have q70 := (Plot.app (Plot.app (@legal_fill G kx C q64) q68) q69 :);
        have q71 := (Plot.app (@legal_ieval_const T.U (Play I D) T.read q64) q67 :); have q72 := (Plot.app (@Rig.legal_eval G kx C c X Z I D r q64) q71 :); have q73 := (Plot.app (@legal_ieval_const q64.obj q49.obj q65 q64) (plot_id q64) :);
        have q74 := (Plot.app (@legal_ieval_const R.U (Ray I) R.read q64) (Plot.app (Plot.asLegal q51 q64) q73) :); have q75 := (Plot.app (@Rig.legal_spin G kx C I D X Z c r q64) q74 :); have q76 := (@legal_auto _ _ _
        (@Flag.instAllLegal G kx C X) F q64 :); (Plot.app (Plot.app q70 q72) (Plot.app q75 q76) :) :); have q78 := (@plot_fun q49 (fun i => NSA.Obj.El T.U) (fun i x => Scale.R G) q9 q42 (fun i => instLawElInternalSpaceDyn T.U) (fun i x =>
        Scale.instLawRWitnessInternalSpaceDyn G) (fun i z => fill (Rig.eval r (ieval T.read z)) (Rig.spin r (ieval R.read (q50 i)) F)) q77 :); (Plot.app (Plot.app (@Scale.legal_sub G q49) q52) (Plot.app q63 q78) :)
      have q81 := @instNonemptyElU G c (Play I D) T
      have q82 := @legal_fun (NSA.Obj.El R.U) (fun x => Scale.R G) q9 q42 (instLawElInternalSpaceDyn R.U) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Scale.res G p * Flag.tr F - ravg fun z => fill (Rig.eval r
        (ieval T.read z)) (Rig.spin r (ieval R.read i) F)) q80
      have q83 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El R.U) ravg (instSummatorRElReval q3) (fun i => Scale.res G p * Flag.tr F - ravg fun z => fill (Rig.eval r (ieval T.read z)) (Rig.spin r (ieval R.read i) F)) q82
      have q84 := @Grow.refl (Scale.R G) Scale.instFieldR Scale.instLinearOrderR (Clock.d c) 1
      have q85 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q4 q47 _ (@instSupportSupp R.U q3)
      have q86 := @Scale.instIsStrictOrderedRingR G
      have q87 := @instDisplayRElRexpectOfNat _ G _ q4
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostLEOfDisplay ravg false (Clock.d c)) _ _ _ _ (Sums.sub _ q5 q48) q83 q84 q0)); intro i
  rw [ravg_pair (hf := by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_fill J) (legal_auto X J)) (legal_auto Z J)) (Plot.app (Rig.legal_eval r J) (Plot.app (legal_ieval_const w J)
                            (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push
                            ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) R.U (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                            (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty R.U) (T.U ×ᵢ HFin (Clock.N c))) i) J) ‹Plot x›))))) (legal_auto F J)) _]
  (suffices q0 : ∀ (x25 : NSA.Obj.El T.U), @AlmostLE (Scale.R G) _ _ (Clock.d c) (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (Scale.res G p * Flag.tr F) (@ravg G (HFin (Clock.N c)) instHFiniteOfTestable _ (fun (j : NSA.Obj.El (HFin
     (Clock.N c))) => @fill G kx C X Z (@Rig.eval G kx C c X Z I D r (@ieval (ProdObj R.U (ProdObj T.U (HFin (Clock.N c)))) (Play I D) w (ipair i (ipair x25 j)))) F))) (Scale.res G p * Flag.tr F - fill (Rig.eval r (ieval T.read x25))
     (Rig.spin r (ieval R.read i) F)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @instHFiniteOfTestable _ (@instTestableU G c (Play I D) T)
      have q2 := @instNonemptyElU G c (Play I D) T
      let q3 := HDist.measure (HDist.unif T.U)
      have q4 := @HMeasure.slim_of_testable _ q3 (@instTestableU G c (Play I D) T)
      have q5 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q4) (Scale.res G p * Flag.tr F) rfl
      have q11 := @Scale.Small.testable _ _ (@Clock.small_Time G c)
      let q27 := ProdObj T.U (HFin (Clock.N c))
      have q32 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)))
      have q37 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
      let q47 : (Space.{1}) := Space.witness (internalSpace Dyn)
      have q49 := fun (q6 : Probe) (q7 : NSA.Obj.El q6.obj → NSA.Obj.El T.U) (q8 : Plot q7) => have q9 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (HFin (Clock.N c)) q6 :); have q12 := (plot_proof (fun
        (q10 : NSA.Obj.El q6.obj) => q11) :); have q13 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q6) q9) (fun (q10 : NSA.Obj.El q6.obj) => q11) q12 :); have q15 := (fun (q14 : NSA.Obj.El q6.obj) =>
        @instHFiniteOfTestable _ q11 :); have q16 := (@Plot.app _ _ _ _ _ _ _ _ q13 q15 (plot_proof q15) :); have q18 := (fun (q17 : NSA.Obj.El q6.obj) => @Clock.instNonemptyElTime G c :); have q19 := (@Plot.app _ _ _ _ _ _ _ _ q16 q18
        (plot_proof q18) :); have q46 := (fun (q20 : Probe) (q21 : NSA.Obj.El (Arr q20.obj q6.obj)) (q22 : NSA.Obj.El q20.obj → NSA.Obj.El (HFin (Clock.N c))) (q23 : Plot q22) => have q24 := (@legal_auto _ _ _
        (@Obj.instAllLegal G kx C) X q20 :); have q25 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) Z q20 :); have q26 := (Plot.app (Plot.app (@legal_fill G kx C q20) q24) q25 :); have q28 := (@legal_ieval_const (ProdObj R.U q27)
        (Play I D) w q20 :); have q31 := (fun (q29 : NSA.Obj.El q20.obj) => @ipair._proof_1 R.U q27 i (ipair (q7 (ieval q21 q29)) (q22 q29)) :); have q33 := (@legal_auto _ _ _ q32 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => ρ.1.2) R.U (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty R.U) q27) i) q20 :);
        have q36 := (fun (q34 : NSA.Obj.El q20.obj) => @ipair._proof_1 T.U (HFin (Clock.N c)) (q7 (ieval q21 q34)) (q22 q34) :); have q38 := (@legal_auto _ _ _ q37 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty T.U) (HFin (Clock.N c))) q20 :); have q39 := (Plot.app (@legal_ieval_const q20.obj q6.obj q21 q20)
        (plot_id q20) :); have q40 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q38 (Plot.app (Plot.asLegal q8 q20) q39) :); have q41 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q40 q23 :); have q42 := (@Transfer.Prog.plot_push _ _
        (fun ρ => ρ.1.2) _ _ (fun i => ipair (q7 (ieval q21 i)) (q22 i)) q33 (@Transfer.Prog.plot_read _ _ _ _ _ _ q36 q41) :); have q43 := (@Plot.app _ _ _ _ _ _ _ _ q28 (fun i_1 => ipair i (ipair (q7 (ieval q21 i_1)) (q22 i_1)))
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q31 q42) :); have q44 := (Plot.app (@Rig.legal_eval G kx C c X Z I D r q20) q43 :); have q45 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C X) F q20 :); (Plot.app (Plot.app q26 q44) q45 :) :);
        have q48 := (@plot_fun q6 (fun i => NSA.Obj.El (HFin (Clock.N c))) (fun i x => Scale.R G) (internalSpace Dyn) q47 (fun i => instLawElInternalSpaceDyn (HFin (Clock.N c))) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G)
        (fun i_1 j => fill (Rig.eval r (ieval w (ipair i (ipair (q7 i_1) j)))) F) q46 :); (Plot.app q19 q48 :)
      have q50 := @instHFiniteOfTestable _ q11
      have q51 := @Clock.instNonemptyElTime G c
      have q52 := @legal_fun (NSA.Obj.El T.U) (fun x => Scale.R G) (internalSpace Dyn) q47 (instLawElInternalSpaceDyn T.U) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => ravg fun j => fill (Rig.eval r (ieval w (ipair i
        (ipair i_1 j)))) F) q49
      have q53 := @instModMassMeasure T.U G (HDist.unif T.U)
      have q54 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El T.U) ravg (instSummatorRElReval q3) (fun i_1 => ravg fun j => fill (Rig.eval r (ieval w (ipair i (ipair i_1 j)))) F) q52
      have q64 := fun (q55 : Probe) (q56 : NSA.Obj.El q55.obj → NSA.Obj.El T.U) (q57 : Plot q56) => have q58 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) X q55 :); have q59 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) Z q55 :);
        have q60 := (Plot.app (Plot.app (@legal_fill G kx C q55) q58) q59 :); have q61 := (Plot.app (@legal_ieval_const T.U (Play I D) T.read q55) q57 :); have q62 := (Plot.app (@Rig.legal_eval G kx C c X Z I D r q55) q61 :);
        have q63 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C X) (Rig.spin r (ieval R.read i) F) q55 :); (Plot.app (Plot.app q60 q62) q63 :)
      have q65 := @legal_fun (NSA.Obj.El T.U) (fun x => Scale.R G) (internalSpace Dyn) q47 (instLawElInternalSpaceDyn T.U) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => fill (Rig.eval r (ieval T.read i_1)) (Rig.spin r
        (ieval R.read i) F)) q64
      have q66 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El T.U) ravg (instSummatorRElReval q3) (fun i_1 => fill (Rig.eval r (ieval T.read i_1)) (Rig.spin r (ieval R.read i) F)) q65
      have q67 := @Grow.refl (Scale.R G) Scale.instFieldR Scale.instLinearOrderR (Clock.d c) 1
      have q68 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q4 q53 _ (@instSupportSupp T.U q3)
      have q69 := @Scale.instIsStrictOrderedRingR G
      have q70 := @instDisplayRElRexpectOfNat _ G _ q4
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostLEOfDisplay ravg false (Clock.d c)) _ _ _ _ (Sums.sub _ q5 q54) (Sums.sub _ q5 q66) q67 q0)); intro j
  simp only [e]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Scale.Small.testable _ _ (@Clock.small_Time G c)
   have q3 := @instHFiniteOfTestable _ q2
   have q4 := @Clock.instNonemptyElTime G c
   let q5 := Scale.res G p * Flag.tr F - ravg fun (j_1 : NSA.Obj.El (HFin (Clock.N c))) => fill (Rig.eval r (reverb (ieval T.read j) (ieval R.read i) j_1)) F
   let q6 := fill (Rig.eval r (ieval T.read j)) (Rig.spin r (ieval R.read i) F)
   let q7 := Scale.res G p * Flag.tr F - q6
   have q8 := @Rig.Laser.pay _ _ _ _ _ _ _ _ _ _ p _ h L _ (pose i) room (@Rig.Laser.vol _ kx C _ _ p I D X Z h r L mod) _ oak (ieval T.read j)
   have q9 := @Scale.instIsStrictOrderedRingR G
   let q10 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 }
   let q11 := Tropic.Step.one q10
   have q12 := instHFiniteHFin (Clock.N c)
   let q13 := max (q6 - ravg fun (z : NSA.Obj.El (Clock.Time c)) => fill (Rig.eval r (reverb (ieval T.read j) (ieval R.read i) z)) F) (OfNat.ofNat (nat_lit 0))
   have q14 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.res G (hnatCast (Clock.q c))) q11 q13) (@Iff.refl _) q8
   let q16 := q5 - q7
   let q17 := max q16 0
   let q18 := Tropic.Op.sub q10 q17 (Tropic.Step.zero q10)
   have q19 := Tropic.Op.subRow q10 (Scale.res G p * Flag.tr F) q6
   let q20 : (Tropic.Basis q10) := { base := nat_lit 27, env := Tropic.fork q10 (nat_lit 6) (Tropic.fork q10 (nat_lit 2) (Tropic.fork q10 (nat_lit 0) (fun (h : ℕ) => q13) (Tropic.fork q10 (nat_lit 1) (fun (h : ℕ) => q11) fun (h : ℕ) =>
                                       q17)) (Tropic.fork q10 (nat_lit 4) (Tropic.fork q10 (nat_lit 3) (fun (h : ℕ) => q18) fun (h : ℕ) => q5) (Tropic.fork q10 (nat_lit 5) (fun (h : ℕ) => ravg fun (j_1 : NSA.Obj.El (HFin (Clock.N c))) =>
                                       fill (Rig.eval r (reverb (ieval T.read j) (ieval R.read i) j_1)) F) fun (h : ℕ) => Scale.res G p * Flag.tr F))) (Tropic.fork q10 (nat_lit 9) (Tropic.fork q10 (nat_lit 7) (fun (h : ℕ) => q7)
     (Tropic.fork q10 (nat_lit 8) (fun (h : ℕ) => q6) fun (h : ℕ) => q16)) (Tropic.fork q10 (nat_lit 11) (Tropic.fork q10 (nat_lit 10) (fun (h : ℕ) => Tropic.Op.sub q10 q17 q16) fun (h : ℕ) => Tropic.Step.zero q10) (Tropic.fork q10
     (nat_lit 12) (fun (h : ℕ) => q6 - ravg fun (z : NSA.Obj.El (Clock.Time c)) => fill (Rig.eval r (reverb (ieval T.read j) (ieval R.read i) z)) F) fun (h : ℕ) => Tropic.Op.sub q10 q13 (q6 - ravg fun (z : NSA.Obj.El (Clock.Time c)) => fill
     (Rig.eval r (reverb (ieval T.read j) (ieval R.read i) z)) F)))) }
   have q21 := Tropic.spot_intro q10 q20 6 (Scale.res G p * Flag.tr F) 27 rfl rfl
   have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q20 7 q7 27 rfl rfl) _ _ (Tropic.spot_intro q10 q20 8 q6 27 rfl rfl) _ _ q21 q19
   have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q20 9 q16 27 rfl rfl) _ _ (Tropic.spot_intro q10 q20 7 q7 27 rfl rfl) _ _ (Tropic.spot_intro q10 q20 4 q5 27 rfl rfl) (Tropic.Op.subRow q10 q5 q7)
   have q24 := Tropic.Lin.rzPlus _ _ _ q22 _ (Tropic.Lin.rzNeg _ _ _ q23)
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 _ _ (@Tropic.Lin.radd q10 _ q5 _ (@Tropic.spot_intro q10 _ 4 q5 27 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 5 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 6 _ 27 rfl rfl)
     (@Tropic.Op.subRow q10 _ _))) _ q24
   have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 q20 _ _ (@Tropic.spot_intro q10 q20 10 _ 27 rfl rfl) q16 _ (Tropic.spot_intro q10 q20 9 q16 27 rfl rfl) q17 _ (@Tropic.spot_intro q10 q20 2 q17 27 rfl rfl)
     (@Tropic.Op.subRow q10 q17 q16)) _ (@Tropic.Lin.rzNeg q10 q20 _ (@Tropic.Lin.radd q10 q20 q18 _ (@Tropic.spot_intro q10 q20 3 q18 27 rfl rfl) _ _ (@Tropic.spot_intro q10 q20 11 _ 27 rfl rfl) q17 _
     (@Tropic.spot_intro q10 q20 2 q17 27 rfl rfl) (@Tropic.Op.subRow q10 q17 _)))
   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 q20 _ _ (@Tropic.spot_intro q10 q20 12 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q10 q20 5 _ 27 rfl rfl) q6 _ (Tropic.spot_intro q10 q20 8 q6 27 rfl rfl)
     (@Tropic.Op.subRow q10 q6 _)) _ (@Tropic.Lin.rzNeg q10 q20 _ (@Tropic.Lin.radd q10 q20 _ _ (@Tropic.spot_intro q10 q20 13 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q10 q20 12 _ 27 rfl rfl) q13 _
     (@Tropic.spot_intro q10 q20 0 q13 27 rfl rfl) (@Tropic.Op.subRow q10 q13 _)))
   have q28 := Tropic.Lin.rzPlus _ _ _ q25 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q27)
   have q29 := Tropic.spot_intro q10 q20 11 (Tropic.Step.zero q10) 27 rfl rfl
   have q30 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) (Tropic.Step.zero q10))
   have q31 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q28) (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q29 q30)
   let q34 := Tropic.Step.two q10
   have q35 := Tropic.Lin.ofZero _ _ false q17 _ (@Tropic.Lin.rzNeg q10 q20 _ (@Tropic.Lin.radd q10 q20 q18 _ (@Tropic.spot_intro q10 q20 3 q18 27 rfl rfl) _ _ q29 q17 _ (Tropic.spot_intro q10 q20 2 q17 27 rfl rfl)
     (@Tropic.Op.subRow q10 q17 _)))
   have q36 := Tropic.Lin.ofGood _ _ false q17 false _ _ q29 rfl
   have q50 := Tropic.Lin.ofGood _ _ true q18 false _ _ (@Tropic.spot_intro q10 q20 13 _ 27 rfl rfl) (@Tropic.Op.maxX q10 _ _)
   have q61 := Tropic.Mag.rootMark q10 (Scale.res G (hnatCast (Clock.q c)))
   have q64 := Tropic.checked q10 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))))) 27 rfl rfl
   have q66 := fun (q1 : ¬AlmostLE (Clock.d c) q5 q7) => have q40 := (fun (q39 : ¬Tropic.Cmp q10 (Scale.res G (hnatCast (Clock.q c))) q11 q17) => q1 (@Iff.mpr _ _ (@Iff.refl _) q39) :); have q41 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q40) (Tropic.Step.cmp_z _ _ _ _ q14) :); have q43 := (fun (q33 : ¬Tropic.Cmp q10 q34 q17 q18) => have q37 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q20 3 q18 27 rfl rfl) q33 :);
     have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 11)) q36 (Tropic.Pack.spot (Nat.pow 27 3)) q37 :); (Tropic.Lin.finish q10 q20 false q17 false (Tropic.Pack.spot (Nat.pow 27 2))
     (Tropic.spot_intro q10 q20 2 q17 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q38) 0 (@Tropic.checked q10 q20 _ 27 rfl rfl) q41 :) :); have q46 := (fun
     (q32 : ¬Tropic.Good q10 false false (Tropic.Op.sub q10 q17 q16)) => have q44 := (Tropic.Op.maxComp q10 q16 (Tropic.Step.zero q10) q32 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q41 q44 :) :);
     have q47 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q46) :); have q48 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q10 q20 10 _ 27 rfl rfl) q47 :); have q56 := (fun (q53 : Tropic.Good q10 true true q18) =>
     have q54 := (Tropic.Step.sign_zero _ q18 (Tropic.Op.maxY q10 q16 (Tropic.Step.zero q10)) q53 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q41 q54 :) :); have q58 := (fun (q15 : ¬Tropic.Promo q10 true q18 q13) =>
     have q49 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q20 0 q13 27 rfl rfl) q15 :); have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q49 (Tropic.Pack.spot
     (Nat.pow 27 13)) q50 :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) q48 _ q51 :); (Tropic.Lin.finish q10 q20 true q18 true (Tropic.Pack.spot (Nat.pow 27 3))
     (@Tropic.spot_intro q10 _ 3 q18 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot
     (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 0)))))))) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.spot
     (Nat.pow 27 13))))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q52) 0 (@Tropic.checked q10 q20 _ 27 rfl rfl) q56 :) :); have q59 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q58) :); have q60 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q43) q41 :); have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q20 1 q11 27 rfl rfl) _ _ (Tropic.spot_intro q10 q20 2 q17 27 rfl rfl) (Classical.byContradiction q40)
     (Tropic.Step.cmp_z _ _ _ _ q14) q61 :); have q63 := (Tropic.Mag.plus _ _ _ _ q62 _ (@Tropic.Mag.plus q10 q20 _ _ (@Tropic.Mag.weak q10 q20 _ q34 q17 _ (Tropic.spot_intro q10 q20 2 q17 27 rfl rfl) q18 _
     (Tropic.spot_intro q10 q20 3 q18 27 rfl rfl) (Classical.byContradiction q43) q41 (@Tropic.Mag.twoMark q10 _)) _ (@Tropic.Mag.weak q10 q20 _ q34 q18 _ (Tropic.spot_intro q10 q20 3 q18 27 rfl rfl) q13 _
     (Tropic.spot_intro q10 q20 0 q13 27 rfl rfl) q59 q60 (@Tropic.Mag.twoMark q10 _))) :); have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q20 0 q13 27 rfl rfl) _ _ (Tropic.spot_intro q10 q20 1 q11 27 rfl rfl) q14
     (Tropic.Step.cmp_link _ q34 _ _ q59 q60) _ q63 q64 :); (Tropic.Mag.finish _ _ q65 :)
   exact Classical.byContradiction q66)

end OAI.NumberTheory.EllipticRank.SAM
