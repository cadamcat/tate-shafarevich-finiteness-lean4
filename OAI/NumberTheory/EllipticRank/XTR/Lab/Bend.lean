-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Bay

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

variable {p : G.R} {X X' Y Y' Z W : E.Ray}
namespace Curve

def flip (f : Curve G) : Curve G :=
  ⟨fun x => -f (-x), fun _ _ h => neg_le_neg (f.mono (neg_le_neg h)),
    fun _ h => (f.mod h.neg).neg, by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => -ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J)
      (Plot.app (Plot.app (legal_run J) (legal_auto f J)) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => -ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) a))))⟩

@[simp] theorem flip_run (f : Curve G) (x) : f.flip x = -f (-x) := rfl
theorem legal_flip : Legal (@flip G) := by unfold flip; (set_option backward.isDefEq.respectTransparency false in
                                                                  let q6 := internalSpace Dyn
                                                                  let q10 := fixed ℝ
                                                                  have q28 := @instIsOrderedAddMonoidHy _ _ _ Real.instIsOrderedAddMonoid
                                                                  have q66 := fun (q61 : Curve G) (q62 : NSA.Obj.El q10) (q63 : NSA.Obj.El q10) (q64 : q62 ≤ q63) => @neg_le_neg _ _ _ q28 _ _ (@mono G q61 _ _ (@neg_le_neg _ _ _ q28 _ _ q64))
                                                                  have q70 := fun (q67 : Curve G) (q68 : NSA.Obj.El q10) (q69 : Scale.Mod G q68) => Scale.Mod.neg (@mod _ q67 _ (Scale.Mod.neg q69))
                                                                  have q88 := fun (q71 : Curve G) (q72 : Probe) => have q86 := (fun (q73 : Probe) (q74 : NSA.Obj.El (Arr q73.obj q72.obj)) (q75 : NSA.Obj.El q73.obj → NSA.Obj.El q10)
                                                                    (q76 : Plot q75) => have q79 := (fun (q77 : NSA.Obj.El q73.obj) => @instNegHy._proof_1 ℝ Real.instNeg (q71.run (-q75 q77)) :); have q80 := (@legal_auto _ _ _
                                                                    (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q73 :); have q81 := (Plot.app (@legal_run G q73) (@legal_auto _ _ _ (@instAllLegal G) q71 q73) :);
                                                                    have q83 := (fun (q82 : NSA.Obj.El q73.obj) => @instNegHy._proof_1 ℝ Real.instNeg (q75 q82) :); have q84 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q83
                                                                    (Transfer.Prog.plot_push _ (fun ρ => ℝ) q80 q76) :); have q85 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q80 (Plot.app q81 q84) :);
                                                                    (@Transfer.Prog.plot_read _ _ _ _ _ _ q79 q85 :) :); (@plot_fun q72 (fun i => NSA.Obj.El q10) (fun i x => NSA.Obj.El q10) q6 q6 (fun i => instLawElInternalSpaceDyn q10)
                                                                                                                            (fun i x => instLawElInternalSpaceDyn q10) (fun i x => -q71.run (-x)) q86 :)
                                                                  exact fun (q1 : Probe) => have q60 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Curve G) (q5 : Plot q4) => have q22 := (fun
                                                                    (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → NSA.Obj.El q10) (q11 : Plot q9) => have q14 := (fun (q12 : NSA.Obj.El q7.obj) =>
                                                                    @instNegHy._proof_1 ℝ Real.instNeg ((q4 (ieval q8 q12)).run (-q9 q12)) :); have q15 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed
                                                                    (Option Unit))) Transfer.Prog.empty q7 :); have q16 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q7) (plot_id q7) :); have q17 := (Plot.app (@legal_run G q7) (Plot.app
                                                                    (Plot.asLegal q5 q7) q16) :); have q19 := (fun (q18 : NSA.Obj.El q7.obj) => @instNegHy._proof_1 ℝ Real.instNeg (q9 q18) :);
                                                                    have q20 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q19 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q15 q11) :); have q21 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q15
                                                                    (Plot.app q17 q20) :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q14 q21 :) :); have q23 := (@plot_fun q2 (fun i => NSA.Obj.El q10) (fun i x => NSA.Obj.El q10) q6 q6 (fun i =>
                                                                    instLawElInternalSpaceDyn q10) (fun i x => instLawElInternalSpaceDyn q10) (fun i x => -(q4 i).run (-x)) q22 :); have q31 := (fun (q24 : NSA.Obj.El q2.obj) => fun
                                                                    (q25 : NSA.Obj.El q10) (q26 : NSA.Obj.El q10) (q27 : q25 ≤ q26) => have q29 := (@mono G (q4 q24) _ _ (@neg_le_neg _ _ _ q28 _ _ q27) :);
                                                                    (@neg_le_neg _ _ _ q28 _ _ q29 :) :); have q32 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_mk G q2) q23) q31 (@plot_proof q2 _ q31) :); have q38 := (fun
                                                                    (q33 : NSA.Obj.El q2.obj) => fun (q34 : NSA.Obj.El q10) (q35 : Scale.Mod G q34) => Scale.Mod.neg (@mod _ (q4 q33) _ (Scale.Mod.neg q35)) :);
                                                                    have q39 := (@Plot.app _ _ _ _ _ _ _ _ q32 q38 (@plot_proof q2 _ q38) :); have q58 := (fun (q40 : NSA.Obj.El q2.obj) => fun (q41 : Probe) => have q55 := (fun (q42 : Probe)
                                                                    (q43 : NSA.Obj.El (Arr q42.obj q41.obj)) (q44 : NSA.Obj.El q42.obj → NSA.Obj.El q10) (q45 : Plot q44) => have q48 := (fun (q46 : NSA.Obj.El q42.obj) =>
                                                                    @instNegHy._proof_1 ℝ Real.instNeg ((q4 q40).run (-q44 q46)) :); have q49 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q42 :);
                                                                    have q50 := (Plot.app (@legal_run G q42) (@legal_auto _ _ _ (@instAllLegal G) (q4 q40) q42) :); have q52 := (fun (q51 : NSA.Obj.El q42.obj) =>
                                                                    @instNegHy._proof_1 ℝ Real.instNeg (q44 q51) :); have q53 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q52 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q49 q45) :);
                                                                    have q54 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q49 (Plot.app q50 q53) :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q48 q54 :) :); (@plot_fun q41 (fun i => NSA.Obj.El q10)
                                                                    (fun i x => NSA.Obj.El q10) q6 q6 (fun i => instLawElInternalSpaceDyn q10) (fun i x => instLawElInternalSpaceDyn q10) (fun i x => -(q4 q40).run (-x)) q55 :) :);
                                                                    (@Plot.app _ _ _ _ _ _ _ _ q39 q58 (@plot_proof q2 _ q58) :) :);
                                                                    (@plot_fun q1 (fun i => Curve G) (fun i x => Curve G) (Space.hom q6 q6) (Space.hom q6 q6) (fun i => instLawHomInternalSpaceDyn) (fun i x => instLawHomInternalSpaceDyn)
                                                                       (fun i f => { run := fun x => -f.run (-x), mono := q66 f, mod := q70 f, legal := q88 f }) q60 :))

structure Gentle (p : G.R) (f : Curve G) (d : ℝˢ) : Prop where
  lip {x y} (h : x ≤ y) : f y - f x ≤ d * (y - x)
  small : d ≼ₐ[p.val] 1
  zero : f 0 ≼ₐ[p.val] 1

namespace Gentle
variable {f : Curve G} {d} (h : f.Gentle p d)
include h

theorem nn : 0 ≤ d := by
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
   let q4 := f.run 1
   let q5 := f.run 0
   let q6 : (NSA.Obj.El (fixed ℝ)) := 1 - 0
   let q7 := d * q6
   let q8 := Tropic.Step.zero q3
   let q9 := Tropic.Step.one q3
   let q10 : (Tropic.Basis q3) := { base := 13, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4 - q5) fun h => q5) (Tropic.fork q3 2 (fun h => q4) fun h => Tropic.Op.sub q3 (q4 - q5) q7)) (Tropic.fork q3 5
     (Tropic.fork q3 4 (fun h => q7) fun h => Tropic.Op.sub q3 q5 q4) (Tropic.fork q3 6 (fun h => q6) (Tropic.fork q3 7 (fun h => q8) fun h => q9))) }
   have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q10 0 (q4 - q5) 13 rfl rfl) _ _ (Tropic.spot_intro q3 q10 1 q5 13 rfl rfl) _ _ (Tropic.spot_intro q3 q10 2 q4 13 rfl rfl) (Tropic.Op.subRow q3 q4 q5)
   have q12 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q10 _ _ (@Tropic.spot_intro q3 q10 3 _ 13 rfl rfl) q7 _ (@Tropic.spot_intro q3 q10 4 q7 13 rfl rfl) _ _ (Tropic.spot_intro q3 q10 0 (q4 - q5) 13 rfl rfl)
     (@Tropic.Op.subRow q3 _ q7)) _ (@Tropic.Lin.radd q3 q10 _ _ (@Tropic.spot_intro q3 q10 5 _ 13 rfl rfl) q4 _ (Tropic.spot_intro q3 q10 2 q4 13 rfl rfl) q5 _ (Tropic.spot_intro q3 q10 1 q5 13 rfl rfl) (@Tropic.Op.subRow q3 q5 q4))
   have q13 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q11 _ q12)
   have q16 := fun (q14 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 1)) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover q3 q9 q14)
   have q17 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (q4 - q5) q7)) (@Tropic.Op.leSub q3 _ q7) (lip h (Classical.byContradiction q16))
   have q18 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q3 q10 3 _ 13 rfl rfl) q17
   have q21 := fun (q19 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 1)) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover q3 q9 q19)
   have q22 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 q5 q4)) (Tropic.Op.leSub q3 q5 q4) (@mono G f _ _ (Classical.byContradiction q21))
   have q23 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q3 q10 5 _ 13 rfl rfl) q22
   have q24 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) q18 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q23
   have q29 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q8)
   have q30 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q3 q10 7 q8 13 rfl rfl) q29
   have q35 := fun (q28 : ¬Tropic.Promo q3 true q9 q6) => have q31 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q10 6 q6 13 rfl rfl) q28 :); have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 7))) q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) q31 :); have q33 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q10 _ q9 _ (@Tropic.Lin.radd q3 q10 q6 _ (@Tropic.spot_intro q3 q10 6 q6 13 rfl rfl) q8 _
     (@Tropic.spot_intro q3 q10 7 q8 13 rfl rfl) q9 _ (Tropic.spot_intro q3 q10 8 q9 13 rfl rfl) (@Tropic.Op.subRow q3 q9 q8))) _ q32 :);
     (Tropic.Lin.finish q3 q10 true q9 true (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.spot_intro q3 q10 8 q9 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot
        (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))) q33 0
        (@Tropic.checked q3 q10 _ 13 rfl rfl) (Tropic.Step.pos_one q3) :)
   have q36 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q35)
   have q39 := fun (q37 : Tropic.Good q3 false false q9) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q37)
   have q40 := Tropic.Step.cmp_link _ (Tropic.Step.two q3) _ _ q36 q39
   have q43 := fun (q41 : ¬Tropic.Good q3 true false q6) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q35) (Tropic.Step.sign_cover _ _ q41)
   have q48 := fun (q1 : ¬0 ≤ d) => have q27 := (fun (q26 : Tropic.Good q3 false false d) => q1 (Tropic.Step.of_zero q3 d false q26) :); have q44 := (Tropic.Step.prod_sign q3 d q6 q7 rfl true false (Tropic.Step.sign_cover q3 d q1)
     (Classical.byContradiction q43) :); have q46 := (fun (q25 : Tropic.Good q3 true false q7) => Tropic.Step.prod_nz q3 d q6 q7 rfl q27 q40 (Tropic.Step.sign_zero _ _ q25 q44) :);
     (Tropic.Lin.finish q3 q10 true q7 false (Tropic.Pack.spot (Nat.pow 13 4)) (@Tropic.spot_intro _ _ 4 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
        (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))))) (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q24) 0 (@Tropic.checked q3 q10 _ 13 rfl rfl) q46 :)
   exact Classical.byContradiction q48)

theorem mod : G.Mod d := by (set_option backward.isDefEq.respectTransparency false in
                             have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                             let q4 := Tropic.Step.one q3
                             let q6 := Tropic.Step.cost q3 (Scale.R.val p)
                             have q7 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q6) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val p) fun h => d) }) 1 q4 7 rfl rfl
                             have q8 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q7)
                             let q10 := Tropic.Step.two q3
                             have q13 := fun (q11 : Tropic.Good q3 false false q6) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q11)
                             have q15 := Tropic.Mag.ofUnit q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q6) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val p) fun h => d) }) (Scale.v G) (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 7 1))) q8
                             have q20 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q6) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val p) fun h => d) }) 0 q6 7 rfl rfl
                             have q21 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q6) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val p) fun h => d) }) 2 (Scale.R.val p) 7 rfl rfl
                             have q25 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q6) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val p) fun h => d) }) 3 d 7 rfl rfl
                             have q27 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q6) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val p) fun h => d) }) (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
                             have q29 := fun (q1 : ¬Scale.Mod G d) => have q5 := (Tropic.Step.cmp_link q3 (Scale.R.val p) d q4 (small h) (Tropic.Step.cmp_z q3 (Scale.v G) d q4 q1) :); have q19 := (fun (q9 : Tropic.Cmp q3 q10 q6 q4) =>
                               have q14 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 q6 7 rfl rfl) _ _ q7 q9 q13 (Tropic.Mag.twoMark q3 (Scale.v G)) :); have q16 := (Tropic.Mag.forceMark _ _ _ _ _
                               (@Tropic.spot_intro q3 _ 0 q6 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q15 _ q14) (@Tropic.checked q3 _ _ 7 rfl rfl) :); have q17 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 3 d 7 rfl rfl) _ _ q7
                               (small h) (Tropic.Step.cmp_z q3 (Scale.v G) d q4 q1) q16 :); have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ q7 _ _ (@Tropic.spot_intro q3 _ 3 d 7 rfl rfl) q1 q5 _ q17 (@Tropic.checked q3 _ _ 7 rfl rfl) :);
                               (Tropic.Mag.finish _ _ q18 :) :); have q22 := (Tropic.Mag.weak _ _ _ q10 _ _ q20 _ _ q21 (Tropic.Step.cost_ub _ _ q19) q13 (Tropic.Mag.twoMark q3 (Scale.v G)) :); have q23 := (Tropic.Mag.plus _ _ _ _ q22 _
                               (@Tropic.Mag.weak q3 _ _ _ _ _ q21 q4 _ q7 (@Scale.R.mod G p) (@Tropic.Step.cmp_link q3 q10 q6 _ (Tropic.Step.cost_ub _ _ q19) q13) (@Tropic.Mag.rootMark q3 _)) :); have q24 := (Tropic.Mag.forceMark _ _ _ _ _
                               (@Tropic.spot_intro q3 _ 0 _ 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q15 _ q23) (@Tropic.checked q3 _ _ 7 rfl rfl) :); have q26 := (Tropic.Mag.weak _ _ _ _ _ _ q25 _ _ q7 (small h) (Tropic.Step.cmp_z q3
                               (Scale.v G) d q4 q1) q24 :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q7 _ _ q25 q1 q5 _ q26 q27 :); (Tropic.Mag.finish _ _ q28 :)
                             exact Classical.byContradiction q29)

theorem flip : f.flip.Gentle p d := by
  refine ⟨?_,h.small,?_⟩
  · intro x y k; simp; linarith only [h.lip (neg_le_neg k)]
  · rw [flip_run,neg_zero]; (set_option backward.isDefEq.respectTransparency false in
                             let q2 := -f.run 0
                             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                             let q6 := Tropic.Step.one q5
                             have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                             have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => f.run 0) fun h => Tropic.Step.zero q5) }) 1 q2 7 rfl rfl
                             have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => f.run 0) fun h => Tropic.Step.zero q5) }) 2 (f.run 0) 7 rfl rfl
                             have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => f.run 0) fun h => Tropic.Step.zero q5) }) 3
                               (Tropic.Step.zero q5) 7 rfl rfl
                             have q13 := Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 (Tropic.Op.negRow q5 (f.run 0))
                             have q14 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q13)
                             have q19 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => f.run 0) fun h => Tropic.Step.zero q5) }) 0 q6 7 rfl rfl
                             have q22 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => f.run 0) fun h => Tropic.Step.zero q5) }) (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                             have q24 := fun (q1 : ¬Grow (Scale.R.val p) q2 1) => have q17 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 (f.run 0)) => have q15 := (Tropic.Lin.plus q5
                               ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => f.run 0) fun h => Tropic.Step.zero q5) }) false q2 (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ false q2 true _ _ q12 rfl) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q11 q9) :); (Tropic.Lin.finish _ _ _ _ true _
                               (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q14 _ q15) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.R.val p) q2 q6 q1) :) :);
                               have q18 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q17) (Tropic.Step.cmp_z q5 (Scale.R.val p) q2 q6 q1) :); have q20 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q19 (zero h) q18
                               (Tropic.Mag.rootMark q5 (Scale.R.val p)) :); have q21 := (Tropic.Mag.plus _ _ _ _ q20 _ (@Tropic.Mag.weak q5 _ _ _ q2 _ q10 _ _ q11 (Classical.byContradiction q17) (Tropic.Step.cmp_z q5
                               (Scale.R.val p) q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) :); have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ q10 q1 q8 _ q21 q22 :); (Tropic.Mag.finish _ _ q23 :)
                             exact Classical.byContradiction q24)

def rest : Curve G where
  run x := d*x - f x
  mono := fun _ _ k => by linarith only [h.lip k]
  mod := fun _ m => (h.mod.mul m).sub (f.mod m)
  legal := by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
    (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty d) J) a))) (Plot.app (Plot.app (legal_run J) (legal_auto f J)) a))

theorem rest_run (x) : h.rest x = d*x - f x := rfl

theorem rest_gentle : h.rest.Gentle p d := by
  refine ⟨?_, h.small,?_⟩
  · intro x y k
    rw [rest_run,rest_run]
    linarith only [f.mono k]
  · rw [rest_run]; (set_option backward.isDefEq.respectTransparency false in
                    let q2 := d * 0 - f.run 0
                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                    let q6 := Tropic.Step.one q5
                    have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                    have q10 := Tropic.Op.flipMul q5 d (Tropic.Step.zero q5) (d * 0) rfl
                    have q11 := Tropic.Op.scaleMul _ _ _ _ _ _ q10 (Tropic.Op.zeroRow q5)
                    let q12 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => f.run 0) (Tropic.fork q5 3 (fun h => d * 0) fun h => d)) }
                    have q13 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q12 3 (d * 0) 7 rfl rfl) _ _ (Tropic.spot_intro q5 q12 4 d 7 rfl rfl) _ _ q11
                    have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 q2 _ (@Tropic.spot_intro q5 q12 1 q2 7 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 2 _ 7 rfl rfl) _ _
                      (Tropic.spot_intro q5 q12 3 (d * 0) 7 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                    have q22 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                      (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                    have q24 := fun (q1 : ¬Grow (Scale.R.val p) q2 1) => have q18 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 (f.run 0)) => have q15 := (Tropic.Lin.ofSmall q5 q12 false q2 false (f.run 0) (Tropic.Pack.spot
                      (Nat.pow 7 2)) (Tropic.spot_intro q5 q12 2 (f.run 0) 7 rfl rfl) q9 :); have q16 := (@Tropic.Lin.plus.{0} q5 q12 false q2 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                      (Nat.pow 7 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 4)) 0)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.spot (Nat.pow 7 2)))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))))) (Tropic.Lin.ofZero _ _ false q2 _ q14) (Tropic.Pack.spot (Nat.pow 7 2)) q15 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _ q16 0
                      (@Tropic.checked q5 q12 _ 7 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.R.val p) q2 q6 q1) :) :); have q19 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q18) (Tropic.Step.cmp_z q5 (Scale.R.val p) q2 q6 q1) :);
                      have q20 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 2 (f.run 0) 7 rfl rfl) _ _ (Tropic.spot_intro q5 q12 0 q6 7 rfl rfl) (zero h) q19 (Tropic.Mag.rootMark q5 (Scale.R.val p)) :);
                      have q21 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 1 q2 7 rfl rfl) _ _ (Tropic.spot_intro q5 q12 2 (f.run 0) 7 rfl rfl) (Classical.byContradiction q18) (Tropic.Step.cmp_z q5 (Scale.R.val p) q2 q6 q1)
                      (Tropic.Mag.twoMark q5 (Scale.R.val p)) :); have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q6 7 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q2 7 rfl rfl) q1 q8 _
                      (Tropic.Mag.plus _ _ _ _ q20 _ q21) q22 :); (Tropic.Mag.finish _ _ q23 :)
                    exact Classical.byContradiction q24)

theorem pair (X Z : E.Ray) :
    (X.bend f).pair Z + (X.bend h.rest).pair Z = G.res' d h.mod * X.pair Z := by
  (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Flag.pair (Flag.rescore (X.val w) f.run f.mono f.mod f.legal) (Z.val w) + Flag.pair (Flag.rescore (X.val w) (rest h).run (rest h).mono (rest h).mod (rest h).legal) (Z.val w) = Scale.res' G d
     (mod h) * Flag.pair (X.val w) (Z.val w) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := mod h
      have q2 := Stat.mul (@Ray.stat_pair G κ C E X Z) (Scale.res' G d q1)
      have q3 := @id (∀ (w : NSA.Obj.El E.Ω), Flag.pair ((Ray.bend X f).val w) (Z.val w) + Flag.pair ((Ray.bend X (rest h)).val w) (Z.val w) = Scale.res' G d q1 * Flag.pair (X.val w) (Z.val w)) q0
      exact Stat.same (@Stat.add G κ C E _ _ _ _ (@Ray.stat_pair G κ C E _ Z) (@Ray.stat_pair G κ C E _ Z)) q2 q3)); intro w
  (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → f.run x * y + (rest h).run x * y = d * (x * y) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (Z.val w) (stageOf (X.val w) (Z.val w))
      have q2 := Stage.Eval.rescore q1 _ (@mono G f) (@Curve.mod G f) (@legal G f)
      have q3 := @Stage.Eval.y G κ C (E.V w) (X.val w) (Z.val w) (stageOf (X.val w) (Z.val w))
      have q4 := Stage.Eval.rescore q1 _ (@mono G (rest h)) (@Curve.mod G (rest h)) (@legal G (rest h))
      have q5 := Stage.Val.add (Stage.Eval.pair q2 q3) (Stage.Eval.pair q4 q3)
      have q6 := Stage.Val.mul_l (Stage.Eval.pair q1 q3) (Stage.scalar_rep _ (mod h))
      exact Stage.finish _ (Stage.eq q5 q6) q0))
  intro x y _ _
  rw [rest_run]; ring

theorem pair_flip (X Z : E.Ray) :
    (X.bend f.flip).pair Z + (X.bend h.rest.flip).pair Z = G.res' d h.mod * X.pair Z := by
  (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Flag.pair (Flag.rescore (X.val w) (Curve.flip f).run (Curve.flip f).mono (Curve.flip f).mod (Curve.flip f).legal) (Z.val w) + Flag.pair (Flag.rescore (X.val w) (Curve.flip (rest h)).run (Curve.flip
     (rest h)).mono (Curve.flip (rest h)).mod (Curve.flip (rest h)).legal) (Z.val w) = Scale.res' G d (mod h) * Flag.pair (X.val w) (Z.val w) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := mod h
      have q2 := Stat.mul (@Ray.stat_pair G κ C E X Z) (Scale.res' G d q1)
      have q3 := @id (∀ (w : NSA.Obj.El E.Ω), Flag.pair ((Ray.bend X (Curve.flip f)).val w) (Z.val w) + Flag.pair ((Ray.bend X (Curve.flip (rest h))).val w) (Z.val w) = Scale.res' G d q1 * Flag.pair (X.val w) (Z.val w)) q0
      exact Stat.same (@Stat.add G κ C E _ _ _ _ (@Ray.stat_pair G κ C E _ Z) (@Ray.stat_pair G κ C E _ Z)) q2 q3)); intro w
  (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → (Curve.flip f).run x * y + (Curve.flip (rest h)).run x * y = d * (x * y) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (Z.val w) (stageOf (X.val w) (Z.val w))
      have q2 := Stage.Eval.rescore q1 _ (@mono G (Curve.flip f)) (@Curve.mod G (Curve.flip f)) (@legal G (Curve.flip f))
      have q3 := @Stage.Eval.y G κ C (E.V w) (X.val w) (Z.val w) (stageOf (X.val w) (Z.val w))
      have q4 := Stage.Eval.rescore q1 _ (@mono G (Curve.flip (rest h))) (@Curve.mod G (Curve.flip (rest h))) (@legal G (Curve.flip (rest h)))
      have q5 := Stage.Val.add (Stage.Eval.pair q2 q3) (Stage.Eval.pair q4 q3)
      have q6 := Stage.Val.mul_l (Stage.Eval.pair q1 q3) (Stage.scalar_rep _ (mod h))
      exact Stage.finish _ (Stage.eq q5 q6) q0))
  intro x y _ _
  rw [flip_run, flip_run, rest_run]; ring

theorem small_res : G.res d ≼ₐ[p] 1 := by (set_option backward.isDefEq.respectTransparency false in
                                           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                           let q5 := Tropic.Step.one q4
                                           let q7 := Scale.R.val (Scale.res G d)
                                           have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => d - q7) fun h => q5) (Tropic.fork q4 2 (fun h => q7) fun h => d) }) 1 q5 7 rfl rfl
                                           have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => d - q7) fun h => q5) (Tropic.fork q4 2 (fun h => q7) fun h => d) }) 3 d 7 rfl rfl
                                           have q12 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Scale.v G) (Scale.R.val p))
                                           have q14 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => d - q7) fun h => q5) (Tropic.fork q4 2 (fun h => q7) fun h => d) }) (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 7 3))))) 7 rfl rfl
                                           let q21 := Tropic.Step.two q4
                                           have q22 := Tropic.Lin.ofZero _ _ false q7 _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 0 _ 7 rfl rfl) q7 _ (@Tropic.spot_intro q4 _ 2 q7 7 rfl rfl) d _ q11
                                             (@Tropic.Op.subRow q4 d q7)))
                                           have q26 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => d - q7) fun h => q5) (Tropic.fork q4 2 (fun h => q7) fun h => d) }) 0 (d - q7) 7 rfl rfl
                                           have q33 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => d - q7) fun h => q5) (Tropic.fork q4 2 (fun h => q7) fun h => d) }) (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                                           have q35 := fun (q1 : ¬Grow p (Scale.res G d) 1) => have q8 := (fun (q6 : Tropic.Cmp q4 (Scale.R.val p) q7 q5) => q1 (@Iff.mpr _ _ (@RTrop.grow G p _ _) q6) :); have q9 := (Tropic.Step.cmp_link q4
                                             (Scale.v G) q7 q5 (@Scale.R.mod G (Scale.res G d)) (Tropic.Step.cmp_z _ _ _ _ q8) :); have q17 := (fun (q2 : ¬Tropic.Cmp q4 (Scale.v G) d q5) =>
                                             have q13 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q10 (small h) (Tropic.Step.cmp_z _ _ _ _ q2) (Tropic.Mag.rightMark _ _ _ _ q12) :);
                                             have q15 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q11 q2 q9 _ q13 q14 :); have q16 := (Tropic.Mag.joinOut _ _ _ _ q15 (@Tropic.Mag.forceOut q4 _ _ _ q5 _ q10 q7 _
                                             (@Tropic.spot_intro q4 _ 2 q7 7 rfl rfl) q8 q9 _ (@Tropic.Mag.weak q4 _ _ _ q7 _ (@Tropic.spot_intro q4 _ 2 q7 7 rfl rfl) q5 _ q10 (@Scale.R.mod G (Scale.res G d)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                             (@Tropic.Mag.leftMark q4 _ _ _ q12)) (@Tropic.checked q4 _ _ 7 rfl rfl)) :); (Tropic.Mag.finish _ _ q16 :) :); have q18 := (Tropic.Op.impApp _ _ (@Scale.res_approx G d)
                                             (Classical.byContradiction q17) :); have q19 := (@Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 (d - q7)) (@Iff.refl _) q18 :); have q25 := (fun (q23 : Tropic.Cmp q4 q21 q7 d) =>
                                             have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ (@Tropic.spot_intro q4 _ 2 q7 7 rfl rfl) q8 q9 _ (@Tropic.Mag.plus q4 _ _ _ (@Tropic.Mag.weak q4 _ _ _ d _ q11 q5 _ q10 (small h)
                                             (@Tropic.Step.cmp_link q4 q21 q7 d q23 (Tropic.Step.cmp_z _ _ _ _ q8)) (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 _ _ q21 q7 _ (@Tropic.spot_intro q4 _ 2 q7 7 rfl rfl) d _ q11 q23
                                             (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.twoMark q4 _))) (@Tropic.checked q4 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q24 :) :); have q29 := (fun (q20 : ¬Tropic.Cmp q4 q21 q7 (d - q7)) =>
                                             have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q11 q25) (Tropic.Pack.spot (Nat.pow 7 0))
                                             (Tropic.Lin.ofSmall _ _ false _ false _ _ q26 q20) :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q4 _ 2 q7 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q22 _ q27) 0
                                             (@Tropic.checked q4 _ _ 7 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q8) :) :); have q30 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) (Tropic.Step.cmp_z _ _ _ _ q8) :);
                                             have q31 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ q10 _ _ (@Tropic.spot_intro q4 _ 2 q7 7 rfl rfl) q8 q9 :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _
                                             (@Tropic.spot_intro q4 _ 2 q7 7 rfl rfl) _ _ q26 (Classical.byContradiction q29) (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.twoMark q4 (Scale.v G)) :);
                                             have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ q26 _ _ q10 q19 q30 _ (Tropic.Mag.plus _ _ _ _ q31 _ q32) q33 :); (Tropic.Mag.finish _ _ q34 :)
                                           exact Classical.byContradiction q35)

theorem lip_sq (x y) : (f x - f y)^2 ≤ d^2*(x-y)^2 := by
  rw [← mul_pow, sq_le_sq]
  rcases le_total x y with k|k
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (f.mono k))]
    apply (h.lip k).trans
    rw [← neg_sub x y,mul_neg]
    exact neg_le_abs _
  · rw [abs_of_nonneg (sub_nonneg.mpr (f.mono k))]
    exact (h.lip k).trans (le_abs_self _)

end Gentle
end Curve

namespace Ray

variable {f : Curve G} {d} (h : f.Gentle p d)

theorem Near.bend (h : f.Gentle p d) (e : X ≈ᵣ[p] Y) :
    X.bend f ≈ᵣ[p] Y.bend f := by
  have u : (X.bend f).d2 (Y.bend f) ≤ G.res' d h.mod ^2 * X.d2 Y := by
    (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Flag.d (Flag.rescore (X.val w) f.run f.mono f.mod f.legal) (Flag.rescore (Y.val w) f.run f.mono f.mod f.legal) ^ 2 ≤ Scale.res' G d (Curve.Gentle.mod h) ^ 2 * Flag.d (X.val w) (Y.val w) ^ 2 from
       (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := Curve.Gentle.mod h
        have q2 := @id (∀ (w : NSA.Obj.El E.Ω), Flag.d ((Ray.bend X f).val w) ((Ray.bend Y f).val w) ^ 2 ≤ Scale.res' G d q1 ^ 2 * Flag.d (X.val w) (Y.val w) ^ 2) q0
        exact Stat.le (@stat_d2 G κ C E (Ray.bend X f) (Ray.bend Y f)) (@Stat.mul G κ C E _ _ (@stat_d2 G κ C E X Y) _) q2)); intro w; 
                      (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → (f.run x - f.run y) ^ 2 ≤ d ^ 2 * (x - y) ^ 2 from (by
                          set_option backward.isDefEq.respectTransparency false in
                          have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (Y.val w) (stageOf (X.val w) (Y.val w))
                          have q2 := @Stage.Eval.y G κ C (E.V w) (X.val w) (Y.val w) (stageOf (X.val w) (Y.val w))
                          have q3 := Stage.Scalar.pow (Stage.scalar_rep _ (Curve.Gentle.mod h)) 2
                          have q4 := Stage.le (@Stage.Eval.d G κ C _ _ _ _ _ _ _ _ (@Stage.Eval.rescore G κ C _ _ _ _ _ _ (@Stage.Eval.x G κ C _ _ _ _) _ (@Curve.mono G f) (@Curve.mod G f) (@Curve.legal G f))
                            (@Stage.Eval.rescore G κ C _ _ _ _ _ _ (@Stage.Eval.y G κ C _ _ _ _) _ (@Curve.mono G f) (@Curve.mod G f) (@Curve.legal G f))) (Stage.Val.mul_l (Stage.Eval.d q1 q2) q3)
                          exact Stage.finish _ q4 q0))
    intro x y _ _; exact h.lip_sq ..
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @Scale.instIsStrictOrderedRingR G
   let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
   let q6 := Ray.d2 (Ray.bend X f) (Ray.bend Y f)
   have q7 := Curve.Gentle.mod h
   let q8 := Scale.res' G d q7 ^ 2
   let q9 := q8 * Ray.d2 X Y
   let q10 := Tropic.Step.one q4
   let q11 := Tropic.Op.sub q4 q6 q9
   let q12 : (Tropic.Basis q4) := { base := 19, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Ray.d2 X Y) (Tropic.fork q4 1 (fun h => q10) fun h => q6)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Scale.res G d) fun h => q8)
     (Tropic.fork q4 5 (fun h => q9) fun h => q11)) }
   have q14 := @Iff.mp _ (Tropic.Good q4 true true q11) (Tropic.Op.leSub q4 q6 q9) u
   have q15 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q4 q12 6 q11 19 rfl rfl) q14
   have q21 := @Iff.mp _ (¬Tropic.Cmp q4 p q10 (Ray.d2 X Y)) (Iff.refl (¬Grow p 1 (Ray.d2 X Y))) e
   have q31 := Tropic.Mag.ofOne q4 q12 (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q4 q12 1 q10 19 rfl rfl)
   have q32 := Tropic.Mag.negUnit q4 q12 (Tropic.Pack.spot (Nat.pow 19 1)) q31
   have q33 := Tropic.Mag.ofUnit q4 q12 p (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) q32
   have q35 := Tropic.spot_intro q4 q12 3 (Scale.res G d) 19 rfl rfl
   have q46 := Tropic.spot_intro q4 q12 0 (Ray.d2 X Y) 19 rfl rfl
   have q47 := Tropic.checked q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 1))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 3)) 2)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 2)))))))) 19 rfl rfl
   have q49 := fun (q1 : ¬Near p (Ray.bend X f) (Ray.bend Y f)) => have q20 := (fun (q19 : ¬Tropic.Cmp q4 p q10 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q19) :); have q24 := (fun (q18 : Tropic.Good q4 true true q6) =>
     have q22 := (Tropic.Step.sign_zero q4 q6 (@d2_nonneg G κ C E (Ray.bend X f) (Ray.bend Y f)) q18 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) (Tropic.Step.cmp_z _ _ _ _ q21) q22 :) :); have q26 := (fun
     (q5 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q6 q9) => have q13 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q12 5 q9 19 rfl rfl) q5 :); have q16 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 5))) q13 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) q15 :); have q17 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ q6 _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 6 _ 19 rfl rfl) q9 _
     (@Tropic.spot_intro q4 _ 5 q9 19 rfl rfl) q6 _ (@Tropic.spot_intro q4 _ 2 q6 19 rfl rfl) (@Tropic.Op.subRow q4 q6 q9))) _ q16 :); (Tropic.Lin.finish q4 q12 true q6 true (Tropic.Pack.spot (Nat.pow 19 2))
     (@Tropic.spot_intro q4 _ 2 q6 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) q17 0 (@Tropic.checked q4 q12 _ 19 rfl rfl) q24 :) :); have q27 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q20) (Tropic.Step.cmp_z _ _ _ _ q21) :); have q30 := (fun (q2 : Tropic.Good q4 false false (Ray.d2 X Y)) => have q28 := (Tropic.Step.prod_right q4 q8 (Ray.d2 X Y) q9 rfl q2 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q26) q27 q28 :) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 1 q10 19 rfl rfl) _ _ (Tropic.spot_intro q4 q12 2 q6 19 rfl rfl) (Classical.byContradiction q20)
     (Tropic.Step.cmp_z _ _ _ _ q21) (Tropic.Mag.rootMark q4 p) :); have q39 := (fun (q36 : Tropic.Good q4 false false (Scale.res G d)) => have q37 := (Tropic.Step.prod_left q4 q8 (Ray.d2 X Y) q9 rfl (@Iff.mpr _ _
     (@Tropic.Step.pow_zero_link q4 _ q8 1 rfl) q36) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) q27 q37 :) :); have q40 := (Tropic.Mag.ofPow _ _ _ _ q35 _ _ (Tropic.spot_intro q4 q12 4 q8 19 rfl rfl) _ (@Eq.refl
     (Scale.R G) q8) q39 :); have q41 := (Tropic.Mag.ofUnit _ _ p _ q40 :); have q42 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q33 2) _ (Tropic.Mag.plus _ _ _ _ q34 _ q41) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q12 2 q6 19 rfl rfl) _ _ (Tropic.spot_intro q4 q12 5 q9 19 rfl rfl) (Classical.byContradiction q26) q27 (Tropic.Mag.twoMark q4 p) :); have q44 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q12 p _
     (@Tropic.Mag.weak q4 q12 p p _ _ q35 q10 _ (Tropic.spot_intro q4 q12 1 q10 19 rfl rfl) (@Curve.Gentle.small_res G p f d h) q39 (Tropic.Mag.rootMark q4 p)) 2) _ q43 :); have q45 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q12 p _
     (@Tropic.Mag.ofMul q4 q12 q8 _ (Tropic.spot_intro q4 q12 4 q8 19 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 0 _ 19 rfl rfl) q9 _ (Tropic.spot_intro q4 q12 5 q9 19 rfl rfl) rfl (@Tropic.Step.cmp_link q4 _ q6 q9
     (Classical.byContradiction q26) q27))) _ q44 :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ q46 _ _ (Tropic.spot_intro q4 q12 1 q10 19 rfl rfl) q21 q30 _ (Tropic.Mag.plus _ _ _ _ q42 _ q45) q47 :); (Tropic.Mag.finish _ _ q48 :)
   exact Classical.byContradiction q49)

theorem Mild.bend (h : f.Gentle p d) (m : X.Mild p) : (X.bend f).Mild p := by
  have z := f.mod G.mod_zero
  have u : (X.bend f).energy ≤ 2*((G.res' d h.mod)^2 * X.energy + (G.res' (f 0) z)^2) := by
    (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Flag.pair (Flag.rescore (X.val w) f.run f.mono f.mod f.legal) (Flag.rescore (X.val w) f.run f.mono f.mod f.legal) ≤ 2 * (Scale.res' G d (Curve.Gentle.mod h) ^ 2 * Flag.pair (X.val w)
       (X.val w) + Scale.res' G (f.run 0) z ^ 2 * dim (E.V w)) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q2 := Curve.Gentle.mod h
        have q3 := Stat.mul (@stat_energy G κ C E X) (Scale.res' G d q2 ^ 2)
        have q4 := @stat_const G κ C E (Scale.res' G (f.run 0) z ^ 2)
        have q5 := @id (∀ (w : NSA.Obj.El E.Ω), Flag.pair ((Ray.bend X f).val w) ((Ray.bend X f).val w) ≤ 2 * (Scale.res' G d q2 ^ 2 * Flag.pair (X.val w) (X.val w) + Scale.res' G (f.run 0) z ^ 2 * dim (E.V w))) q0
        exact Stat.le (@stat_energy G κ C E (Ray.bend X f)) (Stat.mul (Stat.add q3 q4) 2) q5)); intro w; 
                      (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → f.run x * f.run x ≤ 2 * (d ^ 2 * (x * x) + f.run 0 ^ 2 * 1) from (by
                          set_option backward.isDefEq.respectTransparency false in
                          have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (X.val w) (stageOf (X.val w) (X.val w))
                          have q2 := Stage.Scalar.pow (Stage.scalar_rep _ (Curve.Gentle.mod h)) 2
                          have q3 := @Stage.dim G κ C (E.V w) (X.val w) (X.val w) (stageOf (X.val w) (X.val w))
                          have q4 := Stage.Val.mul_l q3 (Stage.Scalar.pow (Stage.scalar_rep _ z) 2)
                          have q5 := Stage.Val.add (Stage.Val.mul_l (Stage.Eval.pair q1 q1) q2) q4
                          have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          have q7 := Stage.le (@Stage.Eval.pair G κ C _ _ _ _ _ _ _ _ (@Stage.Eval.rescore G κ C _ _ _ _ _ _ (@Stage.Eval.x G κ C _ _ _ _) _ (@Curve.mono G f) (@Curve.mod G f) (@Curve.legal G f))
                            (@Stage.Eval.rescore G κ C _ _ _ _ _ _ (@Stage.Eval.x G κ C _ _ _ _) _ (@Curve.mono G f) (@Curve.mod G f) (@Curve.legal G f))) (Stage.Val.mul_l q5 (@Stage.scalar_default G 2))
                          have q8 := @id (∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → @LE.le (NSA.Obj.El (fixed ℝ)) _ (f.run x * f.run x) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
                            (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (d ^ 2 * (x * x) + f.run 0 ^ 2 * 1))) q0
                          exact Stage.finish _ q7 q8))
    intro x y _ _
    linarith only [h.lip_sq x 0,sq_nonneg ((f x - f 0) - f 0)]
  have s : G.res' (f 0) z ≼ₐ[p] 1 := by (set_option backward.isDefEq.respectTransparency false in
                                         let q2 := f.run 0
                                         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                         let q6 := Tropic.Step.one q5
                                         let q8 := Scale.R.val (Scale.res G q2)
                                         let q11 := q2 - q8
                                         have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q11) fun h => q6) (Tropic.fork q5 2 (fun h => q8) fun h => q2) }) 1 q6 7 rfl rfl
                                         have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q11) fun h => q6) (Tropic.fork q5 2 (fun h => q8) fun h => q2) }) 3 q2 7 rfl rfl
                                         have q14 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Scale.v G) (Scale.R.val p))
                                         have q16 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q11) fun h => q6) (Tropic.fork q5 2 (fun h => q8) fun h => q2) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 7 3))))) 7 rfl rfl
                                         let q23 := Tropic.Step.two q5
                                         have q24 := Tropic.Lin.ofZero _ _ false q8 _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ q11 _ (@Tropic.spot_intro q5 _ 0 q11 7 rfl rfl) q8 _ (@Tropic.spot_intro q5 _ 2 q8 7 rfl rfl) q2 _ q13
                                           (@Tropic.Op.subRow q5 q2 q8)))
                                         have q28 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q11) fun h => q6) (Tropic.fork q5 2 (fun h => q8) fun h => q2) }) 0 q11 7 rfl rfl
                                         have q35 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q11) fun h => q6) (Tropic.fork q5 2 (fun h => q8) fun h => q2) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                                         have q37 := fun (q1 : ¬Grow p (Scale.res' G q2 z) 1) => have q9 := (fun (q7 : Tropic.Cmp q5 (Scale.R.val p) q8 q6) => q1 (@Iff.mpr _ _ (@RTrop.grow G p _ _) q7) :);
                                           have q10 := (Tropic.Step.cmp_link q5 (Scale.v G) q8 q6 (@Scale.R.mod G (Scale.res G q2)) (Tropic.Step.cmp_z _ _ _ _ q9) :); have q19 := (fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) q2 q6) =>
                                           have q15 := (Tropic.Mag.weak _ _ _ _ _ _ q13 _ _ q12 (Curve.Gentle.zero h) (Tropic.Step.cmp_z _ _ _ _ q3) (Tropic.Mag.rightMark _ _ _ _ q14) :);
                                           have q17 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q13 q3 q10 _ q15 q16 :); have q18 := (Tropic.Mag.joinOut _ _ _ _ q17 (@Tropic.Mag.forceOut q5 _ _ _ q6 _ q12 q8 _
                                           (@Tropic.spot_intro q5 _ 2 q8 7 rfl rfl) q9 q10 _ (@Tropic.Mag.weak q5 _ _ _ q8 _ (@Tropic.spot_intro q5 _ 2 q8 7 rfl rfl) q6 _ q12 (@Scale.R.mod G (Scale.res G q2)) (Tropic.Step.cmp_z _ _ _ _ q9)
                                           (@Tropic.Mag.leftMark q5 _ _ _ q14)) (@Tropic.checked q5 _ _ 7 rfl rfl)) :); (Tropic.Mag.finish _ _ q18 :) :); have q20 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2)
                                           (Classical.byContradiction q19) :); have q21 := (@Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q11) (@Iff.refl _) q20 :); have q27 := (fun (q25 : Tropic.Cmp q5 q23 q8 q2) =>
                                           have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ (@Tropic.spot_intro q5 _ 2 q8 7 rfl rfl) q9 q10 _ (@Tropic.Mag.plus q5 _ _ _ (@Tropic.Mag.weak q5 _ _ _ q2 _ q13 q6 _ q12 (Curve.Gentle.zero h)
                                           (@Tropic.Step.cmp_link q5 q23 q8 q2 q25 (Tropic.Step.cmp_z _ _ _ _ q9)) (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 _ _ q23 q8 _ (@Tropic.spot_intro q5 _ 2 q8 7 rfl rfl) q2 _ q13 q25
                                           (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.twoMark q5 _))) (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q26 :) :); have q31 := (fun (q22 : ¬Tropic.Cmp q5 q23 q8 q11) =>
                                           have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q13 q27) (Tropic.Pack.spot (Nat.pow 7 0))
                                           (Tropic.Lin.ofSmall _ _ false _ false _ _ q28 q22) :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q5 _ 2 q8 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q24 _ q29) 0
                                           (@Tropic.checked q5 _ _ 7 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q9) :) :); have q32 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) (Tropic.Step.cmp_z _ _ _ _ q9) :);
                                           have q33 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ q12 _ _ (@Tropic.spot_intro q5 _ 2 q8 7 rfl rfl) q9 q10 :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _
                                           (@Tropic.spot_intro q5 _ 2 q8 7 rfl rfl) _ _ q28 (Classical.byContradiction q31) (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.twoMark q5 (Scale.v G)) :);
                                           have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ q28 _ _ q12 q21 q32 _ (Tropic.Mag.plus _ _ _ _ q33 _ q34) q35 :); (Tropic.Mag.finish _ _ q36 :)
                                         exact Classical.byContradiction q37)
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @Scale.instIsStrictOrderedRingR G
   let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
   let q5 := Tropic.Step.one q4
   have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
   let q8 := energy (Ray.bend X f)
   let q9 := Scale.res' G (f.run 0) z ^ 2
   have q10 := Curve.Gentle.mod h
   let q11 := Scale.res' G d q10 ^ 2
   let q12 := q11 * energy X
   let q13 := q12 + q9
   have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q15 := 2 * q13
   let q16 := Tropic.Op.sub q4 q8 q15
   let q17 : (Tropic.Basis q4) := { base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q8) (Tropic.fork q4 2 (fun h => Scale.res G (f.run 0)) (Tropic.fork q4 3 (fun h => q9) fun h => q12)))
                                      (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => q13) (Tropic.fork q4 6 (fun h => q15) fun h => q16)) (Tropic.fork q4 8 (fun h => Scale.res G d) (Tropic.fork q4 9 (fun h => q11) fun h => energy X))) }
   have q18 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q17 0 q5 19 rfl rfl)
   have q19 := Tropic.Mag.ofUnit _ _ p _ (Tropic.Mag.negUnit _ _ _ q18)
   have q20 := Tropic.spot_intro q4 q17 2 (Scale.res G (f.run 0)) 19 rfl rfl
   let q23 := Tropic.Step.two q4
   have q24 := Tropic.Op.scaleMul q4 2 q13 q15 1 2 rfl (Tropic.Op.castRow q4 2)
   have q25 := Tropic.Lin.rscale q4 q17 q15 (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.spot_intro q4 q17 6 q15 19 rfl rfl) q13 (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.spot_intro q4 q17 5 q13 19 rfl rfl) 1 2 q24
   have q26 := Tropic.Lin.rzNeg q4 q17 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 5)) 2))) q25
   have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q17 7 q16 19 rfl rfl) _ _ (Tropic.spot_intro q4 q17 6 q15 19 rfl rfl) _ _ (Tropic.spot_intro q4 q17 1 q8 19 rfl rfl) (Tropic.Op.subRow q4 q8 q15)
   have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q4 q17 _ (@Tropic.Lin.radd q4 q17 q12 _ (@Tropic.spot_intro q4 q17 4 q12 19 rfl rfl) q9 _ (Tropic.spot_intro q4 q17 3 q9 19 rfl rfl) q13 _
     (@Tropic.spot_intro q4 q17 5 q13 19 rfl rfl) rfl) 2) _ (Tropic.Lin.rzPlus _ _ _ q26 _ q27)
   have q30 := Tropic.spot_intro q4 q17 8 (Scale.res G d) 19 rfl rfl
   have q36 := Tropic.spot_intro q4 q17 10 (energy X) 19 rfl rfl
   have q54 := Tropic.Lin.ofZero _ _ true q8 _ q28
   have q57 := @Iff.mp _ (Tropic.Good q4 true true q16) (Tropic.Op.leSub q4 q8 q15) u
   have q58 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q4 q17 7 q16 19 rfl rfl) q57
   have q71 := Tropic.checked q4 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 0))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))))) 19 rfl rfl
   have q73 := fun (q1 : ¬Mild p (Ray.bend X f)) => have q51 := (fun (q29 : Tropic.Cmp q4 q23 q8 q12) => have q34 := (fun (q31 : Tropic.Good q4 false false (Scale.res G d)) => have q32 := (Tropic.Step.prod_left q4 q11 (energy X) q12 rfl
     (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q4 _ q11 1 rfl) q31) :); (Tropic.Step.cmp_link _ _ _ _ q29 (Tropic.Step.cmp_z q4 p q8 q5 q1) q32 :) :); have q35 := (Tropic.Mag.ofPow _ _ _ _ q30 _ _
     (Tropic.spot_intro q4 q17 9 q11 19 rfl rfl) _ (@Eq.refl (Scale.R G) q11) q34 :); have q37 := (Tropic.Step.cmp_link _ _ _ _ q29 (Tropic.Step.cmp_z q4 p q8 q5 q1) :); have q38 := (Tropic.Mag.ofMul _ _ _ _
     (Tropic.spot_intro q4 q17 9 q11 19 rfl rfl) _ _ q36 _ _ (Tropic.spot_intro q4 q17 4 q12 19 rfl rfl) rfl q37 :); have q39 := (Tropic.Mag.ofUnit _ _ p _ q35 :); have q40 := (Tropic.Mag.ofUnit _ _ p _ q38 :);
     have q41 := (Tropic.Mag.plus q4 q17 p (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) 2) (Tropic.Mag.times _ _ _ _ q19 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 19 8)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))
     (Tropic.Mag.plus _ _ _ _ q39 _ q40) :); have q45 := (fun (q42 : Tropic.Good q4 false false (energy X)) => have q43 := (Tropic.Step.prod_right q4 q11 (energy X) q12 rfl q42 :); (Tropic.Step.cmp_link _ _ _ _ q29
     (Tropic.Step.cmp_z q4 p q8 q5 q1) q43 :) :); have q46 := (Tropic.Mag.weak _ _ _ _ _ _ q36 _ _ (Tropic.spot_intro q4 q17 0 q5 19 rfl rfl) m q45 (Tropic.Mag.rootMark q4 p) :); have q47 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q17 1 q8 19 rfl rfl) _ _ (Tropic.spot_intro q4 q17 4 q12 19 rfl rfl) q29 (Tropic.Step.cmp_z q4 p q8 q5 q1) (Tropic.Mag.twoMark q4 p) :); have q48 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q17 p _
     (@Tropic.Mag.weak q4 q17 p p _ _ q30 q5 _ (Tropic.spot_intro q4 q17 0 q5 19 rfl rfl) (@Curve.Gentle.small_res G p f d h) q34 (Tropic.Mag.rootMark q4 p)) 2) _ q47 :); have q49 := (Tropic.Mag.plus _ _ _ _ q41 _
     (Tropic.Mag.plus _ _ _ _ q46 _ q48) :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q17 0 q5 19 rfl rfl) _ _ (Tropic.spot_intro q4 q17 1 q8 19 rfl rfl) q1 q7 _ q49 (@Tropic.checked q4 q17 _ 19 rfl rfl) :);
     (Tropic.Mag.finish _ _ q50 :) :); have q52 := (Tropic.Lin.ofSmall q4 q17 true q8 true q12 (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.spot_intro q4 q17 4 q12 19 rfl rfl) q51 :); have q53 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 4))) q52 2 :); have q63 := (fun (q61 : Tropic.Good q4 true true q8) => have q62 := (Tropic.Step.sign_zero q4 q8 (@energy_nonneg G κ C E (Ray.bend X f)) q61 :); (Tropic.Step.cmp_z q4 p q8 q5 q1 q62 :) :);
     have q65 := (fun (q22 : ¬Tropic.Cmp q4 q23 q8 q9) => have q55 := (Tropic.Lin.ofSmall q4 q17 true q8 true q9 (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.spot_intro q4 q17 3 q9 19 rfl rfl) q22 :);
     have q56 := (Tropic.Lin.times q4 q17 true q8 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q55 2 :); have q59 := (Tropic.Lin.plus _ _ _ _ _ q56 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q58 :);
     have q60 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q54 _ q53) _ q59 :); (Tropic.Lin.finish q4 q17 true q8 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q4 q17 1 q8 19 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) 2) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 5)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) 2)) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) q60 0 (@Tropic.checked q4 q17 _ 19 rfl rfl) q63 :) :); have q67 := (fun (q21 : Tropic.Good q4 false false (Scale.res G
     (f.run 0))) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q65) (Tropic.Step.cmp_z q4 p q8 q5 q1) (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q4 _ q9 1 rfl) q21) :); have q68 := (Tropic.Mag.ofPow _ _ _ _ q20 _ _
     (Tropic.spot_intro q4 q17 3 q9 19 rfl rfl) _ (@Eq.refl (Scale.R G) q9) q67 :); have q69 := (Tropic.Mag.ofUnit _ _ p _ q68 :); have q70 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q19 _ q69) _ (@Tropic.Mag.plus q4 q17 p _
     (@Tropic.Mag.times q4 q17 p _ (@Tropic.Mag.weak q4 q17 p p _ _ q20 q5 _ (Tropic.spot_intro q4 q17 0 q5 19 rfl rfl) s q67 (Tropic.Mag.rootMark q4 p)) 2) _ (@Tropic.Mag.weak q4 q17 p q23 q8 _
     (Tropic.spot_intro q4 q17 1 q8 19 rfl rfl) q9 _ (Tropic.spot_intro q4 q17 3 q9 19 rfl rfl) (Classical.byContradiction q65) (Tropic.Step.cmp_z q4 p q8 q5 q1) (Tropic.Mag.twoMark q4 p))) :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q17 0 q5 19 rfl rfl) _ _ (Tropic.spot_intro q4 q17 1 q8 19 rfl rfl) q1 q7 _ q70 q71 :); (Tropic.Mag.finish _ _ q72 :)
   exact Classical.byContradiction q73)

theorem Opp.bend (h : f.Gentle p d) (o : Opp p X X') :
    Opp p (X.bend f) (X'.bend f.flip) := by
  refine ⟨o.fst.bend h,o.snd.bend h.flip,near_zero.mpr ?_⟩
  have u : (X.bend f + X'.bend f.flip).energy ≤ (G.res' d h.mod)^2*(X + X').energy := by
    (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Flag.pair (Flag.rescore (X.val w) f.run f.mono f.mod f.legal + Flag.rescore (X'.val w) (Curve.flip f).run (Curve.flip f).mono (Curve.flip f).mod (Curve.flip f).legal) (Flag.rescore
       (X.val w) f.run f.mono f.mod f.legal + Flag.rescore (X'.val w) (Curve.flip f).run (Curve.flip f).mono (Curve.flip f).mod (Curve.flip f).legal) ≤ Scale.res' G d (Curve.Gentle.mod h) ^ 2 * Flag.pair (X.val w + X'.val w)
       (X.val w + X'.val w) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @stat_energy G κ C E (Ray.bend X f + Ray.bend X' (Curve.flip f))
        have q2 := Curve.Gentle.mod h
        have q3 := @id (∀ (w : NSA.Obj.El E.Ω), Flag.pair ((Ray.bend X f + Ray.bend X' (Curve.flip f)).val w) ((Ray.bend X f + Ray.bend X' (Curve.flip f)).val w) ≤ Scale.res' G d q2 ^ 2 * Flag.pair ((X + X').val w) ((X + X').val w)) q0
        exact Stat.le q1 (@Stat.mul G κ C E _ _ (@stat_energy G κ C E _) _) q3)); intro w; 
                      (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → (f.run x + (Curve.flip f).run y) * (f.run x + (Curve.flip f).run y) ≤ d ^ 2 * ((x + y) * (x + y)) from (by
                          set_option backward.isDefEq.respectTransparency false in
                          have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (X'.val w) (stageOf (X.val w) (X'.val w))
                          have q2 := Stage.Eval.rescore q1 _ (@Curve.mono G f) (@Curve.mod G f) (@Curve.legal G f)
                          have q3 := @Stage.Eval.y G κ C (E.V w) (X.val w) (X'.val w) (stageOf (X.val w) (X'.val w))
                          have q4 := Stage.Eval.rescore q3 _ (@Curve.mono G (Curve.flip f)) (@Curve.mod G (Curve.flip f)) (@Curve.legal G (Curve.flip f))
                          have q5 := Stage.Eval.pair (Stage.Eval.add q2 q4) (Stage.Eval.add q2 q4)
                          have q6 := Stage.Eval.pair (Stage.Eval.add q1 q3) (Stage.Eval.add q1 q3)
                          have q7 := Stage.Scalar.pow (Stage.scalar_rep _ (Curve.Gentle.mod h)) 2
                          exact Stage.finish _ (Stage.le q5 (Stage.Val.mul_l q6 q7)) q0))
    intro x y _ _
    rw [Curve.flip_run]
    linarith only [h.lip_sq x (-y)]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Ray.energy (Ray.bend X f + Ray.bend X' (Curve.flip f))
   have q4 := @Scale.instIsStrictOrderedRingR G
   let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
   let q6 := Ray.energy (X + X')
   have q8 := Curve.Gentle.mod h
   let q9 := Scale.res' G d q8 ^ 2
   let q10 := q9 * q6
   let q11 := Tropic.Step.one q5
   let q12 := Tropic.Op.sub q5 q2 q10
   let q13 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q11) fun h => q2)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => Scale.res G d) fun h => q9)
     (Tropic.fork q5 5 (fun h => q10) fun h => q12)) }
   have q15 := @Iff.mp _ (Tropic.Good q5 true true q12) (Tropic.Op.leSub q5 q2 q10) u
   have q16 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q13 6 q12 19 rfl rfl) q15
   have q22 := Iff.mp (@near_zero G κ C E (X + X') p) (cancel o)
   have q23 := @Iff.mp _ (¬Tropic.Cmp q5 p q11 q6) (@Iff.refl _) q22
   have q24 := @energy_nonneg G κ C E (Ray.bend X f + Ray.bend X' (Curve.flip f))
   have q32 := Tropic.Mag.ofOne q5 q13 (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q5 q13 1 q11 19 rfl rfl)
   have q33 := Tropic.Mag.negUnit q5 q13 (Tropic.Pack.spot (Nat.pow 19 1)) q32
   have q34 := Tropic.Mag.ofUnit q5 q13 p (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) q33
   have q36 := Tropic.spot_intro q5 q13 3 (Scale.res G d) 19 rfl rfl
   have q47 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 1))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 3)) 2)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 2)))))))) 19 rfl rfl
   have q49 := fun (q1 : ¬Much p q2 1) => have q21 := (fun (q20 : ¬Tropic.Cmp q5 p q11 q2) => q1 (@Iff.mpr _ _ (@Iff.refl _) q20) :); have q26 := (fun (q19 : Tropic.Good q5 true true q2) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q21) (Tropic.Step.cmp_z _ _ _ _ q23) (Tropic.Step.sign_zero q5 q2 q24 q19) :); have q28 := (fun (q7 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 q10) => have q14 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q5 q13 5 q10 19 rfl rfl) q7 :); have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) q16 :);
     have q18 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 6 _ 19 rfl rfl) q10 _ (@Tropic.spot_intro q5 _ 5 q10 19 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 2 q2 19 rfl rfl)
     (@Tropic.Op.subRow q5 q2 q10))) _ q17 :); (Tropic.Lin.finish q5 q13 true q2 true (Tropic.Pack.spot (Nat.pow 19 2)) (@Tropic.spot_intro q5 _ 2 q2 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 6))))) q18 0 (@Tropic.checked q5 q13 _ 19 rfl rfl) q26 :) :); have q29 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) (Tropic.Step.cmp_z _ _ _ _ q23) :); have q31 := (fun
     (q3 : Tropic.Good q5 false false q6) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) q29 (Tropic.Step.prod_right q5 q9 q6 q10 rfl q3) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q13 1 q11 19 rfl rfl) _ _ (Tropic.spot_intro q5 q13 2 q2 19 rfl rfl) (Classical.byContradiction q21) (Tropic.Step.cmp_z _ _ _ _ q23) (Tropic.Mag.rootMark q5 p) :); have q40 := (fun
     (q37 : Tropic.Good q5 false false (Scale.res G d)) => have q38 := (Tropic.Step.prod_left q5 q9 q6 q10 rfl (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q5 _ q9 1 rfl) q37) :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q28) q29 q38 :) :); have q41 := (Tropic.Mag.ofPow _ _ _ _ q36 _ _ (Tropic.spot_intro q5 q13 4 q9 19 rfl rfl) _ (@Eq.refl (Scale.R G) q9) q40 :); have q42 := (Tropic.Mag.ofUnit _ _ p _ q41 :);
     have q43 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q34 2) _ (Tropic.Mag.plus _ _ _ _ q35 _ q42) :); have q44 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 2 q2 19 rfl rfl) _ _
     (Tropic.spot_intro q5 q13 5 q10 19 rfl rfl) (Classical.byContradiction q28) q29 (Tropic.Mag.twoMark q5 p) :); have q45 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q13 p _ (@Tropic.Mag.weak q5 q13 p p _ _ q36 q11 _
     (Tropic.spot_intro q5 q13 1 q11 19 rfl rfl) (@Curve.Gentle.small_res G p f d h) q40 (Tropic.Mag.rootMark q5 p)) 2) _ q44 :); have q46 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q13 p _ (@Tropic.Mag.ofMul q5 q13 q9 _
     (Tropic.spot_intro q5 q13 4 q9 19 rfl rfl) q6 _ (@Tropic.spot_intro q5 q13 0 q6 19 rfl rfl) q10 _ (Tropic.spot_intro q5 q13 5 q10 19 rfl rfl) rfl (@Tropic.Step.cmp_link q5 _ q2 q10 (Classical.byContradiction q28) q29))) _ q45 :);
     have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q6 19 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q11 19 rfl rfl) q23 q31 _ (Tropic.Mag.plus _ _ _ _ q43 _ q46) q47 :); (Tropic.Mag.finish _ _ q48 :)
   exact Classical.byContradiction q49)

theorem Splits.bend_l (h : f.Gentle p d) (o : Opp p X X') (m : Z.Mild p)
    (s : Splits p Z X X') : Splits p (Z.bend f) X X' := by
  have b : ((Z.bend f).pair X + (Z.bend f).pair X') +
        ((Z.bend h.rest).pair X + (Z.bend h.rest).pair X') =ₐ[p] 0 := by
    rw [add_add_add_comm,h.pair,h.pair,← mul_add]
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := Curve.Gentle.mod h
     let q3 := pair Z X + pair Z X'
     let q4 := Scale.res' G d q2 * q3
     have q6 := @Scale.instIsStrictOrderedRingR G
     let q7 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q6 }
     let q8 := Tropic.Step.two q7
     let q9 := q4 - 0
     let q10 : (Tropic.Basis q7) := { base := 15, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => pair Z X + pair Z X' - 0) (Tropic.fork q7 1 (fun h => Tropic.Step.one q7) fun h => Scale.res G d)) (Tropic.fork q7 4 (Tropic.fork q7 3
       (fun h => q3) fun h => q4) (Tropic.fork q7 5 (fun h => q9) fun h => Tropic.Step.zero q7)) }
     have q11 := Tropic.spot_intro q7 q10 0 (pair Z X + pair Z X' - 0) 15 rfl rfl
     have q12 := Tropic.spot_intro q7 q10 6 (Tropic.Step.zero q7) 15 rfl rfl
     have q13 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ (Tropic.spot_intro q7 q10 3 q3 15 rfl rfl) (Tropic.Op.subRow q7 q3 (Tropic.Step.zero q7))
     have q14 := Tropic.Lin.ofZero _ _ false q3 _ (Tropic.Lin.rzNeg _ _ _ q13)
     have q15 := Tropic.Lin.ofGood _ _ false q3 false _ _ q12 rfl
     have q20 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzNeg q7 q10 _ (@Tropic.Lin.radd q7 q10 q9 _ (Tropic.spot_intro q7 q10 5 q9 15 rfl rfl) _ _ q12 q4 _ (@Tropic.spot_intro q7 q10 4 q4 15 rfl rfl) (@Tropic.Op.subRow q7 q4 _)))
     have q22 := Tropic.Lin.ofGood _ _ false q9 false _ _ q12 rfl
     have q35 := Tropic.spot_intro q7 q10 1 (Tropic.Step.one q7) 15 rfl rfl
     have q36 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q35)
     have q39 := Tropic.Mag.ofUnit _ _ p _ q36
     have q40 := Tropic.spot_intro q7 q10 2 (Scale.res G d) 15 rfl rfl
     have q48 := @Iff.mp _ (¬Tropic.Cmp q7 p (Tropic.Step.one q7) (pair Z X + pair Z X' - 0)) (@Iff.refl _) s
     have q49 := Tropic.checked q7 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))))))) 15 rfl rfl
     have q51 := fun (q1 : ¬AlmostEq p q4 0) => have q25 := (fun (q24 : ¬Tropic.Cmp q7 p (Tropic.Step.one q7) q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q24) :); have q26 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q25)
       (@Tropic.Step.cmp_z q7 p _ _ (@Iff.mp _ _ (@Iff.refl _) s)) :); have q28 := (fun (q19 : ¬Tropic.Cmp q7 q8 q9 q4) => have q21 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q10 4 q4 15 rfl rfl) q19 :);
       have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 6)) q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q21 :); (Tropic.Lin.finish q7 q10 false q9 true (Tropic.Pack.spot (Nat.pow 15 5))
       (Tropic.spot_intro q7 q10 5 q9 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q23) 0 (@Tropic.checked q7 q10 _ 15 rfl rfl) q26 :) :); have q31 := (fun
       (q18 : Tropic.Good q7 false false q3) => have q29 := (Tropic.Step.prod_right q7 (Scale.res G d) q3 q4 rfl q18 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) q26 q29 :) :); have q33 := (fun
       (q5 : ¬Tropic.Cmp q7 q8 q3 (pair Z X + pair Z X' - 0)) => have q16 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q11 q5 :); have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 6)) q15 (Tropic.Pack.spot
       (Nat.pow 15 0)) q16 :); (Tropic.Lin.finish q7 q10 false q3 false (Tropic.Pack.spot (Nat.pow 15 3)) (@Tropic.spot_intro q7 _ 3 q3 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Lin.plus _ _ _ _ _ q14 _ q17) 0
       (@Tropic.checked q7 q10 _ 15 rfl rfl) q31 :) :); have q34 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q31 :); have q37 := (Tropic.Mag.weak _ _ _ _ _ _ q35 _ _ (Tropic.spot_intro q7 q10 5 q9 15 rfl rfl)
       (Classical.byContradiction q25) (@Tropic.Step.cmp_z q7 p _ _ (@Iff.mp _ _ (@Iff.refl _) s)) (Tropic.Mag.rootMark q7 p) :); have q38 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q10 p _ (@Tropic.Mag.ofMul q7 q10 _ _
       (@Tropic.spot_intro q7 q10 2 _ 15 rfl rfl) q3 _ (Tropic.spot_intro q7 q10 3 q3 15 rfl rfl) q4 _ (Tropic.spot_intro q7 q10 4 q4 15 rfl rfl) rfl (@Tropic.Step.cmp_link q7 q8 q9 q4 (Classical.byContradiction q28) q26))) _ q37 :);
       have q44 := (fun (q41 : Tropic.Good q7 false false (Scale.res G d)) => have q42 := (Tropic.Step.prod_left q7 (Scale.res G d) q3 q4 rfl q41 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) q26 q42 :) :);
       have q45 := (Tropic.Mag.weak _ _ _ _ _ _ q40 _ _ q35 (Curve.Gentle.small_res h) q44 (Tropic.Mag.rootMark q7 p) :); have q46 := (Tropic.Mag.plus _ _ _ _ q45 _ (@Tropic.Mag.plus q7 q10 p _ (@Tropic.Mag.weak q7 q10 p q8 q9 _
       (Tropic.spot_intro q7 q10 5 q9 15 rfl rfl) q4 _ (Tropic.spot_intro q7 q10 4 q4 15 rfl rfl) (Classical.byContradiction q28) q26 (@Tropic.Mag.twoMark q7 p)) _ (@Tropic.Mag.weak q7 q10 p q8 q3 _
       (Tropic.spot_intro q7 q10 3 q3 15 rfl rfl) _ _ q11 (Classical.byContradiction q33) q31 (@Tropic.Mag.twoMark q7 p))) :); have q47 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q39 _ q38) _ q46 :);
       have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q35 q48 q34 _ q47 q49 :); (Tropic.Mag.finish _ _ q50 :)
     exact Classical.byContradiction q51)
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @Scale.instIsStrictOrderedRingR G
   let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
   let q5 := pair (bend Z (Curve.Gentle.rest h)) X + pair (bend Z (Curve.Gentle.rest h)) X'
   let q6 := q5 - 0
   let q7 := max q6 0
   let q8 := Tropic.Op.sub q4 q7 q6
   let q9 := pair (bend Z f) X + pair (bend Z f) X'
   let q10 := q9 - 0
   let q11 := max q10 0
   let q12 := Tropic.Step.one q4
   let q13 := Tropic.Step.zero q4
   let q14 := q9 + q5
   let q15 := q14 - 0
   let q16 := Tropic.Op.sub q4 q7 q13
   let q17 : (Tropic.Basis q4) := { base := 29, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q11) (Tropic.fork q4 1 (fun h => q12) fun h => q10)) (Tropic.fork q4 3 (fun h => q8) (Tropic.fork q4 4 (fun h => q13)
                                      fun h => q9))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => q5) (Tropic.fork q4 7 (fun h => q14) fun h => q15)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 q11 q10) fun h => q6)
     (Tropic.fork q4 11 (fun h => q7) fun h => q16))) }
   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q17 5 q9 29 rfl rfl) _ _ (Tropic.spot_intro q4 q17 6 q5 29 rfl rfl) _ _ (Tropic.spot_intro q4 q17 7 q14 29 rfl rfl) (@Eq.refl (Scale.R G) q14)
   have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q17 8 q15 29 rfl rfl) _ _ (Tropic.spot_intro q4 q17 4 q13 29 rfl rfl) _ _ (Tropic.spot_intro q4 q17 7 q14 29 rfl rfl) (Tropic.Op.subRow q4 q14 q13)
   have q20 := Tropic.Lin.rzPlus _ _ _ q18 _ (Tropic.Lin.rzNeg _ _ _ q19)
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 _ q10 _ (@Tropic.spot_intro q4 _ 2 q10 29 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 4 _ 29 rfl rfl) q9 _ (@Tropic.spot_intro q4 _ 5 q9 29 rfl rfl) (@Tropic.Op.subRow q4 q9 _)) _ q20
   have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q17 10 q6 29 rfl rfl) _ _ (Tropic.spot_intro q4 q17 4 q13 29 rfl rfl) _ _ (Tropic.spot_intro q4 q17 6 q5 29 rfl rfl) (Tropic.Op.subRow q4 q5 q13)
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q17 _ (@Tropic.Lin.radd q4 q17 _ _ (@Tropic.spot_intro q4 q17 9 _ 29 rfl rfl) q10 _ (@Tropic.spot_intro q4 q17 2 q10 29 rfl rfl) q11 _ (@Tropic.spot_intro q4 q17 0 q11 29 rfl rfl)
     (@Tropic.Op.subRow q4 q11 q10))) _ q22
   have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q17 12 q16 29 rfl rfl) _ _ (Tropic.spot_intro q4 q17 4 q13 29 rfl rfl) _ _ (Tropic.spot_intro q4 q17 11 q7 29 rfl rfl) (Tropic.Op.subRow q4 q7 q13)
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q17 _ (@Tropic.Lin.radd q4 q17 q8 _ (@Tropic.spot_intro q4 q17 3 q8 29 rfl rfl) q6 _ (Tropic.spot_intro q4 q17 10 q6 29 rfl rfl) q7 _ (@Tropic.spot_intro q4 q17 11 q7 29 rfl rfl)
     (@Tropic.Op.subRow q4 q7 q6))) _ q24
   have q26 := Tropic.Lin.rzPlus _ _ _ q21 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q25)
   have q27 := Tropic.Step.of_zero _ _ true (@Eq.refl (Scale.R G) q13)
   have q28 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q4 q17 4 q13 29 rfl rfl) q27
   have q29 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) q28 2
   let q32 := Tropic.Step.two q4
   have q35 := Opp.upper o (Mild.bend (Curve.Gentle.rest_gentle h) m)
   have q36 := @Iff.mp _ (¬Tropic.Cmp q4 p q12 q7) (@Iff.refl _) q35
   have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q17 _ (@Tropic.Lin.radd q4 q17 q10 _ (Tropic.spot_intro q4 q17 2 q10 29 rfl rfl) q13 _ (Tropic.spot_intro q4 q17 4 q13 29 rfl rfl) q9 _ (Tropic.spot_intro q4 q17 5 q9 29 rfl rfl)
     (@Tropic.Op.subRow q4 q9 q13))) _ (@Tropic.Lin.rzNeg q4 q17 _ q18)
   have q42 := Tropic.Lin.rzPlus _ _ _ q19 _ (@Tropic.Lin.rzPlus q4 q17 _ (@Tropic.Lin.rzNeg q4 q17 _ q22) _ (@Tropic.Lin.radd q4 q17 q8 _ (@Tropic.spot_intro q4 q17 3 q8 29 rfl rfl) q6 _ (Tropic.spot_intro q4 q17 10 q6 29 rfl rfl) q7 _
     (Tropic.spot_intro q4 q17 11 q7 29 rfl rfl) (@Tropic.Op.subRow q4 q7 q6)))
   have q43 := Tropic.Lin.ofZero _ _ false q10 _ (Tropic.Lin.rzPlus _ _ _ q41 _ q42)
   have q44 := Tropic.Lin.ofGood _ _ false q10 false _ _ (Tropic.spot_intro q4 q17 4 q13 29 rfl rfl) rfl
   have q45 := Tropic.Lin.plus _ _ _ _ _ q43 (Tropic.Pack.spot (Nat.pow 29 4)) q44
   have q66 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q4 q17 9 _ 29 rfl rfl) (Tropic.Op.maxX q4 q10 q13)
   have q78 := @Iff.mp _ (¬Tropic.Cmp q4 p q12 q11) (@Iff.refl _) (Opp.upper o (Mild.bend h m))
   have q79 := Tropic.checked q4 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))))))) 29 rfl rfl
   have q81 := fun (q1 : ¬Splits p (bend Z f) X X') => have q34 := (fun (q33 : ¬Tropic.Cmp q4 p q12 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q33) :); have q37 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34)
     (Tropic.Step.cmp_z _ _ _ _ q36) :); have q39 := (fun (q31 : Tropic.Cmp q4 q32 q10 q15) => have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q17 8 q15 29 rfl rfl) _ _ (Tropic.spot_intro q4 q17 1 q12 29 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) b) (Tropic.Step.cmp_link _ _ _ _ q31 q37) _ (@Tropic.Mag.plus q4 q17 p _ (@Tropic.Mag.weak q4 q17 p p q12 _ (Tropic.spot_intro q4 q17 1 q12 29 rfl rfl) q10 _ (Tropic.spot_intro q4 q17 2 q10 29 rfl rfl)
     (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q36) (@Tropic.Mag.rootMark q4 p)) _ (@Tropic.Mag.weak q4 q17 p q32 q10 _ (Tropic.spot_intro q4 q17 2 q10 29 rfl rfl) q15 _ (Tropic.spot_intro q4 q17 8 q15 29 rfl rfl) q31 q37
     (@Tropic.Mag.twoMark q4 p))) (@Tropic.checked q4 q17 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q38 :) :); have q46 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q17 8 q15 29 rfl rfl) q39 :); have q49 := (fun
     (q47 : Tropic.Cmp q4 q32 q10 q7) => have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q17 11 q7 29 rfl rfl) _ _ (Tropic.spot_intro q4 q17 1 q12 29 rfl rfl) q36 (Tropic.Step.cmp_link _ _ _ _ q47 q37) _
     (@Tropic.Mag.plus q4 q17 p _ (@Tropic.Mag.weak q4 q17 p p q12 _ (Tropic.spot_intro q4 q17 1 q12 29 rfl rfl) q10 _ (Tropic.spot_intro q4 q17 2 q10 29 rfl rfl) (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q36)
     (@Tropic.Mag.rootMark q4 p)) _ (@Tropic.Mag.weak q4 q17 p q32 q10 _ (Tropic.spot_intro q4 q17 2 q10 29 rfl rfl) q7 _ (Tropic.spot_intro q4 q17 11 q7 29 rfl rfl) q47 q37 (@Tropic.Mag.twoMark q4 p)))
     (@Tropic.checked q4 q17 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q48 :) :); have q50 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q17 11 q7 29 rfl rfl) q49 :); have q55 := (fun (q40 : ¬Tropic.Cmp q4 q32 q10 q8) =>
     have q51 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q17 3 q8 29 rfl rfl) q40 :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 11)) q50 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 3))) q51 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) q46 _ q52 :); (Tropic.Lin.finish q4 q17 false q10 true (Tropic.Pack.spot (Nat.pow 29 2))
     (Tropic.spot_intro q4 q17 2 q10 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.spot
     (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3))
     (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))))))) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 29 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))))) (Tropic.Lin.plus _ _ _ _ _ q45 _ q53) 0 (@Tropic.checked q4 q17 _ 29 rfl rfl) q37 :) :); have q56 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q55) q37 :); have q59 := (fun (q30 : Tropic.Promo q4 false q8 q15) => have q57 := (Tropic.Step.cmp_link _ q32 _ _ (Tropic.Step.promo_cmp _ _ _ _ q30) q56 :); have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q17 8 q15 29 rfl rfl) _ _ (Tropic.spot_intro q4 q17 2 q10 29 rfl rfl) q39 q57 _ (@Tropic.Mag.plus q4 q17 q32 _ (@Tropic.Mag.weak q4 q17 q32 q32 q10 _ (Tropic.spot_intro q4 q17 2 q10 29 rfl rfl) q8 _
     (Tropic.spot_intro q4 q17 3 q8 29 rfl rfl) (Classical.byContradiction q55) q37 (@Tropic.Mag.rootMark q4 q32)) _ (@Tropic.Mag.weak q4 q17 q32 q32 q8 _ (Tropic.spot_intro q4 q17 3 q8 29 rfl rfl) q15 _
     (Tropic.spot_intro q4 q17 8 q15 29 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q30) q56 (@Tropic.Mag.rootMark q4 q32))) (@Tropic.checked q4 q17 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q58 :) :);
     have q60 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q17 8 q15 29 rfl rfl) q59 :); have q61 := (Tropic.Lin.plus _ _ _ _ _ q29 (Tropic.Pack.spot (Nat.pow 29 8)) q60 :); have q62 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q8 _ q26) _ q61 :); have q64 := (Tropic.Step.of_zero _ q16 true (Tropic.Op.maxComp q4 q6 q13 q56) :); have q65 := (Tropic.Lin.ofGood q4 q17 true q8 true q16 (Tropic.Pack.spot (Nat.pow 29 12))
     (Tropic.spot_intro q4 q17 12 q16 29 rfl rfl) q64 :); have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 9)) q66 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) q65 :); have q72 := (fun
     (q69 : Tropic.Good q4 true true q8) => have q70 := (Tropic.Step.sign_zero _ q8 (Tropic.Op.maxX q4 q6 q13) q69 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q55) q37 q70 :) :); have q74 := (fun
     (q2 : ¬Tropic.Promo q4 true q8 q11) => have q63 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q17 0 q11 29 rfl rfl) q2 :); have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 0))) q63 _ q67 :); (Tropic.Lin.finish q4 q17 true q8 true (Tropic.Pack.spot (Nat.pow 29 3)) (@Tropic.spot_intro q4 _ 3 q8 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5))
     (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 7))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot
     (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) 2) (Tropic.Pack.spot (Nat.pow 29 8)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12)))))) (Tropic.Lin.plus _ _ _ _ _ q62 _ q68) 0
     (@Tropic.checked q4 q17 _ 29 rfl rfl) q72 :) :); have q75 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q74) :); have q76 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q17 1 q12 29 rfl rfl) _ _
     (Tropic.spot_intro q4 q17 2 q10 29 rfl rfl) (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q36) (Tropic.Mag.rootMark q4 p) :); have q77 := (Tropic.Mag.plus _ _ _ _ q76 _ (@Tropic.Mag.plus q4 q17 p _
     (@Tropic.Mag.weak q4 q17 p q32 q10 _ (Tropic.spot_intro q4 q17 2 q10 29 rfl rfl) q8 _ (Tropic.spot_intro q4 q17 3 q8 29 rfl rfl) (Classical.byContradiction q55) q37 (@Tropic.Mag.twoMark q4 p)) _ (@Tropic.Mag.weak q4 q17 p q32 q8 _
     (Tropic.spot_intro q4 q17 3 q8 29 rfl rfl) q11 _ (Tropic.spot_intro q4 q17 0 q11 29 rfl rfl) q75 q56 (@Tropic.Mag.twoMark q4 p))) :); have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q17 0 q11 29 rfl rfl) _ _
     (Tropic.spot_intro q4 q17 1 q12 29 rfl rfl) q78 (Tropic.Step.cmp_link _ q32 _ _ q75 q56) _ q77 q79 :); (Tropic.Mag.finish _ _ q80 :)
   exact Classical.byContradiction q81)

theorem Splits.bend_r (h : f.Gentle p d) (o : Opp p X X') (m : Z.Mild p)
    (s : Splits p Z X X') : Splits p Z (X.bend f) (X'.bend f.flip) := by
  have b : (Z.pair (X.bend f) + Z.pair (X'.bend f.flip)) +
        (Z.pair (X.bend h.rest) + Z.pair (X'.bend h.rest.flip)) =ₐ[p] 0 := by
    rw [Z.pair_comm,Z.pair_comm,Z.pair_comm,Z.pair_comm,
      add_add_add_comm,h.pair,h.pair_flip,← mul_add]
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := Curve.Gentle.mod h
     let q3 := pair X Z + pair X' Z
     let q4 := Scale.res' G d q2 * q3
     have q6 := @Scale.instIsStrictOrderedRingR G
     let q7 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q6 }
     let q8 := Tropic.Step.two q7
     let q9 := q4 - 0
     let q10 : (Tropic.Basis q7) := { base := 15, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => pair X Z + pair X' Z - 0) (Tropic.fork q7 1 (fun h => Tropic.Step.one q7) fun h => Scale.res G d)) (Tropic.fork q7 4 (Tropic.fork q7 3
       (fun h => q3) fun h => q4) (Tropic.fork q7 5 (fun h => q9) fun h => Tropic.Step.zero q7)) }
     have q11 := Tropic.spot_intro q7 q10 0 (pair X Z + pair X' Z - 0) 15 rfl rfl
     have q12 := Tropic.spot_intro q7 q10 6 (Tropic.Step.zero q7) 15 rfl rfl
     have q13 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ (Tropic.spot_intro q7 q10 3 q3 15 rfl rfl) (Tropic.Op.subRow q7 q3 (Tropic.Step.zero q7))
     have q14 := Tropic.Lin.ofZero _ _ false q3 _ (Tropic.Lin.rzNeg _ _ _ q13)
     have q15 := Tropic.Lin.ofGood _ _ false q3 false _ _ q12 rfl
     have q20 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzNeg q7 q10 _ (@Tropic.Lin.radd q7 q10 q9 _ (Tropic.spot_intro q7 q10 5 q9 15 rfl rfl) _ _ q12 q4 _ (@Tropic.spot_intro q7 q10 4 q4 15 rfl rfl) (@Tropic.Op.subRow q7 q4 _)))
     have q22 := Tropic.Lin.ofGood _ _ false q9 false _ _ q12 rfl
     have q35 := Tropic.spot_intro q7 q10 1 (Tropic.Step.one q7) 15 rfl rfl
     have q36 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q35)
     have q39 := Tropic.Mag.ofUnit _ _ p _ q36
     have q40 := Tropic.spot_intro q7 q10 2 (Scale.res G d) 15 rfl rfl
     have q48 := @Iff.mp _ (¬Tropic.Cmp q7 p (Tropic.Step.one q7) (pair X Z + pair X' Z - 0)) (@Iff.refl _) (eq s)
     have q49 := Tropic.checked q7 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))))))) 15 rfl rfl
     have q51 := fun (q1 : ¬AlmostEq p q4 0) => have q25 := (fun (q24 : ¬Tropic.Cmp q7 p (Tropic.Step.one q7) q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q24) :); have q26 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q25)
       (@Tropic.Step.cmp_z q7 p _ _ (@Iff.mp _ _ (@Iff.refl _) (@eq G κ C E p X X' Z s))) :); have q28 := (fun (q19 : ¬Tropic.Cmp q7 q8 q9 q4) => have q21 := (Tropic.Lin.ofSmall _ _ false _ true _ _
       (Tropic.spot_intro q7 q10 4 q4 15 rfl rfl) q19 :); have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 6)) q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q21 :); (Tropic.Lin.finish q7 q10 false q9 true
       (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q7 q10 5 q9 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 6)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q23) 0
       (@Tropic.checked q7 q10 _ 15 rfl rfl) q26 :) :); have q31 := (fun (q18 : Tropic.Good q7 false false q3) => have q29 := (Tropic.Step.prod_right q7 (Scale.res G d) q3 q4 rfl q18 :); (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q28) q26 q29 :) :); have q33 := (fun (q5 : ¬Tropic.Cmp q7 q8 q3 (pair X Z + pair X' Z - 0)) => have q16 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q11 q5 :); have q17 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.spot (Nat.pow 15 6)) q15 (Tropic.Pack.spot (Nat.pow 15 0)) q16 :); (Tropic.Lin.finish q7 q10 false q3 false (Tropic.Pack.spot (Nat.pow 15 3)) (@Tropic.spot_intro q7 _ 3 q3 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot
       (Nat.pow 15 0)))) (Tropic.Lin.plus _ _ _ _ _ q14 _ q17) 0 (@Tropic.checked q7 q10 _ 15 rfl rfl) q31 :) :); have q34 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q31 :);
       have q37 := (Tropic.Mag.weak _ _ _ _ _ _ q35 _ _ (Tropic.spot_intro q7 q10 5 q9 15 rfl rfl) (Classical.byContradiction q25) (@Tropic.Step.cmp_z q7 p _ _ (@Iff.mp _ _ (@Iff.refl _) (@eq G κ C E p X X' Z s)))
       (Tropic.Mag.rootMark q7 p) :); have q38 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q10 p _ (@Tropic.Mag.ofMul q7 q10 _ _ (@Tropic.spot_intro q7 q10 2 _ 15 rfl rfl) q3 _ (Tropic.spot_intro q7 q10 3 q3 15 rfl rfl) q4 _
       (Tropic.spot_intro q7 q10 4 q4 15 rfl rfl) rfl (@Tropic.Step.cmp_link q7 q8 q9 q4 (Classical.byContradiction q28) q26))) _ q37 :); have q44 := (fun (q41 : Tropic.Good q7 false false (Scale.res G d)) =>
       have q42 := (Tropic.Step.prod_left q7 (Scale.res G d) q3 q4 rfl q41 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) q26 q42 :) :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _ q40 _ _ q35 (Curve.Gentle.small_res h) q44
       (Tropic.Mag.rootMark q7 p) :); have q46 := (Tropic.Mag.plus _ _ _ _ q45 _ (@Tropic.Mag.plus q7 q10 p _ (@Tropic.Mag.weak q7 q10 p q8 q9 _ (Tropic.spot_intro q7 q10 5 q9 15 rfl rfl) q4 _ (Tropic.spot_intro q7 q10 4 q4 15 rfl rfl)
       (Classical.byContradiction q28) q26 (@Tropic.Mag.twoMark q7 p)) _ (@Tropic.Mag.weak q7 q10 p q8 q3 _ (Tropic.spot_intro q7 q10 3 q3 15 rfl rfl) _ _ q11 (Classical.byContradiction q33) q31 (@Tropic.Mag.twoMark q7 p))) :);
       have q47 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q39 _ q38) _ q46 :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q35 q48 q34 _ q47 q49 :); (Tropic.Mag.finish _ _ q50 :)
     exact Classical.byContradiction q51)
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @Scale.instIsStrictOrderedRingR G
   let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
   let q5 := pair Z (bend X (Curve.Gentle.rest h)) + pair Z (bend X' (Curve.flip (Curve.Gentle.rest h)))
   let q6 := q5 - 0
   let q7 := max q6 0
   let q8 := Tropic.Op.sub q4 q7 q6
   let q9 := pair Z (bend X f) + pair Z (bend X' (Curve.flip f))
   let q10 := q9 - 0
   let q11 := max q10 0
   let q12 := Tropic.Step.one q4
   let q13 := Tropic.Step.zero q4
   let q14 := q9 + q5
   let q15 := q14 - 0
   let q16 := Tropic.Op.sub q4 q7 q13
   let q17 : (Tropic.Basis q4) := { base := 29, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q11) (Tropic.fork q4 1 (fun h => q12) fun h => q10)) (Tropic.fork q4 3 (fun h => q8) (Tropic.fork q4 4 (fun h => q13)
                                      fun h => q9))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => q5) (Tropic.fork q4 7 (fun h => q14) fun h => q15)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 q11 q10) fun h => q6)
     (Tropic.fork q4 11 (fun h => q7) fun h => q16))) }
   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q17 5 q9 29 rfl rfl) _ _ (Tropic.spot_intro q4 q17 6 q5 29 rfl rfl) _ _ (Tropic.spot_intro q4 q17 7 q14 29 rfl rfl) (@Eq.refl (Scale.R G) q14)
   have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q17 8 q15 29 rfl rfl) _ _ (Tropic.spot_intro q4 q17 4 q13 29 rfl rfl) _ _ (Tropic.spot_intro q4 q17 7 q14 29 rfl rfl) (Tropic.Op.subRow q4 q14 q13)
   have q20 := Tropic.Lin.rzPlus _ _ _ q18 _ (Tropic.Lin.rzNeg _ _ _ q19)
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 _ q10 _ (@Tropic.spot_intro q4 _ 2 q10 29 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 4 _ 29 rfl rfl) q9 _ (@Tropic.spot_intro q4 _ 5 q9 29 rfl rfl) (@Tropic.Op.subRow q4 q9 _)) _ q20
   have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q17 10 q6 29 rfl rfl) _ _ (Tropic.spot_intro q4 q17 4 q13 29 rfl rfl) _ _ (Tropic.spot_intro q4 q17 6 q5 29 rfl rfl) (Tropic.Op.subRow q4 q5 q13)
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q17 _ (@Tropic.Lin.radd q4 q17 _ _ (@Tropic.spot_intro q4 q17 9 _ 29 rfl rfl) q10 _ (@Tropic.spot_intro q4 q17 2 q10 29 rfl rfl) q11 _ (@Tropic.spot_intro q4 q17 0 q11 29 rfl rfl)
     (@Tropic.Op.subRow q4 q11 q10))) _ q22
   have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q17 12 q16 29 rfl rfl) _ _ (Tropic.spot_intro q4 q17 4 q13 29 rfl rfl) _ _ (Tropic.spot_intro q4 q17 11 q7 29 rfl rfl) (Tropic.Op.subRow q4 q7 q13)
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q17 _ (@Tropic.Lin.radd q4 q17 q8 _ (@Tropic.spot_intro q4 q17 3 q8 29 rfl rfl) q6 _ (Tropic.spot_intro q4 q17 10 q6 29 rfl rfl) q7 _ (@Tropic.spot_intro q4 q17 11 q7 29 rfl rfl)
     (@Tropic.Op.subRow q4 q7 q6))) _ q24
   have q26 := Tropic.Lin.rzPlus _ _ _ q21 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q25)
   have q27 := Tropic.Step.of_zero _ _ true (@Eq.refl (Scale.R G) q13)
   have q28 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q4 q17 4 q13 29 rfl rfl) q27
   have q29 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) q28 2
   let q32 := Tropic.Step.two q4
   have q35 := Opp.upper (Opp.bend (Curve.Gentle.rest_gentle h) o) m
   have q36 := @Iff.mp _ (¬Tropic.Cmp q4 p q12 q7) (@Iff.refl _) q35
   have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q17 _ (@Tropic.Lin.radd q4 q17 q10 _ (Tropic.spot_intro q4 q17 2 q10 29 rfl rfl) q13 _ (Tropic.spot_intro q4 q17 4 q13 29 rfl rfl) q9 _ (Tropic.spot_intro q4 q17 5 q9 29 rfl rfl)
     (@Tropic.Op.subRow q4 q9 q13))) _ (@Tropic.Lin.rzNeg q4 q17 _ q18)
   have q42 := Tropic.Lin.rzPlus _ _ _ q19 _ (@Tropic.Lin.rzPlus q4 q17 _ (@Tropic.Lin.rzNeg q4 q17 _ q22) _ (@Tropic.Lin.radd q4 q17 q8 _ (@Tropic.spot_intro q4 q17 3 q8 29 rfl rfl) q6 _ (Tropic.spot_intro q4 q17 10 q6 29 rfl rfl) q7 _
     (Tropic.spot_intro q4 q17 11 q7 29 rfl rfl) (@Tropic.Op.subRow q4 q7 q6)))
   have q43 := Tropic.Lin.ofZero _ _ false q10 _ (Tropic.Lin.rzPlus _ _ _ q41 _ q42)
   have q44 := Tropic.Lin.ofGood _ _ false q10 false _ _ (Tropic.spot_intro q4 q17 4 q13 29 rfl rfl) rfl
   have q45 := Tropic.Lin.plus _ _ _ _ _ q43 (Tropic.Pack.spot (Nat.pow 29 4)) q44
   have q66 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q4 q17 9 _ 29 rfl rfl) (Tropic.Op.maxX q4 q10 q13)
   have q78 := @Iff.mp _ (¬Tropic.Cmp q4 p q12 q11) (@Iff.refl _) (Opp.upper (Opp.bend h o) m)
   have q79 := Tropic.checked q4 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))))))) 29 rfl rfl
   have q81 := fun (q1 : ¬Splits p Z (bend X f) (bend X' (Curve.flip f))) => have q34 := (fun (q33 : ¬Tropic.Cmp q4 p q12 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q33) :); have q37 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q36) :); have q39 := (fun (q31 : Tropic.Cmp q4 q32 q10 q15) => have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q17 8 q15 29 rfl rfl) _ _
     (Tropic.spot_intro q4 q17 1 q12 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) b) (Tropic.Step.cmp_link _ _ _ _ q31 q37) _ (@Tropic.Mag.plus q4 q17 p _ (@Tropic.Mag.weak q4 q17 p p q12 _ (Tropic.spot_intro q4 q17 1 q12 29 rfl rfl) q10 _
     (Tropic.spot_intro q4 q17 2 q10 29 rfl rfl) (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q36) (@Tropic.Mag.rootMark q4 p)) _ (@Tropic.Mag.weak q4 q17 p q32 q10 _ (Tropic.spot_intro q4 q17 2 q10 29 rfl rfl) q15 _
     (Tropic.spot_intro q4 q17 8 q15 29 rfl rfl) q31 q37 (@Tropic.Mag.twoMark q4 p))) (@Tropic.checked q4 q17 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q38 :) :); have q46 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q4 q17 8 q15 29 rfl rfl) q39 :); have q49 := (fun (q47 : Tropic.Cmp q4 q32 q10 q7) => have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q17 11 q7 29 rfl rfl) _ _
     (Tropic.spot_intro q4 q17 1 q12 29 rfl rfl) q36 (Tropic.Step.cmp_link _ _ _ _ q47 q37) _ (@Tropic.Mag.plus q4 q17 p _ (@Tropic.Mag.weak q4 q17 p p q12 _ (Tropic.spot_intro q4 q17 1 q12 29 rfl rfl) q10 _
     (Tropic.spot_intro q4 q17 2 q10 29 rfl rfl) (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q36) (@Tropic.Mag.rootMark q4 p)) _ (@Tropic.Mag.weak q4 q17 p q32 q10 _ (Tropic.spot_intro q4 q17 2 q10 29 rfl rfl) q7 _
     (Tropic.spot_intro q4 q17 11 q7 29 rfl rfl) q47 q37 (@Tropic.Mag.twoMark q4 p))) (@Tropic.checked q4 q17 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q48 :) :); have q50 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q4 q17 11 q7 29 rfl rfl) q49 :); have q55 := (fun (q40 : ¬Tropic.Cmp q4 q32 q10 q8) => have q51 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q17 3 q8 29 rfl rfl) q40 :);
     have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 11)) q50 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) q51 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 8))) q46 _ q52 :); (Tropic.Lin.finish q4 q17 false q10 true (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro q4 q17 2 q10 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot
     (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))))))) (Tropic.Pack.spot (Nat.pow 29 4)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))))) (Tropic.Lin.plus _ _ _ _ _ q45 _ q53) 0
     (@Tropic.checked q4 q17 _ 29 rfl rfl) q37 :) :); have q56 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q55) q37 :); have q59 := (fun (q30 : Tropic.Promo q4 false q8 q15) => have q57 := (Tropic.Step.cmp_link _ q32 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q30) q56 :); have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q17 8 q15 29 rfl rfl) _ _ (Tropic.spot_intro q4 q17 2 q10 29 rfl rfl) q39 q57 _ (@Tropic.Mag.plus q4 q17 q32 _
     (@Tropic.Mag.weak q4 q17 q32 q32 q10 _ (Tropic.spot_intro q4 q17 2 q10 29 rfl rfl) q8 _ (Tropic.spot_intro q4 q17 3 q8 29 rfl rfl) (Classical.byContradiction q55) q37 (@Tropic.Mag.rootMark q4 q32)) _
     (@Tropic.Mag.weak q4 q17 q32 q32 q8 _ (Tropic.spot_intro q4 q17 3 q8 29 rfl rfl) q15 _ (Tropic.spot_intro q4 q17 8 q15 29 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q30) q56 (@Tropic.Mag.rootMark q4 q32)))
     (@Tropic.checked q4 q17 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q58 :) :); have q60 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q17 8 q15 29 rfl rfl) q59 :); have q61 := (Tropic.Lin.plus _ _ _ _ _ q29 (Tropic.Pack.spot
     (Nat.pow 29 8)) q60 :); have q62 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q26) _ q61 :); have q64 := (Tropic.Step.of_zero _ q16 true (Tropic.Op.maxComp q4 q6 q13 q56) :);
     have q65 := (Tropic.Lin.ofGood q4 q17 true q8 true q16 (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.spot_intro q4 q17 12 q16 29 rfl rfl) q64 :); have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 9)) q66 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 12))) q65 :); have q72 := (fun (q69 : Tropic.Good q4 true true q8) => have q70 := (Tropic.Step.sign_zero _ q8 (Tropic.Op.maxX q4 q6 q13) q69 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q55) q37 q70 :) :); have q74 := (fun (q2 : ¬Tropic.Promo q4 true q8 q11) => have q63 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q17 0 q11 29 rfl rfl) q2 :);
     have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) q63 _ q67 :); (Tropic.Lin.finish q4 q17 true q8 true (Tropic.Pack.spot (Nat.pow 29 3)) (@Tropic.spot_intro q4 _ 3 q8 29 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 4))) 2) (Tropic.Pack.spot (Nat.pow 29 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 12)))))) (Tropic.Lin.plus _ _ _ _ _ q62 _ q68) 0 (@Tropic.checked q4 q17 _ 29 rfl rfl) q72 :) :); have q75 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q74) :); have q76 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q17 1 q12 29 rfl rfl) _ _ (Tropic.spot_intro q4 q17 2 q10 29 rfl rfl) (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q36) (Tropic.Mag.rootMark q4 p) :); have q77 := (Tropic.Mag.plus _ _ _ _ q76 _
     (@Tropic.Mag.plus q4 q17 p _ (@Tropic.Mag.weak q4 q17 p q32 q10 _ (Tropic.spot_intro q4 q17 2 q10 29 rfl rfl) q8 _ (Tropic.spot_intro q4 q17 3 q8 29 rfl rfl) (Classical.byContradiction q55) q37 (@Tropic.Mag.twoMark q4 p)) _
     (@Tropic.Mag.weak q4 q17 p q32 q8 _ (Tropic.spot_intro q4 q17 3 q8 29 rfl rfl) q11 _ (Tropic.spot_intro q4 q17 0 q11 29 rfl rfl) q75 q56 (@Tropic.Mag.twoMark q4 p))) :); have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q17 0 q11 29 rfl rfl) _ _ (Tropic.spot_intro q4 q17 1 q12 29 rfl rfl) q78 (Tropic.Step.cmp_link _ q32 _ _ q75 q56) _ q77 q79 :); (Tropic.Mag.finish _ _ q80 :)
   exact Classical.byContradiction q81)

end Ray
namespace Bay

variable {F : Bay E p} {f : Curve G} {d} (h : f.Gentle p d)
include h

theorem Cal.bend (m : F.Cal X) : F.Cal (X.bend f) :=
  ⟨m.mild.bend h, fun a => (m.splits a).bend_l h (F.beam a).opp m.mild⟩

theorem Beam.bend (b : F.Beam X X') : F.Beam (X.bend f) (X'.bend f.flip) :=
  ⟨b.fst.bend h,b.snd.bend h.flip,fun t => (b.splits t).bend_r h b.opp t.mild⟩

theorem Span.bend (b : F.Span X) : F.Span (X.bend f) :=
  (b.choose_spec.bend h).span

end Bay
end OAI.NumberTheory.RankCircuits.XTR.Lab
