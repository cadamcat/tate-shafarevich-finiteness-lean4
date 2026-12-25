-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Lens.Sight
public import OAI.NumberTheory.RankCircuits.Rectangle.Lens.Spark

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}
variable {z} {s t : Slot} {k : ℕˢ}

namespace Hinge
variable (h : z.Hinge s t p k)
include h

lemma fourth_slits :
    z.stroke 4 ◃ z.plain (p := p) s ≤ z.slit s t ∧
    z.stroke 4 ◃ z.plain (p := p) t ≤ z.slit t s := by
  have l : (1 : ℕˢ) ≤ 4 := by norm_num
  exact ⟨(z.stroke_anti l _).trans h.stroke_slits.1,(z.stroke_anti l _).trans h.stroke_slits.2⟩

lemma ker_Hi_above {e : ℕˢ} (l : (s.t + t.t / p.num^k) * p.log ≤ₐ[z.G.v] z.fare p e) :
    (z.rowPower t p .canon e).range ≤ (z.sightHi s t p).ker := by
  obtain ⟨g,c,a⟩ := h.slit_high_above
  exact (z.rowPower_anti h.has h.high z.valid_canon
    (e := g) (by (set_option backward.isDefEq.respectTransparency false in
                  rename_i qi1 _
                  let q2 := z.toParams
                  let q3 := q2.toSettings
                  let q4 := Scale.v q3.G
                  let q5 := fare q2 p (hnatCast g)
                  let q6 := fare q2 p (hnatCast e)
                  have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                  let q10 := q5 - q6
                  let q11 := max q10 0
                  let q12 := Tropic.Op.sub q9 q11 (Tropic.Step.zero q9)
                  let q13 := (Slot.t s + Slot.t t / HPrime.num p ^ k) * HPrime.log p
                  let q14 := Tropic.Step.one q9
                  let q15 : (Tropic.Basis q9) := { base := 25, env := Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q5 - q13) (Tropic.fork q9 1 (fun h => q14) fun h => q11)) (Tropic.fork q9 3 (fun h => q12)
                                                     (Tropic.fork q9 4 (fun h => q10) fun h => hintCast (hnatCast e) * HPrime.log p / hnatCast q3.n))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => hintCast
                    (hnatCast g) * HPrime.log p / hnatCast q3.n) (Tropic.fork q9 7 (fun h => Tropic.Op.sub q9 q11 q10) fun h => Tropic.Step.zero q9)) (Tropic.fork q9 10 (Tropic.fork q9 9 (fun h => q13 - q6) fun h => q13) (Tropic.fork q9 11
                    (fun h => Tropic.Op.sub q9 (max (q13 - q6) 0) (q13 - q6)) fun h => max (q13 - q6) 0))) }
                  have q16 := Tropic.spot_intro q9 q15 7 (Tropic.Op.sub q9 q11 q10) 25 rfl rfl
                  have q17 := Tropic.Lin.radd _ _ _ _ q16 _ _ (Tropic.spot_intro q9 q15 4 q10 25 rfl rfl) _ _ (Tropic.spot_intro q9 q15 2 q11 25 rfl rfl) (Tropic.Op.subRow q9 q11 q10)
                  have q18 := Tropic.spot_intro q9 q15 8 (Tropic.Step.zero q9) 25 rfl rfl
                  have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q15 3 q12 25 rfl rfl) _ _ q18 _ _ (Tropic.spot_intro q9 q15 2 q11 25 rfl rfl) (Tropic.Op.subRow q9 q11 (Tropic.Step.zero q9))
                  have q20 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.rzNeg _ _ _ q19)
                  have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 _ _ (@Tropic.Lin.radd q9 _ q10 _ (@Tropic.spot_intro q9 _ 4 q10 25 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 5 _ 25 rfl rfl) _ _
                    (@Tropic.spot_intro q9 _ 6 _ 25 rfl rfl) (@Tropic.Op.subRow q9 _ _))) _ q20
                  have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q15 _ (@Tropic.Lin.radd q9 q15 _ _ (@Tropic.spot_intro q9 q15 11 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q9 q15 9 _ 25 rfl rfl) _ _
                    (@Tropic.spot_intro q9 q15 12 _ 25 rfl rfl) (@Tropic.Op.subRow q9 _ _))) _ (@Tropic.Lin.radd q9 q15 _ _ (@Tropic.spot_intro q9 q15 0 _ 25 rfl rfl) q13 _ (@Tropic.spot_intro q9 q15 10 q13 25 rfl rfl) _ _
                    (@Tropic.spot_intro q9 q15 6 _ 25 rfl rfl) (@Tropic.Op.subRow q9 _ q13))
                  have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q15 _ _ (@Tropic.spot_intro q9 q15 9 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q9 q15 5 _ 25 rfl rfl) q13 _ (@Tropic.spot_intro q9 q15 10 q13 25 rfl rfl)
                    (@Tropic.Op.subRow q9 q13 _)) _ q22
                  have q24 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q23)
                  have q25 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q9)
                  have q26 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ q18 (Tropic.Step.of_zero _ _ false q25)
                  have q28 := Tropic.Lin.ofGood _ _ false q11 false _ _ q18 rfl
                  have q35 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                  let q36 := q3.bar
                  have q37 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q3.u) q36 q14) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                  have q38 := Tropic.Step.cmp_link q9 (Scale.v q3.r) q36 q14 (And.left q35) (Tropic.Step.cmp_z _ _ _ _ q37)
                  let q48 := Tropic.Step.two q9
                  have q55 := Tropic.checked q9 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 2)) 1))) 25 rfl rfl
                  have q63 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q9 q15 11 _ 25 rfl rfl) (@Tropic.Op.maxX q9 _ _)
                  have q79 := @Iff.mp _ (¬Tropic.Cmp q9 q4 q14 (q5 - q13)) (@Iff.refl _) c
                  have q80 := Tropic.checked q9 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 25 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.plus
                    (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))))) 25 rfl rfl
                  have q82 := fun (q1 : ¬AlmostLE q4 q5 q6) => have q34 := (fun (q33 : ¬Tropic.Cmp q9 q4 q14 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q33) :); have q39 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q38 :);
                    have q41 := (fun (q27 : ¬Tropic.Good q9 false false (Tropic.Op.sub q9 q11 q10)) => have q29 := (Tropic.Op.maxComp q9 q10 (Tropic.Step.zero q9) q27 :); have q30 := (Tropic.Lin.ofGood _ _ false q11 false _ _
                    (Tropic.spot_intro q9 q15 3 q12 25 rfl rfl) q29 :); have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 8)) q28 (Tropic.Pack.spot (Nat.pow 25 3)) q30 :); have q32 := (Tropic.Lin.plus _ _ _ _ _
                    (@Tropic.Lin.ofZero q9 q15 _ q11 _ (Tropic.Lin.rzNeg _ _ _ q19)) _ q31 :); (Tropic.Lin.finish q9 q15 false q11 false (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q9 q15 2 q11 25 rfl rfl) (Tropic.Pack.plus
                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 3)))) q32 0 (@Tropic.checked q9 q15 _ 25 rfl rfl) q39 :) :); have q42 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q41) :);
                    have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 8)) q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q16 q42) :); have q47 := (fun
                    (q45 : Tropic.Good q9 false false q12) => Tropic.Lin.finish q9 q15 false q11 false (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q9 q15 2 q11 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot
                    (Nat.pow 25 3)))) (@Tropic.Lin.plus q9 q15 _ q11 _ (@Tropic.Lin.ofZero q9 q15 _ q11 _ (Tropic.Lin.rzNeg _ _ _ q19)) _ (@Tropic.Lin.plus q9 q15 _ q11 _ q28 _ (@Tropic.Lin.ofGood q9 q15 _ q11 _ q12 _
                    (Tropic.spot_intro q9 q15 3 q12 25 rfl rfl) q45))) 0 (@Tropic.checked q9 q15 _ 25 rfl rfl) q39 :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q15 1 q14 25 rfl rfl) _ _
                    (Tropic.spot_intro q9 q15 2 q11 25 rfl rfl) (Classical.byContradiction q34) q38 (Tropic.Mag.rootMark q9 q4) :); have q57 := (fun (q51 : ¬Tropic.Cmp q9 q48 q11 q12) => have q52 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                    (Tropic.spot_intro q9 q15 3 q12 25 rfl rfl) q51 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 8)) q28 (Tropic.Pack.spot (Nat.pow 25 3)) q52 :); have q54 := (Tropic.Lin.plus _ _ _ _ _
                    (@Tropic.Lin.ofZero q9 q15 _ q11 _ (Tropic.Lin.rzNeg _ _ _ q19)) _ q53 :); (Tropic.Lin.finish q9 q15 false q11 false (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q9 q15 2 q11 25 rfl rfl) (Tropic.Pack.plus
                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 3)))) q54 0 q55 q39 :) :); have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q15 2 q11 25 rfl rfl) _ _ (Tropic.spot_intro q9 q15 3 q12 25 rfl rfl)
                    (Classical.byContradiction q57) q39 (Tropic.Mag.twoMark q9 q4) :); have q61 := (fun (q44 : Tropic.Promo q9 true q12 (max (q13 - q6) 0)) => have q49 := (Tropic.Step.cmp_link _ q48 _ _
                    (@Tropic.Step.promo_cmp q9 q12 _ _ q44) q47 :); have q59 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 q15 q4 q48 q12 _ (Tropic.spot_intro q9 q15 3 q12 25 rfl rfl) _ _ (@Tropic.spot_intro q9 q15 12 _ 25 rfl rfl)
                    (@Tropic.Step.promo_cmp q9 q12 _ _ q44) q47 (@Tropic.Mag.twoMark q9 q4)) _ q58 :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 q15 12 _ 25 rfl rfl) _ _ (Tropic.spot_intro q9 q15 1 q14 25 rfl rfl)
                    (@Iff.mp _ _ (@Iff.refl _) l) q49 _ (Tropic.Mag.plus _ _ _ _ q50 _ q59) (@Tropic.checked q9 q15 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q60 :) :); have q62 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                    (@Tropic.spot_intro q9 q15 12 _ 25 rfl rfl) q61 :); have q74 := (fun (q68 : Tropic.Good q9 true true q12) => have q69 := (Tropic.Step.sign_zero _ q12 (Tropic.Op.maxY q9 q10 (Tropic.Step.zero q9)) q68 :);
                    have q70 := (Tropic.Lin.ofGood _ _ false q11 false _ _ (Tropic.spot_intro q9 q15 3 q12 25 rfl rfl) q69 :); have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 8)) q28 (Tropic.Pack.spot
                    (Nat.pow 25 3)) q70 :); have q72 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q15 _ q11 _ (Tropic.Lin.rzNeg _ _ _ q19)) _ q71 :); (Tropic.Lin.finish q9 q15 false q11 false (Tropic.Pack.spot (Nat.pow 25 2))
                    (Tropic.spot_intro q9 q15 2 q11 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 3)))) q72 0 q55 q39 :) :); have q76 := (fun (q7 : ¬Tropic.Promo q9 true q12 (q5 - q13)) =>
                    have q64 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q9 q15 0 _ 25 rfl rfl) q7 :); have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 11)) q63 (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 25 0))) q64 :); have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) q62 _ q65 :); have q67 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q24 _ q43) _ q66 :);
                    (Tropic.Lin.finish q9 q15 true q12 true (Tropic.Pack.spot (Nat.pow 25 3)) (@Tropic.spot_intro q9 _ 3 q12 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3))
                    (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 5)))
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 25 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))))) (Tropic.Pack.plus
                    (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11))
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))))) q67 0 (@Tropic.checked q9 q15 _ 25 rfl rfl) q74 :) :); have q77 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q76) :);
                    have q78 := (Tropic.Mag.plus _ _ _ _ q50 _ (@Tropic.Mag.plus q9 q15 q4 _ (@Tropic.Mag.weak q9 q15 q4 q48 q12 _ (Tropic.spot_intro q9 q15 3 q12 25 rfl rfl) _ _ (@Tropic.spot_intro q9 q15 0 _ 25 rfl rfl) q77 q47
                    (Tropic.Mag.twoMark q9 q4)) _ q58) :); have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q15 0 (q5 - q13) 25 rfl rfl) _ _ (Tropic.spot_intro q9 q15 1 q14 25 rfl rfl) q79
                    (Tropic.Step.cmp_link _ q48 _ _ q77 q47) _ q78 q80 :); (Tropic.Mag.finish _ _ q81 :)
                  exact Classical.byContradiction q82))).trans
      ((z.marks_power h.has h.high z.valid_canon g).le h.marks_Hi
        (Wind.mono _ (sup_le h.fourth_slits.2 a)))

lemma ker_Hi_below {e : ℕˢ} (l : z.fare p e ≤ₐ[z.G.v] (s.t - t.t / p.num^k) * p.log) :
    (z.sightHi s t p).ker ≤ (z.rowPower t p .canon e).range := by
  obtain ⟨g,c,a⟩ := h.slit_high_below
  exact (h.marks_Hi.le (z.marks_power h.has h.high z.valid_canon g)
    (Wind.mono _ (a.trans le_sup_right))).trans
      (z.rowPower_anti h.has h.high z.valid_canon (by (set_option backward.isDefEq.respectTransparency false in
                                                       rename_i qi1 _
                                                       let q2 := z.toParams
                                                       let q3 := q2.toSettings
                                                       let q4 := Scale.v q3.G
                                                       let q5 := fare q2 p (hnatCast e)
                                                       let q6 := fare q2 p (hnatCast g)
                                                       have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                       let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                                       let q10 := q5 - q6
                                                       let q11 := max q10 0
                                                       let q12 := Tropic.Op.sub q9 q11 (Tropic.Step.zero q9)
                                                       let q13 := (Slot.t s - Slot.t t / HPrime.num p ^ k) * HPrime.log p
                                                       let q14 := Tropic.Step.one q9
                                                       let q15 : (Tropic.Basis q9) := { base := 29, env := Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => max (q13 - q6) 0) (Tropic.fork q9 1 (fun h => q14) fun h => q11))
                                                                                          (Tropic.fork q9 4 (Tropic.fork q9 3 (fun h => q12) fun h => q10) (Tropic.fork q9 5 (fun h => hintCast (hnatCast g) * HPrime.log p / hnatCast q3.n)
                                                                                          fun h => hintCast (hnatCast e) * HPrime.log p / hnatCast q3.n))) (Tropic.fork q9 10 (Tropic.fork q9 8 (Tropic.fork q9 7 (fun h =>
                                                         Tropic.Op.sub q9 q11 q10) fun h => Tropic.Step.zero q9) (Tropic.fork q9 9 (fun h => q5 - q13) fun h => q13)) (Tropic.fork q9 12 (Tropic.fork q9 11 (fun h => Tropic.Op.sub q9 (max
                                                         (q5 - q13) 0) (q5 - q13)) fun h => max (q5 - q13) 0) (Tropic.fork q9 13 (fun h => q13 - q6) fun h => Tropic.Op.sub q9 (max (q13 - q6) 0) (q13 - q6)))) }
                                                       have q16 := Tropic.spot_intro q9 q15 7 (Tropic.Op.sub q9 q11 q10) 29 rfl rfl
                                                       have q17 := Tropic.Lin.radd _ _ _ _ q16 _ _ (Tropic.spot_intro q9 q15 4 q10 29 rfl rfl) _ _ (Tropic.spot_intro q9 q15 2 q11 29 rfl rfl) (Tropic.Op.subRow q9 q11 q10)
                                                       have q18 := Tropic.spot_intro q9 q15 8 (Tropic.Step.zero q9) 29 rfl rfl
                                                       have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q15 3 q12 29 rfl rfl) _ _ q18 _ _ (Tropic.spot_intro q9 q15 2 q11 29 rfl rfl) (Tropic.Op.subRow q9 q11 (Tropic.Step.zero q9))
                                                       have q20 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.rzNeg _ _ _ q19)
                                                       have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 _ _ (@Tropic.Lin.radd q9 _ q10 _ (@Tropic.spot_intro q9 _ 4 q10 29 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 5 _ 29 rfl rfl) _ _
                                                         (@Tropic.spot_intro q9 _ 6 _ 29 rfl rfl) (@Tropic.Op.subRow q9 _ _))) _ q20
                                                       have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q15 _ _ (@Tropic.spot_intro q9 q15 9 _ 29 rfl rfl) q13 _ (@Tropic.spot_intro q9 q15 10 q13 29 rfl rfl) _ _
                                                         (@Tropic.spot_intro q9 q15 6 _ 29 rfl rfl) (@Tropic.Op.subRow q9 _ q13)) _ (@Tropic.Lin.rzNeg q9 q15 _ (@Tropic.Lin.radd q9 q15 _ _ (@Tropic.spot_intro q9 q15 11 _ 29 rfl rfl) _ _
                                                         (@Tropic.spot_intro q9 q15 9 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q9 q15 12 _ 29 rfl rfl) (@Tropic.Op.subRow q9 _ _)))
                                                       have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q15 _ _ (@Tropic.spot_intro q9 q15 13 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q9 q15 5 _ 29 rfl rfl) q13 _
                                                         (@Tropic.spot_intro q9 q15 10 q13 29 rfl rfl) (@Tropic.Op.subRow q9 q13 _)) _ (@Tropic.Lin.rzNeg q9 q15 _ (@Tropic.Lin.radd q9 q15 _ _ (@Tropic.spot_intro q9 q15 14 _ 29 rfl rfl) _ _
                                                         (@Tropic.spot_intro q9 q15 13 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q9 q15 0 _ 29 rfl rfl) (@Tropic.Op.subRow q9 _ _)))
                                                       have q24 := Tropic.Lin.rzPlus _ _ _ q21 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q23)
                                                       have q25 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q9)
                                                       have q26 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ q18 (Tropic.Step.of_zero _ _ false q25)
                                                       have q28 := Tropic.Lin.ofGood _ _ false q11 false _ _ q18 rfl
                                                       have q35 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                       let q36 := q3.bar
                                                       have q37 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q3.u) q36 q14) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                       have q38 := Tropic.Step.cmp_link q9 (Scale.v q3.r) q36 q14 (And.left q35) (Tropic.Step.cmp_z _ _ _ _ q37)
                                                       let q49 := Tropic.Step.two q9
                                                       have q56 := Tropic.checked q9 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot
                                                         (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.swap
                                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 2)) 1))) 29 rfl rfl
                                                       have q64 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q9 q15 11 _ 29 rfl rfl) (@Tropic.Op.maxX q9 _ _)
                                                       have q67 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q9 q15 14 _ 29 rfl rfl) (@Tropic.Op.maxX q9 _ _)
                                                       have q81 := Tropic.spot_intro q9 q15 0 (max (q13 - q6) 0) 29 rfl rfl
                                                       have q82 := @Iff.mp _ (¬Tropic.Cmp q9 q4 q14 (max (q13 - q6) 0)) (@Iff.refl _) c
                                                       have q83 := Tropic.checked q9 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))))) 29 rfl rfl
                                                       have q85 := fun (q1 : ¬AlmostLE q4 q5 q6) => have q34 := (fun (q33 : ¬Tropic.Cmp q9 q4 q14 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q33) :); have q39 := (Tropic.Step.cmp_link _ _ _ _
                                                         (Classical.byContradiction q34) q38 :); have q41 := (fun (q27 : ¬Tropic.Good q9 false false (Tropic.Op.sub q9 q11 q10)) => have q29 := (Tropic.Op.maxComp q9 q10
                                                         (Tropic.Step.zero q9) q27 :); have q30 := (Tropic.Lin.ofGood _ _ false q11 false _ _ (Tropic.spot_intro q9 q15 3 q12 29 rfl rfl) q29 :); have q31 := (Tropic.Lin.plus _ _ _ _
                                                         (Tropic.Pack.spot (Nat.pow 29 8)) q28 (Tropic.Pack.spot (Nat.pow 29 3)) q30 :); have q32 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q15 _ q11 _
                                                         (Tropic.Lin.rzNeg _ _ _ q19)) _ q31 :); (Tropic.Lin.finish q9 q15 false q11 false (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro q9 q15 2 q11 29 rfl rfl) (Tropic.Pack.plus
                                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))))
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 3)))) q32 0 (@Tropic.checked q9 q15 _ 29 rfl rfl) q39 :) :);
                                                         have q42 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q41) :); have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) q26 (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q16 q42) :); have q44 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q24) _ q43 :);
                                                         have q48 := (fun (q46 : Tropic.Good q9 false false q12) => Tropic.Lin.finish q9 q15 false q11 false (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro q9 q15 2 q11 29 rfl rfl)
                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 3)))) (@Tropic.Lin.plus q9 q15 _ q11 _ (@Tropic.Lin.ofZero q9 q15 _ q11 _
                                                         (Tropic.Lin.rzNeg _ _ _ q19)) _ (@Tropic.Lin.plus q9 q15 _ q11 _ q28 _ (@Tropic.Lin.ofGood q9 q15 _ q11 _ q12 _ (Tropic.spot_intro q9 q15 3 q12 29 rfl rfl) q46))) 0
                                                         (@Tropic.checked q9 q15 _ 29 rfl rfl) q39 :); have q51 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q15 1 q14 29 rfl rfl) _ _ (Tropic.spot_intro q9 q15 2 q11 29 rfl rfl)
                                                         (Classical.byContradiction q34) q38 (Tropic.Mag.rootMark q9 q4) :); have q58 := (fun (q52 : ¬Tropic.Cmp q9 q49 q11 q12) => have q53 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                         (Tropic.spot_intro q9 q15 3 q12 29 rfl rfl) q52 :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) q28 (Tropic.Pack.spot (Nat.pow 29 3)) q53 :);
                                                         have q55 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q15 _ q11 _ (Tropic.Lin.rzNeg _ _ _ q19)) _ q54 :); (Tropic.Lin.finish q9 q15 false q11 false (Tropic.Pack.spot
                                                         (Nat.pow 29 2)) (Tropic.spot_intro q9 q15 2 q11 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot
                                                         (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 3)))) q55 0 q56 q39 :) :);
                                                         have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q15 2 q11 29 rfl rfl) _ _ (Tropic.spot_intro q9 q15 3 q12 29 rfl rfl) (Classical.byContradiction q58) q39
                                                         (Tropic.Mag.twoMark q9 q4) :); have q62 := (fun (q45 : Tropic.Promo q9 true q12 (max (q5 - q13) 0)) => have q50 := (Tropic.Step.cmp_link _ q49 _ _
                                                         (@Tropic.Step.promo_cmp q9 q12 _ _ q45) q48 :); have q60 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 q15 q4 q49 q12 _ (Tropic.spot_intro q9 q15 3 q12 29 rfl rfl) _ _
                                                         (@Tropic.spot_intro q9 q15 12 _ 29 rfl rfl) (@Tropic.Step.promo_cmp q9 q12 _ _ q45) q48 (@Tropic.Mag.twoMark q9 q4)) _ q59 :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                         (@Tropic.spot_intro q9 q15 12 _ 29 rfl rfl) _ _ (Tropic.spot_intro q9 q15 1 q14 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) l) q50 _ (Tropic.Mag.plus _ _ _ _ q51 _ q60)
                                                         (@Tropic.checked q9 q15 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q61 :) :); have q63 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q9 q15 12 _ 29 rfl rfl) q62 :);
                                                         have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) q63 (Tropic.Pack.spot (Nat.pow 29 11)) q64 :); have q76 := (fun
                                                         (q70 : Tropic.Good q9 true true q12) => have q71 := (Tropic.Step.sign_zero _ q12 (Tropic.Op.maxY q9 q10 (Tropic.Step.zero q9)) q70 :);
                                                         have q72 := (Tropic.Lin.ofGood _ _ false q11 false _ _ (Tropic.spot_intro q9 q15 3 q12 29 rfl rfl) q71 :); have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) q28
                                                         (Tropic.Pack.spot (Nat.pow 29 3)) q72 :); have q74 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q15 _ q11 _ (Tropic.Lin.rzNeg _ _ _ q19)) _ q73 :);
                                                         (Tropic.Lin.finish q9 q15 false q11 false (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro q9 q15 2 q11 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                         (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 3)))) q74 0 q56 q39 :) :); have q78 := (fun (q7 : ¬Tropic.Promo q9 true q12 (max (q13 - q6) 0)) =>
                                                         have q66 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q9 q15 0 _ 29 rfl rfl) q7 :); have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 29 0))) q66 (Tropic.Pack.spot (Nat.pow 29 14)) q67 :); have q69 := (Tropic.Lin.plus _ _ _ _ _ q44 _ (Tropic.Lin.plus _ _ _ _ _ q65 _ q68) :);
                                                         (Tropic.Lin.finish q9 q15 true q12 true (Tropic.Pack.spot (Nat.pow 29 3)) (@Tropic.spot_intro q9 _ 3 q12 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 29 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 29 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 29 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 29 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 29 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 29 0)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.spot
                                                         (Nat.pow 29 14))))) q69 0 (@Tropic.checked q9 q15 _ 29 rfl rfl) q76 :) :); have q79 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q78) :);
                                                         have q80 := (Tropic.Mag.plus _ _ _ _ q51 _ (@Tropic.Mag.plus q9 q15 q4 _ (@Tropic.Mag.weak q9 q15 q4 q49 q12 _ (Tropic.spot_intro q9 q15 3 q12 29 rfl rfl) _ _
                                                         (@Tropic.spot_intro q9 q15 0 _ 29 rfl rfl) q79 q48 (Tropic.Mag.twoMark q9 q4)) _ q59) :); have q84 := (Tropic.Mag.forceOut _ _ _ _ _ _ q81 _ _
                                                         (Tropic.spot_intro q9 q15 1 q14 29 rfl rfl) q82 (Tropic.Step.cmp_link _ q49 _ _ q79 q48) _ q80 q83 :); (Tropic.Mag.finish _ _ q84 :)
                                                       exact Classical.byContradiction q85)))

lemma ker_Lo_above :
    (z.hull s p .canon).obj.rollIm (z.G.res ((t.t+s.t)*p.log/t.a)) ≤
      (z.sightLo s t p).ker := by
  have hs := h.low; have ht := h.high; have hp := h.has
  obtain ⟨d,u,r⟩ := z.pulse_high (p := p) ht (by (set_option backward.isDefEq.respectTransparency false in
                                                  rename_i qi1 _
                                                  let q2 := z.toParams
                                                  let q3 := q2.toSettings
                                                  let q4 := q3.G
                                                  let q5 := Slot.t t + Slot.t s
                                                  let q6 := q5 * HPrime.log p / Slot.a t
                                                  have q7 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                  have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                                  let q10 := Scale.v (d q2)
                                                  let q11 := Tropic.Step.one q9
                                                  have q12 := @Iff.mp _ (¬Tropic.Cmp q9 q10 q3.bar q11) (@Iff.refl _) (@And.right _ _ (@gaps_d q2))
                                                  let q13 := Scale.v q3.r
                                                  have q14 := Tropic.Step.cmp_link q9 q13 q3.bar q11 (And.left q7) (Tropic.Step.cmp_z _ _ _ _ q12)
                                                  let q16 := HB.a (Slot.I t)
                                                  let q17 := Tropic.Op.inv q9 q16
                                                  let q19 := Scale.v q4
                                                  let q21 := slotCap q2
                                                  have q22 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                  let q23 := Tropic.Op.sub q9 (HB.b (Slot.I t)) (2 * Slot.a t)
                                                  let q24 := floorWide q2
                                                  let q25 := Scale.v q3.h
                                                  let q26 := Tropic.Op.sub q9 (Slot.t s) q21
                                                  let q27 := Tropic.Op.sub q9 (HB.b (Slot.I t)) q21
                                                  let q28 := Tropic.Op.sub q9 (Slot.t t) q21
                                                  let q29 : (Tropic.Basis q9) := { base := 39, env := Tropic.fork q9 13 (Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => q6) fun h => q5))
                                                                                     (Tropic.fork q9 4 (Tropic.fork q9 3 (fun h => HPrime.log p) fun h => q5 * HPrime.log p) (Tropic.fork q9 5 (fun h => q17) fun h =>
                                                                                     Tropic.Step.cost q9 q21))) (Tropic.fork q9 9 (Tropic.fork q9 7 (fun h => q21) (Tropic.fork q9 8 (fun h => q23) fun h => q24)) (Tropic.fork q9 11
                                                                                     (Tropic.fork q9 10 (fun h => Tropic.Step.cost q9 q24) fun h => q10) (Tropic.fork q9 12 (fun h => Tropic.Step.cost q9 q10) fun h => q3.bar))))
                                                                                     (Tropic.fork q9 20 (Tropic.fork q9 16 (Tropic.fork q9 14 (fun h => q25) (Tropic.fork q9 15 (fun h => Tropic.Step.cost q9 q25) fun h => q19))
                                                    (Tropic.fork q9 18 (Tropic.fork q9 17 (fun h => Tropic.Step.cost q9 q19) fun h => Tropic.Op.sub q9 q17 q21) (Tropic.fork q9 19 (fun h => Slot.t t) fun h => Slot.t s))) (Tropic.fork q9 23
                                                    (Tropic.fork q9 21 (fun h => q26) (Tropic.fork q9 22 (fun h => q27) fun h => HB.b (Slot.I t))) (Tropic.fork q9 25 (Tropic.fork q9 24 (fun h => q28) fun h => 2 * Slot.a t)
                                                    (Tropic.fork q9 26 (fun h => q16) fun h => Tropic.Op.sub q9 (HB.b (Slot.I t)) q16)))) }
                                                  have q30 := Tropic.spot_intro q9 q29 3 (HPrime.log p) 39 rfl rfl
                                                  have q31 := Tropic.spot_intro q9 q29 4 (q5 * HPrime.log p) 39 rfl rfl
                                                  have q32 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (q5 * HPrime.log p)
                                                  let q34 := Scale.v q3.u
                                                  have q37 := Tropic.Mag.rootMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q19 q21) q24) q10) q13) q25) q34)
                                                  have q38 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q37)
                                                  have q39 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q38)
                                                  have q40 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q39)
                                                  have q41 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q29 6 _ 39 rfl rfl) q40
                                                  have q42 := @Iff.mp _ (¬Tropic.Cmp q9 q34 q21 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                                  let q43 := Tropic.Step.two q9
                                                  have q44 := Tropic.spot_intro q9 q29 6 (Tropic.Step.cost q9 q21) 39 rfl rfl
                                                  have q45 := Tropic.Mag.twoMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q19 q21) q24) q10) q13) q25) q34)
                                                  have q46 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q9 q29 7 q21 39 rfl rfl) _ _ q44 (Tropic.Step.cost_lb q9 q21) (Tropic.Step.cmp_z _ _ _ _ q42) q45
                                                  have q47 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q41 2) _ (Tropic.Mag.times _ _ _ _ q46 2)
                                                  have q55 := Tropic.spot_intro q9 q29 18 (Tropic.Op.sub q9 q17 q21) 39 rfl rfl
                                                  have q56 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 q17 q21)) (Tropic.Op.leSub q9 q17 q21) (@And.left _ _ (@And.right _ _ ht))
                                                  let q60 := Tropic.Step.zero q9
                                                  have q62 := fun (q59 : Tropic.Good q9 true true q17) => @Iff.mp (0 < q16) (¬Tropic.Good q9 true true q16) (Tropic.Op.ltNot q9 q60 q16) (HB.a_pos (Slot.I t)) (@Iff.mp _ _
                                                    (@Tropic.Step.inv_good q9 q16 q17 rfl _ _) q59)
                                                  have q64 := fun (q53 : ¬Tropic.Promo q9 true q17 q21) => have q54 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q29 7 q21 39 rfl rfl) q53 :);
                                                    have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))) q54 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 18)))
                                                    (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q55 q56) :); have q58 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q29 _ q17 _ (@Tropic.Lin.radd q9 q29 _ _
                                                    (@Tropic.spot_intro q9 q29 18 _ 39 rfl rfl) q21 _ (Tropic.spot_intro q9 q29 7 q21 39 rfl rfl) q17 _ (Tropic.spot_intro q9 q29 5 q17 39 rfl rfl) (@Tropic.Op.subRow q9 q17 q21))) _ q57 :);
                                                    (Tropic.Lin.finish q9 q29 true q17 true (Tropic.Pack.spot (Nat.pow 39 5)) (Tropic.spot_intro q9 q29 5 q17 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 39 18)) (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 39 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 18))))) q58 0 (@Tropic.checked q9 q29 _ 39 rfl rfl) q62 :)
                                                  have q65 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q64)
                                                  have q68 := fun (q66 : Tropic.Good q9 false false q17) => @Iff.mp (0 < q16) (¬Tropic.Good q9 true true q16) (Tropic.Op.ltNot q9 q60 q16) (HB.a_pos (Slot.I t)) (@Iff.mp _ _
                                                    (@Tropic.Step.inv_good q9 q16 q17 rfl _ _) (@Tropic.Step.of_zero q9 q17 _ q66))
                                                  have q69 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q9 q29 5 q17 39 rfl rfl) _ _ (Tropic.spot_intro q9 q29 7 q21 39 rfl rfl) q65 q68 q45
                                                  have q71 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q29 _ (@Tropic.Lin.radd q9 q29 q26 _ (@Tropic.spot_intro q9 q29 21 q26 39 rfl rfl) q21 _
                                                    (Tropic.spot_intro q9 q29 7 q21 39 rfl rfl) _ _ (@Tropic.spot_intro q9 q29 20 _ 39 rfl rfl) (@Tropic.Op.subRow q9 _ q21))) _ (@Tropic.Lin.rzTimes q9 q29 _ (@Tropic.Lin.radd q9 q29 q27 _
                                                    (@Tropic.spot_intro q9 q29 22 q27 39 rfl rfl) q21 _ (Tropic.spot_intro q9 q29 7 q21 39 rfl rfl) _ _ (@Tropic.spot_intro q9 q29 23 _ 39 rfl rfl) (@Tropic.Op.subRow q9 _ q21)) 2)
                                                  have q72 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q29 _ (@Tropic.Lin.radd q9 q29 _ _ (@Tropic.spot_intro q9 q29 19 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q9 q29 20 _ 39 rfl rfl) q5 _
                                                    (Tropic.spot_intro q9 q29 2 q5 39 rfl rfl) rfl)) _ q71
                                                  have q73 := Tropic.spot_intro q9 q29 25 (2 * Slot.a t) 39 rfl rfl
                                                  have q74 := Tropic.Op.scaleMul q9 2 q16 (2 * Slot.a t) 1 2 rfl (Tropic.Op.castRow q9 2)
                                                  have q75 := Tropic.Lin.rscale _ _ _ _ q73 _ _ (Tropic.spot_intro q9 q29 26 q16 39 rfl rfl) _ _ q74
                                                  have q76 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q9 q29 _ (@Tropic.Lin.radd q9 q29 q23 _ (Tropic.spot_intro q9 q29 8 q23 39 rfl rfl) _ _ q73 _ _
                                                    (@Tropic.spot_intro q9 q29 23 _ 39 rfl rfl) (@Tropic.Op.subRow q9 _ _))) 2
                                                  have q77 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q75 2) _ q76
                                                  have q78 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q29 _ (@Tropic.Lin.radd q9 q29 q28 _ (@Tropic.spot_intro q9 q29 24 q28 39 rfl rfl) q21 _
                                                    (Tropic.spot_intro q9 q29 7 q21 39 rfl rfl) _ _ (@Tropic.spot_intro q9 q29 19 _ 39 rfl rfl) (@Tropic.Op.subRow q9 _ q21))) _ q77
                                                  have q79 := Tropic.Lin.ofZero _ _ false q5 _ (Tropic.Lin.rzPlus _ _ _ q72 _ q78)
                                                  have q85 := fun (q81 : Tropic.Good q9 false false q16) => have q82 := (Iff.mpr (Tropic.Step.inv_good q9 q16 q17 rfl false false) q81 :); have q83 := (Iff.mp
                                                    (Tropic.Step.inv_good q9 q16 q17 rfl true true) (Tropic.Step.of_zero _ _ true q82) :);
                                                    (@Iff.mp (0 < q16) (¬Tropic.Good q9 true true q16) (Tropic.Op.ltNot q9 q60 q16) (HB.a_pos (Slot.I t)) q83 :)
                                                  have q86 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q9 q29 26 q16 39 rfl rfl) _ _ (Tropic.spot_intro q9 q29 5 q17 39 rfl rfl) rfl q85
                                                  have q87 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q19 q34) q21) q24) q10) q13) q25) _
                                                    (Tropic.Mag.negUnit _ _ _ q86)
                                                  have q89 := Tropic.Mag.rootMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q19 q34) q21) q24) q10) q13) q25)
                                                  have q90 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q89)
                                                  have q91 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q90)
                                                  have q92 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q91)
                                                  have q98 := Tropic.Mag.twoMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q19 q34) q21) q24) q10) q13) q25)
                                                  have q102 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q29 _ _ (@Tropic.Mag.ofOne q9 q29 _ (Tropic.spot_intro q9 q29 0 q11 39 rfl rfl))) _ (@Tropic.Mag.plus q9 q29 _ _
                                                    (@Tropic.Mag.marked q9 q29 _ q21 _ q44 (@Tropic.Mag.rightMark q9 _ _ q21 q91)) _ (@Tropic.Mag.weak q9 q29 _ q43 q21 _ (Tropic.spot_intro q9 q29 7 q21 39 rfl rfl) _ _ q44
                                                    (Tropic.Step.cost_lb q9 q21) (Tropic.Step.cmp_z _ _ _ _ q42) q98))
                                                  have q103 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q29 0 q11 39 rfl rfl) _ _ (Tropic.spot_intro q9 q29 7 q21 39 rfl rfl) q42 q14 _ q102 (@Tropic.checked q9 q29 _ 39 rfl rfl)
                                                  have q104 := @Iff.mp _ (¬Tropic.Cmp q9 q21 q24 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                                  have q105 := @Iff.mp _ (¬Tropic.Cmp q9 q34 q24 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                                  have q106 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q9 q29 9 q24 39 rfl rfl) _ _ (@Tropic.spot_intro q9 q29 10 _ 39 rfl rfl) (Tropic.Step.cost_lb q9 q24)
                                                    (Tropic.Step.cmp_z _ _ _ _ q105) q98
                                                  have q107 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 q29 _ q24 _ (@Tropic.spot_intro q9 q29 10 _ 39 rfl rfl) (@Tropic.Mag.rightMark q9 _ _ q24
                                                    (Tropic.Mag.leftMark _ _ _ _ q90))) _ q106
                                                  have q108 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q29 _ _ (@Tropic.Mag.ofOne q9 q29 _ (Tropic.spot_intro q9 q29 0 q11 39 rfl rfl))) _ q107
                                                  have q109 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q29 0 q11 39 rfl rfl) _ _ (Tropic.spot_intro q9 q29 9 q24 39 rfl rfl) q104 q14 _ q108 (@Tropic.checked q9 q29 _ 39 rfl rfl)
                                                  have q111 := @Iff.mp _ (¬Tropic.Cmp q9 q24 q10 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                                  have q112 := @Iff.mp _ (¬Tropic.Cmp q9 q34 q10 q11) (@Iff.refl _) (@And.left _ _ (@gaps_d q2))
                                                  have q113 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q9 q29 11 q10 39 rfl rfl) _ _ (@Tropic.spot_intro q9 q29 12 _ 39 rfl rfl) (Tropic.Step.cost_lb q9 q10)
                                                    (Tropic.Step.cmp_z _ _ _ _ q112) q98
                                                  have q114 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 q29 _ q10 _ (@Tropic.spot_intro q9 q29 12 _ 39 rfl rfl) (@Tropic.Mag.rightMark q9 _ _ q10 q90)) _ q113
                                                  have q115 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q29 _ _ (@Tropic.Mag.ofOne q9 q29 _ (Tropic.spot_intro q9 q29 0 q11 39 rfl rfl))) _ q114
                                                  have q116 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q29 0 q11 39 rfl rfl) _ _ (Tropic.spot_intro q9 q29 11 q10 39 rfl rfl) q111 q14 _ q115
                                                    (@Tropic.checked q9 q29 _ 39 rfl rfl)
                                                  have q118 := @Iff.mp _ (¬Tropic.Cmp q9 q13 q25 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q7))
                                                  have q119 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q9 q29 14 q25 39 rfl rfl) _ _ (@Tropic.spot_intro q9 q29 15 _ 39 rfl rfl) (Tropic.Step.cost_lb q9 q25)
                                                    (Tropic.Step.cmp_z _ _ _ _ q118) q98
                                                  have q120 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 q29 _ q25 _ (@Tropic.spot_intro q9 q29 15 _ 39 rfl rfl) (@Tropic.Mag.rightMark q9 _ _ q25 q89)) _ q119
                                                  have q121 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q29 _ _ (@Tropic.Mag.ofOne q9 q29 _ (Tropic.spot_intro q9 q29 0 q11 39 rfl rfl))) _ q120
                                                  have q122 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q29 0 q11 39 rfl rfl) _ _ (Tropic.spot_intro q9 q29 14 q25 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                    (@And.right _ _ q7))) q14 _ q121 (@Tropic.checked q9 q29 _ 39 rfl rfl)
                                                  have q123 := @Iff.mp _ (¬Tropic.Cmp q9 q25 q19 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q7))
                                                  have q124 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q9 q29 16 q19 39 rfl rfl) _ _ (@Tropic.spot_intro q9 q29 17 _ 39 rfl rfl) (Tropic.Step.cost_lb q9 q19)
                                                    (Tropic.Step.cmp_z _ _ _ _ q123) q98
                                                  have q125 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 q29 _ q19 _ (@Tropic.spot_intro q9 q29 17 _ 39 rfl rfl) (@Tropic.Mag.leftMark q9 _ q19 q34
                                                    (Tropic.Mag.leftMark _ _ _ _ q91))) _ q124
                                                  have q126 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q29 _ _ (@Tropic.Mag.ofOne q9 q29 _ (Tropic.spot_intro q9 q29 0 q11 39 rfl rfl))) _ q125
                                                  have q127 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q29 0 q11 39 rfl rfl) _ _ (Tropic.spot_intro q9 q29 16 q19 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                    (@And.right _ _ q7))) q14 _ q126 (@Tropic.checked q9 q29 _ 39 rfl rfl)
                                                  have q134 := Tropic.spot_intro q9 q29 20 (Slot.t s) 39 rfl rfl
                                                  have q137 := fun (q135 : ¬Tropic.Good q9 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q9 true true (Slot.t s)) (Tropic.Op.ltNot q9 q60 (Slot.t s)) (Slot.t_pos s)
                                                    (Tropic.Step.sign_cover _ _ q135)
                                                  have q138 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ q134 (Classical.byContradiction q137)
                                                  have q151 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q29 _ _ (@Tropic.Mag.ofOne q9 q29 _ (Tropic.spot_intro q9 q29 0 q11 39 rfl rfl))) _ (@Tropic.Mag.plus q9 q29 _ _
                                                    (@Tropic.Mag.marked q9 q29 _ q24 _ (@Tropic.spot_intro q9 q29 10 _ 39 rfl rfl) (@Tropic.Mag.rightMark q9 _ _ q24 q39)) _ (@Tropic.Mag.weak q9 q29 _ q43 q24 _
                                                    (Tropic.spot_intro q9 q29 9 q24 39 rfl rfl) _ _ (@Tropic.spot_intro q9 q29 10 _ 39 rfl rfl) (Tropic.Step.cost_lb q9 q24) (Tropic.Step.cmp_z _ _ _ _ q105) q45))
                                                  have q152 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q29 0 q11 39 rfl rfl) _ _ (Tropic.spot_intro q9 q29 9 q24 39 rfl rfl) q104 q14 _ q151 (@Tropic.checked q9 q29 _ 39 rfl rfl)
                                                  have q153 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q29 _ _ (@Tropic.Mag.ofOne q9 q29 _ (Tropic.spot_intro q9 q29 0 q11 39 rfl rfl))) _ (@Tropic.Mag.plus q9 q29 _ _
                                                    (@Tropic.Mag.marked q9 q29 _ q10 _ (@Tropic.spot_intro q9 q29 12 _ 39 rfl rfl) (@Tropic.Mag.rightMark q9 _ _ q10 (Tropic.Mag.leftMark _ _ _ _ q38))) _ (@Tropic.Mag.weak q9 q29 _ q43 q10 _
                                                    (Tropic.spot_intro q9 q29 11 q10 39 rfl rfl) _ _ (@Tropic.spot_intro q9 q29 12 _ 39 rfl rfl) (Tropic.Step.cost_lb q9 q10) (Tropic.Step.cmp_z _ _ _ _ q112) q45))
                                                  have q154 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q29 0 q11 39 rfl rfl) _ _ (Tropic.spot_intro q9 q29 11 q10 39 rfl rfl) q111 q14 _ q153
                                                    (@Tropic.checked q9 q29 _ 39 rfl rfl)
                                                  have q157 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q29 _ _ (@Tropic.Mag.ofOne q9 q29 _ (Tropic.spot_intro q9 q29 0 q11 39 rfl rfl))) _ (@Tropic.Mag.plus q9 q29 _ _
                                                    (@Tropic.Mag.marked q9 q29 _ q25 _ (@Tropic.spot_intro q9 q29 15 _ 39 rfl rfl) (@Tropic.Mag.rightMark q9 _ _ q25 (Tropic.Mag.leftMark _ _ _ _ q37))) _ (@Tropic.Mag.weak q9 q29 _ q43 q25 _
                                                    (Tropic.spot_intro q9 q29 14 q25 39 rfl rfl) _ _ (@Tropic.spot_intro q9 q29 15 _ 39 rfl rfl) (Tropic.Step.cost_lb q9 q25) (Tropic.Step.cmp_z _ _ _ _ q118) q45))
                                                  have q158 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q29 0 q11 39 rfl rfl) _ _ (Tropic.spot_intro q9 q29 14 q25 39 rfl rfl) q118 q14 _ q157
                                                    (@Tropic.checked q9 q29 _ 39 rfl rfl)
                                                  have q159 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q29 _ _ (@Tropic.Mag.ofOne q9 q29 _ (Tropic.spot_intro q9 q29 0 q11 39 rfl rfl))) _ (@Tropic.Mag.plus q9 q29 _ _
                                                    (@Tropic.Mag.marked q9 q29 _ q19 _ (@Tropic.spot_intro q9 q29 17 _ 39 rfl rfl) (@Tropic.Mag.leftMark q9 _ q19 q21 (Tropic.Mag.leftMark _ _ _ _ q39))) _ (@Tropic.Mag.weak q9 q29 _ q43 q19 _
                                                    (Tropic.spot_intro q9 q29 16 q19 39 rfl rfl) _ _ (@Tropic.spot_intro q9 q29 17 _ 39 rfl rfl) (Tropic.Step.cost_lb q9 q19) (Tropic.Step.cmp_z _ _ _ _ q123) q45))
                                                  have q160 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q29 0 q11 39 rfl rfl) _ _ (Tropic.spot_intro q9 q29 16 q19 39 rfl rfl) q123 q14 _ q159
                                                    (@Tropic.checked q9 q29 _ 39 rfl rfl)
                                                  have q162 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q29 0 q11 39 rfl rfl) _ _ (Tropic.spot_intro q9 q29 7 q21 39 rfl rfl) q42 q14 _ (@Tropic.Mag.plus q9 q29 _ _
                                                    (@Tropic.Mag.ofUnit q9 q29 _ _ (@Tropic.Mag.ofOne q9 q29 _ (Tropic.spot_intro q9 q29 0 q11 39 rfl rfl))) _ (@Tropic.Mag.plus q9 q29 _ _ q41 _ q46)) (@Tropic.checked q9 q29 _ 39 rfl rfl)
                                                  have q169 := Tropic.spot_intro q9 q29 23 (HB.b (Slot.I t)) 39 rfl rfl
                                                  have q170 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q29 22 q27 39 rfl rfl) _ _ (Tropic.spot_intro q9 q29 7 q21 39 rfl rfl) _ _ q169 (Tropic.Op.subRow q9 (HB.b (Slot.I t)) q21)
                                                  have q171 := Tropic.Lin.rzPlus _ _ _ q170 _ (@Tropic.Lin.rzNeg q9 q29 _ (@Tropic.Lin.radd q9 q29 _ _ (@Tropic.spot_intro q9 q29 27 _ 39 rfl rfl) q16 _
                                                    (Tropic.spot_intro q9 q29 26 q16 39 rfl rfl) _ _ q169 (@Tropic.Op.subRow q9 _ q16)))
                                                  have q174 := fun (q172 : ¬Tropic.Good q9 true false q17) => @Iff.mp (0 < q16) (¬Tropic.Good q9 true true q16) (Tropic.Op.ltNot q9 q60 q16) (HB.a_pos (Slot.I t)) (@Iff.mp _ _
                                                    (Tropic.Step.inv_good q9 q16 q17 rfl true true) (@Tropic.Step.sign_cover q9 q17 q172))
                                                  have q175 := Iff.mp (Tropic.Step.inv_good q9 q16 q17 rfl true false) (Classical.byContradiction q174)
                                                  have q176 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q9 q29 26 q16 39 rfl rfl) q175
                                                  have q177 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q27 _ q171) (Tropic.Pack.spot (Nat.pow 39 26)) q176
                                                  have q181 := fun (q179 : ¬Tropic.Good q9 true false (Tropic.Op.sub q9 (HB.b (Slot.I t)) q16)) => Iff.mp (Tropic.Op.ltNot q9 q16 (HB.b (Slot.I t))) (HB.lt (Slot.I t)) (@Iff.mpr _ _
                                                    (@Tropic.Op.leSub q9 _ q16) (@Tropic.Step.sign_cover q9 _ q179))
                                                  have q182 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (@Tropic.spot_intro q9 q29 27 _ 39 rfl rfl) (Classical.byContradiction q181)
                                                  have q203 := Tropic.spot_intro q9 q29 19 (Slot.t t) 39 rfl rfl
                                                  have q206 := fun (q204 : ¬Tropic.Good q9 true false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q9 true true (Slot.t t)) (Tropic.Op.ltNot q9 q60 (Slot.t t)) (Slot.t_pos t)
                                                    (Tropic.Step.sign_cover _ _ q204)
                                                  have q207 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ q203 (Classical.byContradiction q206)
                                                  have q234 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q9 q29 _ (@Tropic.Lin.radd q9 q29 _ _ (@Tropic.spot_intro q9 q29 27 _ 39 rfl rfl) q16 _
                                                    (Tropic.spot_intro q9 q29 26 q16 39 rfl rfl) _ _ q169 (@Tropic.Op.subRow q9 _ q16))) 2
                                                  have q235 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q170 _ q234) _ (@Tropic.Lin.rzPlus q9 q29 _ (@Tropic.Lin.rzNeg q9 q29 _ q75) _ (@Tropic.Lin.radd q9 q29 q23 _
                                                    (Tropic.spot_intro q9 q29 8 q23 39 rfl rfl) _ _ q73 _ _ q169 (@Tropic.Op.subRow q9 _ _)))
                                                  have q238 := @Iff.mp _ (Tropic.Good q9 true true q27) (Tropic.Op.leSub q9 (HB.b (Slot.I t)) q21) (@And.left _ _ ht)
                                                  have q239 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro q9 q29 22 q27 39 rfl rfl) q238
                                                  have q240 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 27)) (@Tropic.Lin.ofGood q9 q29 _ q23 _ _ _ (@Tropic.spot_intro q9 q29 27 _ 39 rfl rfl)
                                                    (Classical.byContradiction q181)) 2
                                                  have q241 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 22))) q239 _ q240
                                                  have q252 := Tropic.checked q9 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0)))) (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.spot (Nat.pow 39 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 39 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 4)) (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1)))))
                                                    (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 6)) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 39 7)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 3))))
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 8))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8)))))))) 39 rfl rfl
                                                  have q258 := fun (q1 : ¬Scale.Mod q4 q6) => have q20 := (fun (q15 : Tropic.Good q9 false false (q5 * HPrime.log p)) => have q18 := (Tropic.Step.prod_left q9 (q5 * HPrime.log p) q17 q6
                                                    (Tropic.Op.divRow q9 (q5 * HPrime.log p) q16) q15 :); (Tropic.Step.cmp_z q9 q19 q6 q11 q1 q18 :) :); have q33 := (Tropic.Mag.ofMul _ _ _ _
                                                    (Tropic.spot_intro q9 q29 2 q5 39 rfl rfl) _ _ q30 _ _ q31 q32 q20 :); have q35 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9
                                                    (Tropic.Mag.join q9 (Tropic.Mag.join q9 q19 q21) q24) q10) q13) q25) q34) _ q33 :); have q36 := (Tropic.Mag.plus _ _ _ _ q35 _ (@Tropic.Mag.ofUnit q9 q29 _ _
                                                    (@Tropic.Mag.ofMul q9 q29 _ _ q31 q17 _ (@Tropic.spot_intro q9 q29 5 q17 39 rfl rfl) q6 _ (@Tropic.spot_intro q9 q29 1 q6 39 rfl rfl) (Tropic.Op.divRow q9 (q5 * HPrime.log p) q16)
                                                    (@Tropic.Step.cmp_z q9 q19 q6 q11 q1))) :); have q51 := (fun (q48 : Tropic.Good q9 false false (HPrime.log p)) => have q49 := (Tropic.Step.prod_right q9 q5 (HPrime.log p)
                                                    (q5 * HPrime.log p) rfl q48 :); have q50 := (Tropic.Step.prod_left q9 (q5 * HPrime.log p) q17 q6 (Tropic.Op.divRow q9 (q5 * HPrime.log p) q16) q49 :);
                                                    (Tropic.Step.cmp_z q9 q19 q6 q11 q1 q50 :) :); have q52 := (Tropic.Mag.weak _ _ _ _ _ _ q30 _ _ (Tropic.spot_intro q9 q29 0 q11 39 rfl rfl) (@Tropic.Op.impApp _ _
                                                    (@Settings.on_p q3 p) hp) q51 (@Tropic.Mag.rightMark q9 _ _ q34 q37) :); have q88 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q29 _ _ q33) _ q87 :);
                                                    have q93 := (Tropic.Mag.weak _ _ _ _ _ _ q30 _ _ (Tropic.spot_intro q9 q29 0 q11 39 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) q51 q92 :); have q97 := (fun
                                                    (q94 : Tropic.Good q9 false false q5) => have q95 := (Tropic.Step.prod_left q9 q5 (HPrime.log p) (q5 * HPrime.log p) rfl q94 :); have q96 := (Tropic.Step.prod_left q9
                                                    (q5 * HPrime.log p) q17 q6 (Tropic.Op.divRow q9 (q5 * HPrime.log p) q16) q95 :); (Tropic.Step.cmp_z q9 q19 q6 q11 q1 q96 :) :); have q129 := (fun (q80 : Tropic.Cmp q9 q43 q5 q16) =>
                                                    have q99 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q29 2 q5 39 rfl rfl) _ _ (Tropic.spot_intro q9 q29 26 q16 39 rfl rfl) q80 q97 q98 :); have q100 := (Tropic.Mag.plus _ _ _ _
                                                    (@Tropic.Mag.ofUnit q9 q29 _ _ (@Tropic.Mag.ofMul q9 q29 _ _ q31 q17 _ (Tropic.spot_intro q9 q29 5 q17 39 rfl rfl) q6 _ (Tropic.spot_intro q9 q29 1 q6 39 rfl rfl) (Tropic.Op.divRow q9
                                                    (q5 * HPrime.log p) q16) (@Tropic.Step.cmp_z q9 q19 q6 q11 q1))) _ (Tropic.Mag.plus _ _ _ _ q93 _ q99) :); have q101 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                    (Tropic.spot_intro q9 q29 0 q11 39 rfl rfl) _ _ (Tropic.spot_intro q9 q29 1 q6 39 rfl rfl) q1 q14 _ (Tropic.Mag.plus _ _ _ _ q88 _ q100) (@Tropic.checked q9 q29 _ 39 rfl rfl) :);
                                                    have q110 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q101 q103) q109 :); have q117 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q110 q116)
                                                    (@Tropic.Mag.forceOut q9 q29 _ q10 q11 _ (Tropic.spot_intro q9 q29 0 q11 39 rfl rfl) _ _ (@Tropic.spot_intro q9 q29 13 _ 39 rfl rfl) q12 q14 _ (@Tropic.Mag.weak q9 q29 _ q13 _ _
                                                    (@Tropic.spot_intro q9 q29 13 _ 39 rfl rfl) q11 _ (Tropic.spot_intro q9 q29 0 q11 39 rfl rfl) (And.left q7) (Tropic.Step.cmp_z _ _ _ _ q12) (@Tropic.Mag.rightMark q9 _ _ q13
                                                    (Tropic.Mag.leftMark _ _ _ _ q89))) (@Tropic.checked q9 q29 _ 39 rfl rfl)) :); have q128 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q117 q122) q127 :);
                                                    (Tropic.Mag.finish _ _ q128 :) :); have q130 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q29 26 q16 39 rfl rfl) q129 :); have q131 := (Tropic.Lin.times _ _ _ _
                                                    (Tropic.Pack.spot (Nat.pow 39 26)) q130 4 :); have q164 := (fun (q132 : Tropic.Cmp q9 q43 q5 q26) => have q144 := (fun (q142 : Tropic.Good q9 true false q26) =>
                                                    have q143 := (Tropic.Step.sign_zero _ _ q142 (@Iff.mp _ _ (@Tropic.Op.leSub q9 _ q21) (@And.right _ _ (@And.right _ _ hs))) :); (Tropic.Step.cmp_link _ _ _ _ q132 q97 q143 :) :);
                                                    have q146 := (fun (q133 : ¬Tropic.Cmp q9 q43 q26 q21) => have q139 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q29 7 q21 39 rfl rfl) q133 :);
                                                    have q140 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 20)) q138 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))) q139 :); have q141 := (Tropic.Lin.plus _ _ _ _ _
                                                    (@Tropic.Lin.ofZero q9 q29 _ q26 _ (@Tropic.Lin.radd q9 q29 q26 _ (Tropic.spot_intro q9 q29 21 q26 39 rfl rfl) q21 _ (Tropic.spot_intro q9 q29 7 q21 39 rfl rfl) _ _
                                                    (@Tropic.spot_intro q9 q29 20 _ 39 rfl rfl) (@Tropic.Op.subRow q9 _ q21))) _ q140 :); (Tropic.Lin.finish q9 q29 true q26 false (Tropic.Pack.spot (Nat.pow 39 21))
                                                    (Tropic.spot_intro q9 q29 21 q26 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 21)) (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 39 20)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))))) q141 0
                                                    (@Tropic.checked q9 q29 _ 39 rfl rfl) q144 :) :); have q147 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q29 21 q26 39 rfl rfl) _ _ (Tropic.spot_intro q9 q29 7 q21 39 rfl rfl)
                                                    (Classical.byContradiction q146) (Tropic.Step.cmp_link _ _ _ _ q132 q97) q45 :); have q148 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q29 _ _ q52 _
                                                    (@Tropic.Mag.weak q9 q29 _ q43 q5 _ (Tropic.spot_intro q9 q29 2 q5 39 rfl rfl) q26 _ (Tropic.spot_intro q9 q29 21 q26 39 rfl rfl) q132 q97 q45)) _ (Tropic.Mag.plus _ _ _ _ q69 _ q147) :);
                                                    have q149 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q36 _ q47) _ q148 :); have q150 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q29 0 q11 39 rfl rfl) _ _
                                                    (Tropic.spot_intro q9 q29 1 q6 39 rfl rfl) q1 q14 _ q149 (@Tropic.checked q9 q29 _ 39 rfl rfl) :); have q155 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q150 q152) q154 :);
                                                    have q156 := (Tropic.Mag.joinOut _ _ _ _ q155 (@Tropic.Mag.forceOut q9 q29 _ q10 q11 _ (Tropic.spot_intro q9 q29 0 q11 39 rfl rfl) _ _ (@Tropic.spot_intro q9 q29 13 _ 39 rfl rfl) q12 q14 _
                                                    (@Tropic.Mag.weak q9 q29 _ q13 _ _ (@Tropic.spot_intro q9 q29 13 _ 39 rfl rfl) q11 _ (Tropic.spot_intro q9 q29 0 q11 39 rfl rfl) (And.left q7) (Tropic.Step.cmp_z _ _ _ _ q12)
                                                    (@Tropic.Mag.rightMark q9 _ _ q13 q38)) (@Tropic.checked q9 q29 _ 39 rfl rfl)) :); have q161 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q156 q158) q160 :);
                                                    (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q161 q162) :) :); have q165 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q29 21 q26 39 rfl rfl) q164 :);
                                                    have q166 := (Tropic.Lin.plus _ _ _ _ _ q131 (Tropic.Pack.spot (Nat.pow 39 21)) q165 :); have q198 := (fun (q167 : Tropic.Cmp q9 q43 q5 q27) => have q186 := (fun
                                                    (q184 : Tropic.Good q9 true false q27) => have q185 := (Tropic.Step.sign_zero _ _ q184 (@Iff.mp _ _ (@Tropic.Op.leSub q9 _ q21) (@And.left _ _ ht)) :);
                                                    (Tropic.Step.cmp_link _ _ _ _ q167 q97 q185 :) :); have q188 := (fun (q168 : ¬Tropic.Cmp q9 q43 q27 q21) => have q178 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                    (Tropic.spot_intro q9 q29 7 q21 39 rfl rfl) q168 :); have q183 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))) q178 (Tropic.Pack.spot
                                                    (Nat.pow 39 27)) q182 :); (Tropic.Lin.finish q9 q29 true q27 false (Tropic.Pack.spot (Nat.pow 39 22)) (Tropic.spot_intro q9 q29 22 q27 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 22)) (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 23))))
                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 27)) (Tropic.Pack.spot (Nat.pow 39 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 23))))))
                                                    (Tropic.Pack.spot (Nat.pow 39 26))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.spot (Nat.pow 39 27)))) (Tropic.Lin.plus _ _ _ _ _ q177 _ q183) 0
                                                    (@Tropic.checked q9 q29 _ 39 rfl rfl) q186 :) :); have q189 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q29 22 q27 39 rfl rfl) _ _ (Tropic.spot_intro q9 q29 7 q21 39 rfl rfl)
                                                    (Classical.byContradiction q188) (Tropic.Step.cmp_link _ _ _ _ q167 q97) q45 :); have q190 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 q29 _ q43 q5 _
                                                    (Tropic.spot_intro q9 q29 2 q5 39 rfl rfl) q27 _ (Tropic.spot_intro q9 q29 22 q27 39 rfl rfl) q167 q97 q45) _ q189 :); have q191 := (Tropic.Mag.plus _ _ _ _
                                                    (Tropic.Mag.plus _ _ _ _ q52 _ q69) _ q190 :); have q192 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q36 _ q47) _ q191 :); have q193 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                    (Tropic.spot_intro q9 q29 0 q11 39 rfl rfl) _ _ (Tropic.spot_intro q9 q29 1 q6 39 rfl rfl) q1 q14 _ q192 (@Tropic.checked q9 q29 _ 39 rfl rfl) :); have q194 := (Tropic.Mag.joinOut _ _ _ _
                                                    (Tropic.Mag.joinOut _ _ _ _ q193 q152) q154 :); have q195 := (Tropic.Mag.joinOut _ _ _ _ q194 (@Tropic.Mag.forceOut q9 q29 _ q10 q11 _ (Tropic.spot_intro q9 q29 0 q11 39 rfl rfl) _ _
                                                    (@Tropic.spot_intro q9 q29 13 _ 39 rfl rfl) q12 q14 _ (@Tropic.Mag.weak q9 q29 _ q13 _ _ (@Tropic.spot_intro q9 q29 13 _ 39 rfl rfl) q11 _ (Tropic.spot_intro q9 q29 0 q11 39 rfl rfl)
                                                    (And.left q7) (Tropic.Step.cmp_z _ _ _ _ q12) (@Tropic.Mag.rightMark q9 _ _ q13 q38)) (@Tropic.checked q9 q29 _ 39 rfl rfl)) :); have q196 := (Tropic.Mag.joinOut _ _ _ _
                                                    (Tropic.Mag.joinOut _ _ _ _ q195 q158) q160 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q196 q162) :) :); have q199 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                    (Tropic.spot_intro q9 q29 22 q27 39 rfl rfl) q198 :); have q200 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 22))) q199 2 :); have q224 := (fun
                                                    (q201 : Tropic.Cmp q9 q43 q5 q28) => have q213 := (fun (q211 : Tropic.Good q9 true false q28) => have q212 := (Tropic.Step.sign_zero _ _ q211 (@Iff.mp _ _ (@Tropic.Op.leSub q9 _ q21)
                                                    (@And.right _ _ (@And.right _ _ ht))) :); (Tropic.Step.cmp_link _ _ _ _ q201 q97 q212 :) :); have q215 := (fun (q202 : ¬Tropic.Cmp q9 q43 q28 q21) =>
                                                    have q208 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q29 7 q21 39 rfl rfl) q202 :); have q209 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 19)) q207
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))) q208 :); have q210 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q29 _ q28 _ (@Tropic.Lin.radd q9 q29 q28 _
                                                    (Tropic.spot_intro q9 q29 24 q28 39 rfl rfl) q21 _ (Tropic.spot_intro q9 q29 7 q21 39 rfl rfl) _ _ (@Tropic.spot_intro q9 q29 19 _ 39 rfl rfl) (@Tropic.Op.subRow q9 _ q21))) _ q209 :);
                                                    (Tropic.Lin.finish q9 q29 true q28 false (Tropic.Pack.spot (Nat.pow 39 24)) (Tropic.spot_intro q9 q29 24 q28 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 39 24)) (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 19)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 19))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))))) q210 0 (@Tropic.checked q9 q29 _ 39 rfl rfl) q213 :) :); have q216 := (Tropic.Mag.weak _ _ _ _ _ _
                                                    (Tropic.spot_intro q9 q29 24 q28 39 rfl rfl) _ _ (Tropic.spot_intro q9 q29 7 q21 39 rfl rfl) (Classical.byContradiction q215) (Tropic.Step.cmp_link _ _ _ _ q201 q97) q45 :);
                                                    have q217 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q29 _ _ q52 _ (@Tropic.Mag.weak q9 q29 _ q43 q5 _ (Tropic.spot_intro q9 q29 2 q5 39 rfl rfl) q28 _
                                                    (Tropic.spot_intro q9 q29 24 q28 39 rfl rfl) q201 q97 q45)) _ (Tropic.Mag.plus _ _ _ _ q69 _ q216) :); have q218 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q36 _ q47) _ q217 :);
                                                    have q219 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q29 0 q11 39 rfl rfl) _ _ (Tropic.spot_intro q9 q29 1 q6 39 rfl rfl) q1 q14 _ q218
                                                    (@Tropic.checked q9 q29 _ 39 rfl rfl) :); have q220 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q219 q152) q154 :); have q221 := (Tropic.Mag.joinOut _ _ _ _ q220
                                                    (@Tropic.Mag.forceOut q9 q29 _ q10 q11 _ (Tropic.spot_intro q9 q29 0 q11 39 rfl rfl) _ _ (@Tropic.spot_intro q9 q29 13 _ 39 rfl rfl) q12 q14 _ (@Tropic.Mag.weak q9 q29 _ q13 _ _
                                                    (@Tropic.spot_intro q9 q29 13 _ 39 rfl rfl) q11 _ (Tropic.spot_intro q9 q29 0 q11 39 rfl rfl) (And.left q7) (Tropic.Step.cmp_z _ _ _ _ q12) (@Tropic.Mag.rightMark q9 _ _ q13 q38))
                                                    (@Tropic.checked q9 q29 _ 39 rfl rfl)) :); have q222 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q221 q158) q160 :); (Tropic.Mag.finish _ _
                                                    (Tropic.Mag.joinOut _ _ _ _ q222 q162) :) :); have q225 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q29 24 q28 39 rfl rfl) q224 :); have q231 := (fun
                                                    (q70 : ¬Tropic.Cmp q9 q43 q5 q23) => have q226 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q29 8 q23 39 rfl rfl) q70 :); have q227 := (Tropic.Lin.times _ _ _ _
                                                    (Tropic.Pack.spot (Nat.pow 39 8)) q226 2 :); have q228 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 24)) q225 _ q227 :); have q229 := (Tropic.Lin.plus _ _ _ _ _
                                                    (Tropic.Lin.plus _ _ _ _ _ q79 _ q166) _ (Tropic.Lin.plus _ _ _ _ _ q200 _ q228) :); (Tropic.Lin.finish q9 q29 false q5 false (Tropic.Pack.spot (Nat.pow 39 2))
                                                    (Tropic.spot_intro q9 q29 2 q5 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 39 19)) (Tropic.Pack.spot (Nat.pow 39 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 39 21)) (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 20))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 39 22)) (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 23)))) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 24)) (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 19))))) (Tropic.Pack.plus (Tropic.Pack.times
                                                    (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 25)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 26)) 2))) 2) (Tropic.Pack.times
                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 8)) (Tropic.Pack.spot (Nat.pow 39 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 23))))) 2))))
                                                    (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 26)) 4) (Tropic.Pack.spot (Nat.pow 39 21)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 39 22))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 24)) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 8)) 2)))) q229 0 (@Tropic.checked q9 q29 _ 39 rfl rfl) q97 :) :);
                                                    have q232 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q29 2 q5 39 rfl rfl) _ _ (Tropic.spot_intro q9 q29 8 q23 39 rfl rfl) (Classical.byContradiction q231) q97 q45 :);
                                                    have q245 := (fun (q242 : Tropic.Good q9 true false q23) => have q243 := (Tropic.Step.sign_zero _ _ q242 (@Iff.mp _ _ (@Tropic.Op.leSub q9 _ _) (@b_le t)) :); (Tropic.Step.cmp_link _ _ _ _
                                                    (Classical.byContradiction q231) q97 q243 :) :); have q247 := (fun (q233 : ¬Tropic.Cmp q9 q43 q23 q21) => have q236 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                    (Tropic.spot_intro q9 q29 7 q21 39 rfl rfl) q233 :); have q237 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q23 _ q235) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 39 7))) q236 :); (Tropic.Lin.finish q9 q29 true q23 false (Tropic.Pack.spot (Nat.pow 39 8)) (Tropic.spot_intro q9 q29 8 q23 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 22)) (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 39 23)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 27)) (Tropic.Pack.spot (Nat.pow 39 26))) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 39 23))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 25)) 1) (Tropic.Pack.swap
                                                    (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 26)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 8)) (Tropic.Pack.spot (Nat.pow 39 25))) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 39 23)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 22))) (Tropic.Pack.times
                                                    (Tropic.Pack.spot (Nat.pow 39 27)) 2))) (Tropic.Lin.plus _ _ _ _ _ q237 _ q241) 0 (@Tropic.checked q9 q29 _ 39 rfl rfl) q245 :) :); have q248 := (Tropic.Step.cmp_link _ _ _ _
                                                    (Classical.byContradiction q231) q97 :); have q249 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q29 8 q23 39 rfl rfl) _ _ (Tropic.spot_intro q9 q29 7 q21 39 rfl rfl)
                                                    (Classical.byContradiction q247) q248 q45 :); have q250 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q52 _ q69) _ (Tropic.Mag.plus _ _ _ _ q232 _ q249) :);
                                                    have q251 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q36 _ q47) _ q250 :); have q253 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q29 0 q11 39 rfl rfl) _ _
                                                    (Tropic.spot_intro q9 q29 1 q6 39 rfl rfl) q1 q14 _ q251 q252 :); have q254 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q253 q152) q154 :);
                                                    have q255 := (Tropic.Mag.joinOut _ _ _ _ q254 (@Tropic.Mag.forceOut q9 q29 _ q10 q11 _ (Tropic.spot_intro q9 q29 0 q11 39 rfl rfl) _ _ (@Tropic.spot_intro q9 q29 13 _ 39 rfl rfl) q12 q14 _
                                                    (@Tropic.Mag.weak q9 q29 _ q13 _ _ (@Tropic.spot_intro q9 q29 13 _ 39 rfl rfl) q11 _ (Tropic.spot_intro q9 q29 0 q11 39 rfl rfl) (And.left q7) (Tropic.Step.cmp_z _ _ _ _ q12)
                                                    (@Tropic.Mag.rightMark q9 _ _ q13 q38)) (@Tropic.checked q9 q29 _ 39 rfl rfl)) :); have q256 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q255 q158) q160 :);
                                                    (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q256 q162) :)
                                                  exact Classical.byContradiction q258)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                              rename_i qi1 _
                                                                                              let q2 := z.toSettings
                                                                                              let q3 := Scale.v q2.G
                                                                                              let q4 := (Slot.t t + Slot.t s) * HPrime.log p
                                                                                              let q5 := q4 / Slot.a t
                                                                                              have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                              let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                                                              let q9 := 0 - q5
                                                                                              let q10 := max q9 0
                                                                                              let q11 := Tropic.Step.zero q8
                                                                                              have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                              let q13 := Tropic.Op.inv q8 2
                                                                                              let q14 : (Tropic.Basis q8) := { base := 11, env := Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => Tropic.Op.sub q8 q10 q11)
                                                                                                                                 (Tropic.fork q8 1 (fun h => q11) fun h => q10)) (Tropic.fork q8 3 (fun h => q9) (Tropic.fork q8 4 (fun h => q5)
                                                                                                                                 fun h => Tropic.Op.sub q8 q10 q9))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => Slot.t t) (Tropic.fork q8 7
                                                                                                (fun h => Slot.t s) fun h => Slot.t t + Slot.t s)) (Tropic.fork q8 10 (Tropic.fork q8 9 (fun h => 1 / 2) fun h => q13) (Tropic.fork q8 11
                                                                                                (fun h => Tropic.Op.sub q8 (1 / 2) (HPrime.log p)) fun h => HPrime.log p))) }
                                                                                              have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q14 3 q9 11 rfl rfl) _ _ (Tropic.spot_intro q8 q14 4 q5 11 rfl rfl) _ _
                                                                                                (Tropic.spot_intro q8 q14 1 q11 11 rfl rfl) (Tropic.Op.subRow q8 q11 q5)
                                                                                              have q16 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q8 q14 5 _ 11 rfl rfl) _ _ (Tropic.spot_intro q8 q14 3 q9 11 rfl rfl) _ _
                                                                                                (Tropic.spot_intro q8 q14 2 q10 11 rfl rfl) (Tropic.Op.subRow q8 q10 q9)
                                                                                              have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q16
                                                                                              have q18 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q11)
                                                                                              have q19 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q8 q14 1 q11 11 rfl rfl) q18
                                                                                              have q20 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q17) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q19
                                                                                              have q23 := Tropic.Lin.ofZero _ _ true (Slot.t t) _ (@Tropic.Lin.rzNeg q8 q14 _ (@Tropic.Lin.radd q8 q14 _ _ (Tropic.spot_intro q8 q14 6
                                                                                                (Slot.t t) 11 rfl rfl) _ _ (@Tropic.spot_intro q8 q14 7 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q8 q14 8 _ 11 rfl rfl) rfl))
                                                                                              have q26 := fun (q24 : ¬Tropic.Good q8 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q8 true true (Slot.t s))
                                                                                                (Tropic.Op.ltNot q8 q11 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q24)
                                                                                              have q27 := Tropic.Lin.ofGood _ _ _ (Slot.t t) _ _ _ (Tropic.spot_intro q8 q14 7 (Slot.t s) 11 rfl rfl) (Classical.byContradiction q26)
                                                                                              have q28 := Tropic.spot_intro q8 q14 8 (Slot.t t + Slot.t s) 11 rfl rfl
                                                                                              have q32 := fun (q22 : ¬Tropic.Good q8 true false (Slot.t t + Slot.t s)) => have q29 := (Tropic.Lin.ofGood _ _ true (Slot.t t) true _ _ q28
                                                                                                (Tropic.Step.sign_cover _ _ q22) :); have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 7)) q27 (Tropic.Pack.swap
                                                                                                (Tropic.Pack.spot (Nat.pow 11 8))) q29 :); (Tropic.Lin.finish q8 q14 true (Slot.t t) true (Tropic.Pack.spot (Nat.pow 11 6))
                                                                                                                                              (Tropic.spot_intro q8 q14 6 (Slot.t t) 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot
                                                                                                                                              (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Pack.plus
                                                                                                                                              (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8)))))
                                                                                                                                              (Tropic.Lin.plus _ _ _ _ _ q23 _ q30) 0 (@Tropic.checked q8 q14 _ 11 rfl rfl) (@Iff.mp _ _
                                                                                                (@Tropic.Op.ltNot q8 q11 _) (@Slot.t_pos t)) :)
                                                                                              let q35 := Tropic.Step.one q8
                                                                                              have q36 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q8 q35 2) (Tropic.Op.oneRow q8)
                                                                                              have q37 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q14 9 (1 / 2) 11 rfl rfl) _ _ (Tropic.spot_intro q8 q14 10 q13 11 rfl rfl) _ _ q36
                                                                                              have q38 := Tropic.Lin.rzPlus _ _ _ q37 _ (@Tropic.Lin.radd q8 q14 _ _ (@Tropic.spot_intro q8 q14 11 _ 11 rfl rfl) _ _
                                                                                                (@Tropic.spot_intro q8 q14 12 _ 11 rfl rfl) _ _ (Tropic.spot_intro q8 q14 9 (1 / 2) 11 rfl rfl) (@Tropic.Op.subRow q8 _ _))
                                                                                              have q39 := Tropic.spot_intro q8 q14 12 (HPrime.log p) 11 rfl rfl
                                                                                              have q40 := Tropic.spot_intro q8 q14 11 (Tropic.Op.sub q8 (1 / 2) (HPrime.log p)) 11 rfl rfl
                                                                                              have q41 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q8 (1 / 2) (HPrime.log p)) (And.left
                                                                                                (HPrime.log_bounds p))
                                                                                              have q44 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q8 2)
                                                                                              have q46 := fun (q34 : ¬Tropic.Promo q8 true q13 (HPrime.log p)) => have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 11 12))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q39 q34) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11)))
                                                                                                (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q40 q41) :); have q43 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q38) _ q42 :);
                                                                                                (Tropic.Lin.finish q8 q14 true q13 true (Tropic.Pack.spot (Nat.pow 11 10)) (Tropic.spot_intro q8 q14 10 q13 11 rfl rfl) (Tropic.Pack.plus
                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                   (Tropic.Pack.spot (Nat.pow 11 10)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 11)) (Tropic.Pack.spot
                                                                                                   (Nat.pow 11 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                   (Nat.pow 11 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11))))) q43 0 (@Tropic.checked q8 q14 _ 11 rfl rfl)
                                                                                                   (Tropic.Op.scalePos _ _ _ _ q44) :)
                                                                                              have q48 := fun (q33 : ¬Tropic.Good q8 true false (HPrime.log p)) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q46)
                                                                                                (Tropic.Step.sign_cover _ _ q33)
                                                                                              have q49 := Tropic.Step.prod_sign q8 (Slot.t t + Slot.t s) (HPrime.log p) q4 rfl false false (Classical.byContradiction q32)
                                                                                                (Classical.byContradiction q48)
                                                                                              let q51 := Tropic.Op.inv q8 (HB.a (Slot.I t))
                                                                                              have q53 := fun (q50 : ¬Tropic.Good q8 true false q51) => @Iff.mp (0 < HB.a (Slot.I t)) (¬Tropic.Good q8 true true (HB.a (Slot.I t)))
                                                                                                (Tropic.Op.ltNot q8 q11 (HB.a (Slot.I t))) (HB.a_pos (Slot.I t)) (@Iff.mp _ _ (@Tropic.Step.inv_good q8 _ q51 rfl _ _)
                                                                                                (@Tropic.Step.sign_cover q8 q51 q50))
                                                                                              have q54 := Tropic.Step.prod_sign q8 q4 q51 q5 (Tropic.Op.divRow q8 q4 (HB.a (Slot.I t))) false false q49 (Classical.byContradiction q53)
                                                                                              have q55 := fun (q21 : Tropic.Promo q8 false q10 q5) => Tropic.Step.promo_sign _ _ _ _ q21 q54
                                                                                              have q56 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q14 4 q5 11 rfl rfl) q55
                                                                                              have q62 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                                              have q63 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v (d z.toParams)) q2.bar q35) (@Iff.refl _) (@And.right _ _ (@gaps_d _))
                                                                                              have q64 := Tropic.Step.cmp_link q8 (Scale.v q2.r) q2.bar q35 (And.left q62) (Tropic.Step.cmp_z _ _ _ _ q63)
                                                                                              have q66 := Tropic.Lin.ofZero _ _ true q10 _ (@Tropic.Lin.rzNeg q8 q14 _ (@Tropic.Lin.radd q8 q14 _ _
                                                                                                (@Tropic.spot_intro q8 q14 0 _ 11 rfl rfl) q11 _ (Tropic.spot_intro q8 q14 1 q11 11 rfl rfl) q10 _ (Tropic.spot_intro q8 q14 2 q10 11 rfl rfl)
                                                                                                (@Tropic.Op.subRow q8 q10 q11)))
                                                                                              have q67 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q11)
                                                                                              have q68 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q8 q14 1 q11 11 rfl rfl) q67
                                                                                              have q69 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q8 q14 0 _ 11 rfl rfl) (Tropic.Op.maxY q8 q9 q11)
                                                                                              have q70 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 1)) q68 (Tropic.Pack.spot (Nat.pow 11 0)) q69
                                                                                              have q72 := fun (q65 : ¬Tropic.Good q8 true false q10) => Tropic.Lin.finish q8 q14 true q10 false (Tropic.Pack.spot (Nat.pow 11 2))
                                                                                                (Tropic.spot_intro q8 q14 2 q10 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                (Nat.pow 11 1)) (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Lin.plus _ _ _ _ _ q66 _ q70) 0 (@Tropic.checked q8 q14 _ 11 rfl rfl) q65
                                                                                              have q81 := Tropic.spot_intro q8 q14 0 (Tropic.Op.sub q8 q10 q11) 11 rfl rfl
                                                                                              have q83 := Tropic.Lin.ofZero _ _ true q10 _ (@Tropic.Lin.radd q8 q14 _ _ q81 q11 _ (Tropic.spot_intro q8 q14 1 q11 11 rfl rfl) q10 _
                                                                                                (Tropic.spot_intro q8 q14 2 q10 11 rfl rfl) (@Tropic.Op.subRow q8 q10 q11))
                                                                                              have q85 := fun (q1 : ¬AlmostLE q3 0 q5) => have q61 := (fun (q60 : ¬Tropic.Cmp q8 q3 q35 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q60) :);
                                                                                                have q75 := (fun (q59 : Tropic.Good q8 true true q10) => have q73 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q72) q59 :);
                                                                                                (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q61) q64 q73 :) :); have q77 := (fun (q6 : ¬Tropic.Cmp q8 (Tropic.Step.two q8) q10
                                                                                                (Tropic.Op.sub q8 q10 q9)) => have q57 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q8 q14 5 _ 11 rfl rfl) q6 :);
                                                                                                have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 4)) q56 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q57 :);
                                                                                                (Tropic.Lin.finish q8 q14 true q10 true (Tropic.Pack.spot (Nat.pow 11 2)) (@Tropic.spot_intro q8 _ 2 q10 11 rfl rfl) (Tropic.Pack.plus
                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot
                                                                                                (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5))
                                                                                                (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))
                                                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))))
                                                                                                (Tropic.Lin.plus _ _ _ _ _ q20 _ q58) 0 (@Tropic.checked q8 q14 _ 11 rfl rfl) q75 :) :); have q78 := (Tropic.Step.cmp_link _ _ _ _
                                                                                                (Classical.byContradiction q61) q64 :); have q79 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q77) q78 :);
                                                                                                have q80 := (Tropic.Step.of_zero _ (Tropic.Op.sub q8 q10 q11) true (Tropic.Op.maxComp q8 q9 q11 q79) :); have q82 := (Tropic.Lin.plus _ _ _ _
                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))
                                                                                                (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q81 q80) :);
                                                                                                (Tropic.Lin.finish q8 q14 true q10 true (Tropic.Pack.spot (Nat.pow 11 2)) (@Tropic.spot_intro _ _ 2 _ 11 rfl rfl) (Tropic.Pack.plus
                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                   (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                   (Nat.pow 11 0))))) (Tropic.Lin.plus _ _ _ _ _ q83 _ q82) 0 (@Tropic.checked q8 q14 _ 11 rfl rfl) q75 :)
                                                                                              exact Classical.byContradiction q85))
    (show z.ask p s + z.ask p t ≤ₐ[z.G.v] ((t.t+s.t)*p.log/t.a)*t.a by
      rw [div_mul_cancel₀ _ t.a_pos.ne',add_mul]
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 _
       let q2 := z.toParams
       let q3 := q2.toSettings
       let q4 := Scale.v q3.G
       let q5 := ask q2 p s
       let q6 := ask q2 p t
       let q7 := q5 + q6
       let q8 := Slot.t t * HPrime.log p + Slot.t s * HPrime.log p
       have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q11 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q10 }
       let q12 := Tropic.Step.two q11
       let q13 := q7 - q8
       let q14 := max q13 0
       let q15 := Tropic.Step.one q11
       let q16 := Tropic.Op.sub q11 q14 q13
       let q17 : (Tropic.Basis q11) := { base := 23, env := Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q5 - Slot.t s * HPrime.log p) (Tropic.fork q11 1 (fun h => q15) fun h => q14)) (Tropic.fork q11 4
                                           (Tropic.fork q11 3 (fun h => q5) fun h => q6) (Tropic.fork q11 5 (fun h => q7) fun h => Slot.t t * HPrime.log p))) (Tropic.fork q11 9 (Tropic.fork q11 7 (fun h => Slot.t s * HPrime.log p)
         (Tropic.fork q11 8 (fun h => q8) fun h => q13)) (Tropic.fork q11 11 (Tropic.fork q11 10 (fun h => q16) fun h => q6 - Slot.t t * HPrime.log p) (Tropic.fork q11 12 (fun h => Tropic.Op.sub q11 q14 (Tropic.Step.zero q11)) fun h =>
         Tropic.Step.zero q11))) }
       have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q17 3 q5 23 rfl rfl) _ _ (Tropic.spot_intro q11 q17 4 q6 23 rfl rfl) _ _ (Tropic.spot_intro q11 q17 5 q7 23 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q7)
       have q19 := Tropic.spot_intro q11 q17 6 (Slot.t t * HPrime.log p) 23 rfl rfl
       have q20 := Tropic.spot_intro q11 q17 7 (Slot.t s * HPrime.log p) 23 rfl rfl
       have q21 := Tropic.Lin.radd _ _ _ _ q19 _ _ q20 _ _ (Tropic.spot_intro q11 q17 8 q8 23 rfl rfl) rfl
       have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q17 9 q13 23 rfl rfl) _ _ (Tropic.spot_intro q11 q17 8 q8 23 rfl rfl) _ _ (Tropic.spot_intro q11 q17 5 q7 23 rfl rfl) (Tropic.Op.subRow q11 q7 q8)
       have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ (Tropic.Lin.rzPlus _ _ _ q21 _ q22)
       have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q17 _ (@Tropic.Lin.radd q11 q17 _ _ (@Tropic.spot_intro q11 q17 0 _ 23 rfl rfl) _ _ q20 q5 _ (Tropic.spot_intro q11 q17 3 q5 23 rfl rfl) (@Tropic.Op.subRow q11 q5 _))) _
         (@Tropic.Lin.rzNeg q11 q17 _ (@Tropic.Lin.radd q11 q17 _ _ (@Tropic.spot_intro q11 q17 11 _ 23 rfl rfl) _ _ q19 q6 _ (Tropic.spot_intro q11 q17 4 q6 23 rfl rfl) (@Tropic.Op.subRow q11 q6 _)))
       have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q17 _ (@Tropic.Lin.radd q11 q17 q16 _ (@Tropic.spot_intro q11 q17 10 q16 23 rfl rfl) q13 _ (Tropic.spot_intro q11 q17 9 q13 23 rfl rfl) q14 _
         (@Tropic.spot_intro q11 q17 2 q14 23 rfl rfl) (@Tropic.Op.subRow q11 q14 q13))) _ q24
       have q26 := Tropic.Lin.ofZero _ _ false q14 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q25)
       have q30 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
       have q31 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v (d q2)) q3.bar q15) (@Iff.refl _) (@And.right _ _ (@gaps_d q2))
       have q32 := Tropic.Step.cmp_link q11 (Scale.v q3.r) q3.bar q15 (And.left q30) (Tropic.Step.cmp_z _ _ _ _ q31)
       have q35 := Tropic.Lin.ofZero _ _ false q14 _ (@Tropic.Lin.rzNeg q11 q17 _ (@Tropic.Lin.radd q11 q17 _ _ (@Tropic.spot_intro q11 q17 12 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q11 q17 13 _ 23 rfl rfl) q14 _
         (Tropic.spot_intro q11 q17 2 q14 23 rfl rfl) (@Tropic.Op.subRow q11 q14 _)))
       have q36 := Tropic.spot_intro q11 q17 13 (Tropic.Step.zero q11) 23 rfl rfl
       have q37 := Tropic.Lin.ofGood _ _ false q14 false _ _ q36 rfl
       have q56 := Tropic.spot_intro q11 q17 0 (q5 - Slot.t s * HPrime.log p) 23 rfl rfl
       have q57 := @Iff.mp _ (¬Tropic.Cmp q11 q4 q15 (q5 - Slot.t s * HPrime.log p)) (@Iff.refl _) (ask_approx _ hp s)
       have q60 := Tropic.checked q11 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) 23 rfl rfl
       have q62 := fun (q1 : ¬AlmostLE q4 q7 q8) => have q29 := (fun (q28 : ¬Tropic.Cmp q11 q4 q15 q14) => q1 (@Iff.mpr _ _ (@Iff.refl _) q28) :); have q33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q32 :);
         have q42 := (fun (q34 : ¬Tropic.Good q11 false false q16) => have q38 := (Tropic.Op.maxComp q11 q13 (Tropic.Step.zero q11) q34 :); have q39 := (Tropic.Lin.ofGood _ _ false q14 false _ _
         (@Tropic.spot_intro q11 q17 12 _ 23 rfl rfl) q38 :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 13)) q37 (Tropic.Pack.spot (Nat.pow 23 12)) q39 :); (Tropic.Lin.finish q11 q17 false q14 false
         (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q11 q17 2 q14 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 13)))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 12)))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q40) 0
         (@Tropic.checked q11 q17 _ 23 rfl rfl) q33 :) :); have q44 := (fun (q27 : Tropic.Cmp q11 q12 q14 q16) => Tropic.Step.cmp_link _ _ _ _ q27 q33 (Classical.byContradiction q42) :); have q45 := (Tropic.Lin.ofSmall _ _ false _ false _ _
         (Tropic.spot_intro q11 q17 10 q16 23 rfl rfl) q44 :); have q46 := (Tropic.Lin.plus _ _ _ _ _ q26 (Tropic.Pack.spot (Nat.pow 23 10)) q45 :); have q49 := (fun (q47 : Tropic.Cmp q11 q12 q14 (q6 - Slot.t t * HPrime.log p)) =>
         have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q11 q17 11 _ 23 rfl rfl) _ _ (Tropic.spot_intro q11 q17 1 q15 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@ask_approx q2 p hp t))
         (@Tropic.Step.cmp_link q11 q12 q14 _ q47 q33) _ (@Tropic.Mag.plus q11 q17 q4 _ (@Tropic.Mag.weak q11 q17 q4 q4 q15 _ (Tropic.spot_intro q11 q17 1 q15 23 rfl rfl) q14 _ (Tropic.spot_intro q11 q17 2 q14 23 rfl rfl)
         (Classical.byContradiction q29) q32 (@Tropic.Mag.rootMark q11 q4)) _ (@Tropic.Mag.weak q11 q17 q4 q12 q14 _ (Tropic.spot_intro q11 q17 2 q14 23 rfl rfl) _ _ (@Tropic.spot_intro q11 q17 11 _ 23 rfl rfl) q47 q33
         (@Tropic.Mag.twoMark q11 q4))) (@Tropic.checked q11 q17 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q48 :) :); have q50 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q11 q17 11 _ 23 rfl rfl) q49 :); have q54 := (fun
         (q9 : ¬Tropic.Cmp q11 q12 q14 (q5 - Slot.t s * HPrime.log p)) => have q51 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q11 q17 0 _ 23 rfl rfl) q9 :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
         (Nat.pow 23 0)) q51 (Tropic.Pack.spot (Nat.pow 23 11)) q50 :); (Tropic.Lin.finish q11 q17 false q14 false (Tropic.Pack.spot (Nat.pow 23 2)) (@Tropic.spot_intro q11 _ 2 q14 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9))
         (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot
         (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 23 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))))))
         (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 11)))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q52) 0 (@Tropic.checked q11 q17 _ 23 rfl rfl) q33 :) :);
         have q55 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q54) q33 :); have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q17 1 q15 23 rfl rfl) _ _ (Tropic.spot_intro q11 q17 2 q14 23 rfl rfl)
         (Classical.byContradiction q29) q32 (Tropic.Mag.rootMark q11 q4) :); have q59 := (Tropic.Mag.plus _ _ _ _ q58 _ (@Tropic.Mag.weak q11 q17 q4 q12 q14 _ (Tropic.spot_intro q11 q17 2 q14 23 rfl rfl) _ _ q56
         (Classical.byContradiction q54) q33 (@Tropic.Mag.twoMark q11 q4)) :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ q56 _ _ (Tropic.spot_intro q11 q17 1 q15 23 rfl rfl) q57 q55 _ q59 q60 :); (Tropic.Mag.finish _ _ q61 :)
       exact Classical.byContradiction q62))
  exact (z.marks_hull_roll hp hs z.valid_canon u).le h.marks_Lo
    (Wind.mono _ (sup_le h.fourth_slits.1 (h.slits_u r).1))

lemma ker_Lo_below :
    (z.sightLo s t p).ker ≤
      (z.hull s p .canon).obj.rollIm (z.G.res ((t.t-s.t)*p.log/t.b)) := by
  have hs := h.low; have ht := h.high; have hp := h.has
  rcases le_or_gt (z.G.res ((t.t-s.t)*p.log/t.b)) 0 with neg|pos
  · rw [rollIm_nonpos' _ neg]; exact le_top
  obtain ⟨d,u,r⟩ := z.pulse_low (p := p) ht (by (set_option backward.isDefEq.respectTransparency false in
                                                 rename_i qi1 _
                                                 let q2 := z.toParams
                                                 let q3 := q2.toSettings
                                                 let q4 := q3.G
                                                 let q5 := Slot.t t - Slot.t s
                                                 let q6 := q5 * HPrime.log p / Slot.b t
                                                 have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                 let q9 := HB.b (Slot.I t)
                                                 let q10 := HB.a (Slot.I t)
                                                 let q11 := Tropic.Op.sub q8 q9 q10
                                                 have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                 let q13 := Tropic.Op.sub q8 q9 (2 * Slot.a t)
                                                 let q14 := slotCap q2
                                                 let q15 := Tropic.Op.sub q8 (Slot.t t) q14
                                                 let q16 := Tropic.Op.sub q8 (Slot.t s) q14
                                                 let q17 := (Slot.a t)⁻¹
                                                 let q18 := Tropic.Step.one q8
                                                 let q19 := floorWide q2
                                                 let q20 := Scale.v (d q2)
                                                 let q21 := Scale.v q4
                                                 let q22 : (Tropic.Basis q8) := { base := 31, env := Tropic.fork q8 13 (Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q11) (Tropic.fork q8 1 (fun h => q10) fun h => q9))
                                                                                    (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => 2 * Slot.a t) fun h => q13) (Tropic.fork q8 5 (fun h => q15) fun h => q14))) (Tropic.fork q8 9
                                                                                    (Tropic.fork q8 7 (fun h => Slot.t t) (Tropic.fork q8 8 (fun h => q5) fun h => Slot.t s)) (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q16) fun h =>
                                                                                    Tropic.Op.sub q8 q17 q14) (Tropic.fork q8 12 (fun h => q17) fun h => q18)))) (Tropic.fork q8 20 (Tropic.fork q8 16 (Tropic.fork q8 14 (fun h => q6)
                                                   (Tropic.fork q8 15 (fun h => HPrime.log p) fun h => q5 * HPrime.log p)) (Tropic.fork q8 18 (Tropic.fork q8 17 (fun h => Tropic.Op.inv q8 q9) fun h => Tropic.Step.cost q8 q14)
                                                   (Tropic.fork q8 19 (fun h => q19) fun h => Tropic.Step.cost q8 q19))) (Tropic.fork q8 23 (Tropic.fork q8 21 (fun h => q20) (Tropic.fork q8 22 (fun h => Tropic.Step.cost q8 q20) fun h =>
                                                   q3.bar)) (Tropic.fork q8 25 (Tropic.fork q8 24 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q8 (Scale.v q3.h)) (Tropic.fork q8 26 (fun h => q21) fun h => Tropic.Step.cost q8 q21)))) }
                                                 have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q22 0 q11 31 rfl rfl) _ _ (Tropic.spot_intro q8 q22 1 q10 31 rfl rfl) _ _ (Tropic.spot_intro q8 q22 2 q9 31 rfl rfl)
                                                   (Tropic.Op.subRow q8 q9 q10)
                                                 have q24 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q23) 2
                                                 have q25 := Tropic.spot_intro q8 q22 3 (2 * Slot.a t) 31 rfl rfl
                                                 have q26 := Tropic.Op.scaleMul q8 2 q10 (2 * Slot.a t) 1 2 rfl (Tropic.Op.castRow q8 2)
                                                 have q27 := Tropic.Lin.rscale _ _ _ _ q25 _ _ (Tropic.spot_intro q8 q22 1 q10 31 rfl rfl) _ _ q26
                                                 have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q22 4 q13 31 rfl rfl) _ _ q25 _ _ (Tropic.spot_intro q8 q22 2 q9 31 rfl rfl) (Tropic.Op.subRow q8 q9 (2 * Slot.a t))
                                                 have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q27) _ q28
                                                 have q30 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q29)
                                                 have q32 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                 have q33 := @Iff.mp _ (¬Tropic.Cmp q8 q20 q3.bar q18) (@Iff.refl _) (@And.right _ _ (@gaps_d q2))
                                                 let q34 := Scale.v q3.r
                                                 have q35 := Tropic.Step.cmp_link q8 q34 q3.bar q18 (And.left q32) (Tropic.Step.cmp_z _ _ _ _ q33)
                                                 have q36 := Tropic.spot_intro q8 q22 15 (HPrime.log p) 31 rfl rfl
                                                 have q37 := Tropic.spot_intro q8 q22 16 (q5 * HPrime.log p) 31 rfl rfl
                                                 let q42 := Scale.v q3.u
                                                 let q43 := Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q21 q14) q19) q20) q34) (Scale.v q3.h)) q42
                                                 have q44 := Tropic.spot_intro q8 q22 17 (Tropic.Op.inv q8 q9) 31 rfl rfl
                                                 have q46 := Tropic.Step.inv_good q8 q9 (Tropic.Op.inv q8 q9) rfl false false
                                                 let q54 := Tropic.Step.zero q8
                                                 have q58 := fun (q53 : Tropic.Good q8 false false q10) => have q55 := (Iff.mpr (Tropic.Step.inv_good q8 q10 q17 rfl false false) q53 :); have q56 := (Iff.mp
                                                   (Tropic.Step.inv_good q8 q10 q17 rfl true true) (Tropic.Step.of_zero q8 q17 true q55) :);
                                                   (@Iff.mp (0 < q10) (¬Tropic.Good q8 true true q10) (Tropic.Op.ltNot q8 q54 q10) (HB.a_pos (Slot.I t)) q56 :)
                                                 have q59 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q8 q22 1 q10 31 rfl rfl) _ _ (Tropic.spot_intro q8 q22 12 q17 31 rfl rfl) rfl q58
                                                 have q60 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q8 q43 _ _ (@Tropic.Mag.leftMark q8 q43 _ q42 (@Tropic.Mag.rootMark q8 q43)))
                                                 have q61 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q60)
                                                 have q62 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q22 18 _ 31 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q61)
                                                 have q63 := @Iff.mp _ (¬Tropic.Cmp q8 q42 q14 q18) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                                 let q64 := Tropic.Step.two q8
                                                 have q65 := Tropic.Mag.weak _ _ _ q64 _ _ (Tropic.spot_intro q8 q22 6 q14 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 18 _ 31 rfl rfl) (Tropic.Step.cost_lb q8 q14)
                                                   (Tropic.Step.cmp_z _ _ _ _ q63) (Tropic.Mag.twoMark q8 q43)
                                                 have q66 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q62 2) _ (Tropic.Mag.times _ _ _ _ q65 2)
                                                 have q67 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q43 _ q59) _ q66
                                                 have q74 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q22 8 q5 31 rfl rfl) _ _ (Tropic.spot_intro q8 q22 9 (Slot.t s) 31 rfl rfl) _ _ (Tropic.spot_intro q8 q22 7 (Slot.t t) 31 rfl rfl)
                                                   (Tropic.Op.subRow q8 (Slot.t t) (Slot.t s))
                                                 have q75 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q22 10 q16 31 rfl rfl) _ _ (Tropic.spot_intro q8 q22 6 q14 31 rfl rfl) _ _ (Tropic.spot_intro q8 q22 9 (Slot.t s) 31 rfl rfl)
                                                   (Tropic.Op.subRow q8 (Slot.t s) q14)
                                                 have q76 := Tropic.Lin.rzPlus _ _ _ q75 _ (@Tropic.Lin.rzNeg q8 q22 _ (@Tropic.Lin.radd q8 q22 q15 _ (Tropic.spot_intro q8 q22 5 q15 31 rfl rfl) q14 _
                                                   (Tropic.spot_intro q8 q22 6 q14 31 rfl rfl) _ _ (Tropic.spot_intro q8 q22 7 (Slot.t t) 31 rfl rfl) (@Tropic.Op.subRow q8 _ q14)))
                                                 have q77 := Tropic.Lin.ofZero _ _ false q5 _ (Tropic.Lin.rzPlus _ _ _ q74 _ q76)
                                                 have q86 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q43 _ q59) _ (Tropic.Mag.times _ _ _ _ q62 2)
                                                 have q93 := fun (q91 : ¬Tropic.Good q8 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q8 true true (Slot.t s)) (Tropic.Op.ltNot q8 q54 (Slot.t s)) (Slot.t_pos s)
                                                   (Tropic.Step.sign_cover _ _ q91)
                                                 have q94 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q8 q22 9 (Slot.t s) 31 rfl rfl) (Classical.byContradiction q93)
                                                 have q107 := Tropic.spot_intro q8 q22 11 (Tropic.Op.sub q8 q17 q14) 31 rfl rfl
                                                 have q108 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q17 q14)) (Tropic.Op.leSub q8 q17 q14) (@And.left _ _ (@And.right _ _ ht))
                                                 have q113 := fun (q111 : Tropic.Good q8 true true q17) => @Iff.mp (0 < q10) (¬Tropic.Good q8 true true q10) (Tropic.Op.ltNot q8 q54 q10) (HB.a_pos (Slot.I t)) (@Iff.mp _ _
                                                   (Tropic.Step.inv_good q8 q10 q17 rfl true true) q111)
                                                 have q115 := fun (q105 : ¬Tropic.Cmp q8 q64 q17 q14) => have q106 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q22 6 q14 31 rfl rfl) q105 :);
                                                   have q109 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) q106 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11)))
                                                   (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q107 q108) :); have q110 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q22 _ q17 _ (@Tropic.Lin.radd q8 q22 _ _
                                                   (@Tropic.spot_intro q8 q22 11 _ 31 rfl rfl) q14 _ (Tropic.spot_intro q8 q22 6 q14 31 rfl rfl) q17 _ (Tropic.spot_intro q8 q22 12 q17 31 rfl rfl) (@Tropic.Op.subRow q8 q17 q14))) _ q109 :);
                                                   (Tropic.Lin.finish q8 q22 true q17 true (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.spot_intro q8 q22 12 q17 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))))) q110 0 (@Tropic.checked q8 q22 _ 31 rfl rfl) q113 :)
                                                 have q118 := fun (q116 : Tropic.Good q8 false false q17) => @Iff.mp (0 < q10) (¬Tropic.Good q8 true true q10) (Tropic.Op.ltNot q8 q54 q10) (HB.a_pos (Slot.I t)) (@Iff.mp _ _
                                                   (Tropic.Step.inv_good q8 q10 q17 rfl true true) (@Tropic.Step.of_zero q8 q17 _ q116))
                                                 have q119 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 12 q17 31 rfl rfl) _ _ (Tropic.spot_intro q8 q22 6 q14 31 rfl rfl) (Classical.byContradiction q115) q118
                                                   (Tropic.Mag.twoMark q8 q43)
                                                 have q123 := @Iff.mp _ (¬Tropic.Cmp q8 q14 q19 q18) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                                 have q124 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q22 13 q18 31 rfl rfl)
                                                 have q125 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q22 20 _ 31 rfl rfl) (@Tropic.Mag.rightMark q8 q43 _ q19 (Tropic.Mag.leftMark _ _ _ _ q60))
                                                 have q126 := @Iff.mp _ (¬Tropic.Cmp q8 q42 q19 q18) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                                 have q127 := Tropic.Mag.weak _ _ _ q64 _ _ (Tropic.spot_intro q8 q22 19 q19 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 20 _ 31 rfl rfl) (Tropic.Step.cost_lb q8 q19)
                                                   (Tropic.Step.cmp_z _ _ _ _ q126) (Tropic.Mag.twoMark q8 q43)
                                                 have q128 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q43 _ q124) _ (Tropic.Mag.plus _ _ _ _ q125 _ q127)
                                                 have q129 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 13 q18 31 rfl rfl) _ _ (Tropic.spot_intro q8 q22 19 q19 31 rfl rfl) q123 q35 _ q128
                                                   (@Tropic.checked q8 q22 _ 31 rfl rfl)
                                                 have q130 := @Iff.mp _ (¬Tropic.Cmp q8 q19 q20 q18) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                                 have q131 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q22 22 _ 31 rfl rfl) (@Tropic.Mag.rightMark q8 q43 _ q20 q60)
                                                 have q132 := @Iff.mp _ (¬Tropic.Cmp q8 q42 q20 q18) (@Iff.refl _) (@And.left _ _ (@gaps_d q2))
                                                 have q133 := Tropic.Mag.weak _ _ _ q64 _ _ (Tropic.spot_intro q8 q22 21 q20 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 22 _ 31 rfl rfl) (Tropic.Step.cost_lb q8 q20)
                                                   (Tropic.Step.cmp_z _ _ _ _ q132) (Tropic.Mag.twoMark q8 q43)
                                                 have q134 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q43 _ q124) _ (Tropic.Mag.plus _ _ _ _ q131 _ q133)
                                                 have q135 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 13 q18 31 rfl rfl) _ _ (Tropic.spot_intro q8 q22 21 q20 31 rfl rfl) q130 q35 _ q134
                                                   (@Tropic.checked q8 q22 _ 31 rfl rfl)
                                                 have q137 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q8 q43 _ _ (@Tropic.Mag.leftMark q8 q43 _ q42 (@Tropic.Mag.rootMark q8 q43)))
                                                 have q138 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 q22 23 _ 31 rfl rfl) _ _ (Tropic.spot_intro q8 q22 13 q18 31 rfl rfl) (And.left q32) (Tropic.Step.cmp_z _ _ _ _ q33) q137
                                                 have q139 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 13 q18 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 23 _ 31 rfl rfl) q33 q35 _ q138 (@Tropic.checked q8 q22 _ 31 rfl rfl)
                                                 have q140 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q22 25 _ 31 rfl rfl) (@Tropic.Mag.rightMark q8 q43 _ _ (@Tropic.Mag.leftMark q8 q43 _ q42 (@Tropic.Mag.rootMark q8 q43)))
                                                 have q141 := @Iff.mp _ (¬Tropic.Cmp q8 q34 (Scale.v q3.h) q18) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q32))
                                                 have q142 := Tropic.Mag.weak _ _ _ q64 _ _ (@Tropic.spot_intro q8 q22 24 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 25 _ 31 rfl rfl) (@Tropic.Step.cost_lb q8 _)
                                                   (Tropic.Step.cmp_z _ _ _ _ q141) (Tropic.Mag.twoMark q8 q43)
                                                 have q143 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q43 _ q124) _ (Tropic.Mag.plus _ _ _ _ q140 _ q142)
                                                 have q144 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 13 q18 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 24 _ 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                   (@And.right _ _ q32))) q35 _ q143 (@Tropic.checked q8 q22 _ 31 rfl rfl)
                                                 have q146 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q22 27 _ 31 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q61)
                                                 have q147 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q3.h) q21 q18) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q32))
                                                 have q148 := Tropic.Mag.weak _ _ _ q64 _ _ (Tropic.spot_intro q8 q22 26 q21 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 27 _ 31 rfl rfl) (Tropic.Step.cost_lb q8 q21)
                                                   (Tropic.Step.cmp_z _ _ _ _ q147) (Tropic.Mag.twoMark q8 q43)
                                                 have q149 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q43 _ q124) _ (Tropic.Mag.plus _ _ _ _ q146 _ q148)
                                                 have q150 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 13 q18 31 rfl rfl) _ _ (Tropic.spot_intro q8 q22 26 q21 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                   (@And.right _ _ q32))) q35 _ q149 (@Tropic.checked q8 q22 _ 31 rfl rfl)
                                                 have q165 := fun (q163 : ¬Tropic.Good q8 true false q11) => Iff.mp (Tropic.Op.ltNot q8 q10 q9) (HB.lt (Slot.I t)) (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q9 q10)
                                                   (@Tropic.Step.sign_cover q8 q11 q163))
                                                 have q166 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q8 q22 0 q11 31 rfl rfl) (Classical.byContradiction q165)
                                                 have q167 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 0)) q166 2
                                                 have q193 := Tropic.Lin.ofZero _ _ true q10 _ (@Tropic.Lin.rzPlus q8 q22 _ q23 _ (@Tropic.Lin.rzPlus q8 q22 _ q27 _ (@Tropic.Lin.rzNeg q8 q22 _ q28)))
                                                 have q198 := fun (q195 : Tropic.Good q8 false false q11) => have q196 := (@Iff.mpr _ (Tropic.Good q8 true true q11) (Tropic.Op.leSub q8 q9 q10) (Tropic.Step.of_zero _ _ true q195) :);
                                                   (Iff.mp (Tropic.Op.ltNot q8 q10 q9) (HB.lt (Slot.I t)) q196 :)
                                                 have q203 := fun (q201 : ¬Tropic.Good q8 true false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q8 true true (Slot.t t)) (Tropic.Op.ltNot q8 q54 (Slot.t t)) (Slot.t_pos t)
                                                   (Tropic.Step.sign_cover _ _ q201)
                                                 have q204 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q8 q22 7 (Slot.t t) 31 rfl rfl) (Classical.byContradiction q203)
                                                 have q251 := @Iff.mp _ (Tropic.Good q8 true true q13) (Tropic.Op.leSub q8 q9 (2 * Slot.a t)) (b_le t)
                                                 have q252 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q8 q22 4 q13 31 rfl rfl) q251
                                                 have q256 := fun (q254 : Tropic.Good q8 true true q11) => Iff.mp (Tropic.Op.ltNot q8 q10 q9) (HB.lt (Slot.I t)) (@Iff.mpr _ _ (Tropic.Op.leSub q8 q9 q10) q254)
                                                 have q258 := fun (q1 : ¬Scale.Mod q4 q6) => have q40 := (fun (q38 : Tropic.Good q8 false false (q5 * HPrime.log p)) => have q39 := (Tropic.Step.prod_left q8 (q5 * HPrime.log p)
                                                   (Tropic.Op.inv q8 q9) q6 (Tropic.Op.divRow q8 (q5 * HPrime.log p) q9) q38 :); (Tropic.Step.cmp_z q8 q21 q6 q18 q1 q39 :) :); have q41 := (Tropic.Mag.ofMul _ _ _ _
                                                   (Tropic.spot_intro q8 q22 8 q5 31 rfl rfl) _ _ q36 _ _ q37 rfl q40 :); have q48 := (fun (q45 : Tropic.Good q8 false false q9) => have q47 := (Tropic.Step.prod_right _
                                                   (q5 * HPrime.log p) _ q6 (Tropic.Op.divRow q8 (q5 * HPrime.log p) q9) (Iff.mpr q46 q45) :); (Tropic.Step.cmp_z q8 q21 q6 q18 q1 q47 :) :); have q49 := (Tropic.Mag.ofInv _ _ _ _
                                                   (Tropic.spot_intro q8 q22 2 q9 31 rfl rfl) _ _ q44 rfl q48 :); have q50 := (Tropic.Mag.ofUnit _ _ q43 _ (Tropic.Mag.negUnit _ _ _ q49) :); have q51 := (Tropic.Mag.plus _ _ _ _ q50 _
                                                   (@Tropic.Mag.ofUnit q8 q22 q43 _ (@Tropic.Mag.ofMul q8 q22 _ _ q37 _ _ q44 q6 _ (Tropic.spot_intro q8 q22 14 q6 31 rfl rfl) (Tropic.Op.divRow q8 (q5 * HPrime.log p) q9)
                                                   (@Tropic.Step.cmp_z q8 q21 q6 q18 q1))) :); have q52 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q43 _ q41) _ q51 :); have q71 := (fun (q68 : Tropic.Good q8 false false
                                                   (HPrime.log p)) => have q69 := (Tropic.Step.prod_right q8 q5 (HPrime.log p) (q5 * HPrime.log p) rfl q68 :); have q70 := (Tropic.Step.prod_left q8 (q5 * HPrime.log p)
                                                   (Tropic.Op.inv q8 q9) q6 (Tropic.Op.divRow q8 (q5 * HPrime.log p) q9) q69 :); (Tropic.Step.cmp_z q8 q21 q6 q18 q1 q70 :) :); have q72 := (Tropic.Mag.weak _ _ _ _ _ _ q36 _ _
                                                   (Tropic.spot_intro q8 q22 13 q18 31 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) q71 (@Tropic.Mag.rightMark q8 q43 _ q42 (@Tropic.Mag.rootMark q8 q43)) :); have q82 := (fun
                                                   (q79 : Tropic.Good q8 false false q5) => have q80 := (Tropic.Step.prod_left q8 q5 (HPrime.log p) (q5 * HPrime.log p) rfl q79 :); have q81 := (Tropic.Step.prod_left q8 (q5 * HPrime.log p)
                                                   (Tropic.Op.inv q8 q9) q6 (Tropic.Op.divRow q8 (q5 * HPrime.log p) q9) q80 :); (Tropic.Step.cmp_z q8 q21 q6 q18 q1 q81 :) :); have q87 := (Tropic.Mag.plus _ _ _ _
                                                   (@Tropic.Mag.ofUnit q8 q22 q43 _ (@Tropic.Mag.ofMul q8 q22 _ _ q37 _ _ q44 q6 _ (Tropic.spot_intro q8 q22 14 q6 31 rfl rfl) (Tropic.Op.divRow q8 (q5 * HPrime.log p) q9)
                                                   (@Tropic.Step.cmp_z q8 q21 q6 q18 q1))) _ q86 :); have q88 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q22 q43 _ (Tropic.Mag.ofUnit _ _ q43 _ q41) _ q50) _ q87 :); have q185 := (fun
                                                   (q78 : Tropic.Cmp q8 q64 q5 q16) => have q83 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 8 q5 31 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q16 31 rfl rfl) q78 q82
                                                   (Tropic.Mag.twoMark q8 q43) :); have q100 := (fun (q98 : Tropic.Good q8 true false q16) => have q99 := (Tropic.Step.sign_zero _ _ q98 (@Iff.mp _ _ (@Tropic.Op.leSub q8 _ q14)
                                                   (@And.right _ _ (@And.right _ _ hs))) :); (Tropic.Step.cmp_link _ _ _ _ q78 q82 q99 :) :); have q102 := (fun (q90 : ¬Tropic.Promo q8 true q16 q14) =>
                                                   have q95 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q22 6 q14 31 rfl rfl) q90 :); have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 9)) q94
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) q95 :); have q97 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q22 _ q16 _ q75) _ q96 :);
                                                   (Tropic.Lin.finish q8 q22 true q16 false (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.spot_intro q8 q22 10 q16 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))) q97 0 (@Tropic.checked q8 q22 _ 31 rfl rfl) q100 :) :); have q103 := (Tropic.Step.promo_cmp _ _ _ _
                                                   (Classical.byContradiction q102) :); have q104 := (Tropic.Mag.weak _ _ _ q64 _ _ (Tropic.spot_intro q8 q22 10 q16 31 rfl rfl) _ _ (Tropic.spot_intro q8 q22 6 q14 31 rfl rfl) q103
                                                   (Tropic.Step.cmp_link _ _ _ _ q78 q82) (Tropic.Mag.twoMark q8 q43) :); have q152 := (fun (q85 : Tropic.Promo q8 true q10 q9) => have q89 := (Tropic.Mag.weak _ _ _ q64 _ _
                                                   (Tropic.spot_intro q8 q22 1 q10 31 rfl rfl) _ _ (Tropic.spot_intro q8 q22 2 q9 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q85) q58 (Tropic.Mag.twoMark q8 q43) :);
                                                   have q120 := (Tropic.Mag.plus _ _ _ _ q89 _ (Tropic.Mag.plus _ _ _ _ q104 _ q119) :); have q121 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q22 q43 _ (Tropic.Mag.times _ _ _ _ q65 2) _
                                                   (@Tropic.Mag.plus q8 q22 q43 _ q72 _ q83)) _ q120 :); have q122 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 13 q18 31 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 14 q6 31 rfl rfl) q1 q35 _ (Tropic.Mag.plus _ _ _ _ q88 _ q121) (@Tropic.checked q8 q22 _ 31 rfl rfl) :); have q136 := (Tropic.Mag.joinOut _ _ _ _
                                                   (Tropic.Mag.joinOut _ _ _ _ q122 q129) q135 :); have q145 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q136 q139) q144 :); have q151 := (Tropic.Mag.joinOut _ _ _ _
                                                   (Tropic.Mag.joinOut _ _ _ _ q145 q150) (@Tropic.Mag.forceOut q8 q22 q43 q42 q18 _ (Tropic.spot_intro q8 q22 13 q18 31 rfl rfl) q14 _ (Tropic.spot_intro q8 q22 6 q14 31 rfl rfl) q63 q35 _
                                                   (@Tropic.Mag.plus q8 q22 q43 _ (Tropic.Mag.ofUnit _ _ q43 _ q124) _ (@Tropic.Mag.plus q8 q22 q43 _ q62 _ q65)) (@Tropic.checked q8 q22 _ 31 rfl rfl)) :); (Tropic.Mag.finish _ _ q151 :) :);
                                                   have q153 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q22 2 q9 31 rfl rfl) q152 :); have q158 := (fun (q84 : ¬Tropic.Cmp q8 q64 q10 q13) =>
                                                   have q154 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q8 q22 4 q13 31 rfl rfl) q84 :); have q155 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 31 2))) q153 (Tropic.Pack.spot (Nat.pow 31 4)) q154 :); have q156 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q22 _ q10 _ (@Tropic.Lin.rzPlus q8 q22 _ q27 _
                                                   (@Tropic.Lin.rzNeg q8 q22 _ q28))) _ q155 :); (Tropic.Lin.finish q8 q22 true q10 true (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.spot_intro q8 q22 1 q10 31 rfl rfl) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 1)) 2))) (Tropic.Pack.swap
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))) (Tropic.Pack.plus
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.spot (Nat.pow 31 4)))) q156 1 (@Tropic.checked q8 q22 _ 31 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 q54 q10) (HB.a_pos
                                                   (Slot.I t))) :) :); have q159 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 1 q10 31 rfl rfl) _ _ (Tropic.spot_intro q8 q22 4 q13 31 rfl rfl)
                                                   (Classical.byContradiction q158) q58 (Tropic.Mag.twoMark q8 q43) :); have q160 := (Tropic.Mag.plus _ _ _ _ q72 _ (Tropic.Mag.plus _ _ _ _ q83 _ q159) :); have q173 := (fun
                                                   (q170 : Tropic.Good q8 true false q13) => have q171 := (Tropic.Step.sign_zero _ _ q170 (@Iff.mp _ _ (@Tropic.Op.leSub q8 q9 _) (@b_le t)) :); (Tropic.Step.cmp_link _ _ _ _
                                                   (Classical.byContradiction q158) q58 q171 :) :); have q175 := (fun (q161 : ¬Tropic.Promo q8 true q13 q9) => have q162 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 2 q9 31 rfl rfl) q161 :); have q168 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) q162 _ q167 :);
                                                   have q169 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q22 _ q13 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q29)) _ q168 :); (Tropic.Lin.finish q8 q22 true q13 false (Tropic.Pack.spot
                                                   (Nat.pow 31 4)) (Tropic.spot_intro q8 q22 4 q13 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                   (Tropic.Pack.spot (Nat.pow 31 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4))
                                                   (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.times
                                                   (Tropic.Pack.spot (Nat.pow 31 0)) 2))) q169 0 (@Tropic.checked q8 q22 _ 31 rfl rfl) q173 :) :); have q176 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q175) :);
                                                   have q177 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q158) q58 :); have q178 := (Tropic.Mag.weak _ _ _ q64 _ _ (Tropic.spot_intro q8 q22 4 q13 31 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 2 q9 31 rfl rfl) q176 q177 (Tropic.Mag.twoMark q8 q43) :); have q179 := (Tropic.Mag.plus _ _ _ _ q104 _ (Tropic.Mag.plus _ _ _ _ q119 _ q178) :);
                                                   have q180 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q52 _ q67) _ (Tropic.Mag.plus _ _ _ _ q160 _ q179) :); have q181 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 13 q18 31 rfl rfl) _ _ (Tropic.spot_intro q8 q22 14 q6 31 rfl rfl) q1 q35 _ q180 (@Tropic.checked q8 q22 _ 31 rfl rfl) :); have q182 := (Tropic.Mag.joinOut _ _ _ _
                                                   (Tropic.Mag.joinOut _ _ _ _ q181 q129) q135 :); have q183 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q182 q139) q144 :); have q184 := (Tropic.Mag.joinOut _ _ _ _
                                                   (Tropic.Mag.joinOut _ _ _ _ q183 q150) (@Tropic.Mag.forceOut q8 q22 q43 q42 q18 _ (Tropic.spot_intro q8 q22 13 q18 31 rfl rfl) q14 _ (Tropic.spot_intro q8 q22 6 q14 31 rfl rfl) q63 q35 _
                                                   (@Tropic.Mag.plus q8 q22 q43 _ (Tropic.Mag.ofUnit _ _ q43 _ q124) _ (@Tropic.Mag.plus q8 q22 q43 _ q62 _ q65)) (@Tropic.checked q8 q22 _ 31 rfl rfl)) :); (Tropic.Mag.finish _ _ q184 :) :);
                                                   have q186 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q22 10 q16 31 rfl rfl) q185 :); have q190 := (fun (q73 : ¬Tropic.Cmp q8 q64 q5 q15) =>
                                                   have q187 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 5 q15 31 rfl rfl) q73 :); have q188 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 31 10))) q186 (Tropic.Pack.spot (Nat.pow 31 5)) q187 :); (Tropic.Lin.finish q8 q22 false q5 false (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.spot_intro q8 q22 8 q5 31 rfl rfl)
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 31 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 31 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 31 7))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.spot (Nat.pow 31 5)))) (Tropic.Lin.plus _ _ _ _ _ q77 _ q188) 0
                                                   (@Tropic.checked q8 q22 _ 31 rfl rfl) q82 :) :); have q191 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 8 q5 31 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5 q15 31 rfl rfl)
                                                   (Classical.byContradiction q190) q82 (Tropic.Mag.twoMark q8 q43) :); have q211 := (fun (q208 : Tropic.Good q8 true false q15) => have q209 := (Tropic.Step.sign_zero _ _ q208 (@Iff.mp _ _
                                                   (@Tropic.Op.leSub q8 _ q14) (@And.right _ _ (@And.right _ _ ht))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q190) q82 q209 :) :); have q213 := (fun
                                                   (q200 : ¬Tropic.Promo q8 true q15 q14) => have q205 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q22 6 q14 31 rfl rfl) q200 :); have q206 := (Tropic.Lin.plus _ _ _ _
                                                   (Tropic.Pack.spot (Nat.pow 31 7)) q204 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) q205 :); have q207 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q22 _ q15 _
                                                   (@Tropic.Lin.radd q8 q22 q15 _ (Tropic.spot_intro q8 q22 5 q15 31 rfl rfl) q14 _ (Tropic.spot_intro q8 q22 6 q14 31 rfl rfl) _ _ (Tropic.spot_intro q8 q22 7 (Slot.t t) 31 rfl rfl)
                                                   (@Tropic.Op.subRow q8 _ q14))) _ q206 :); (Tropic.Lin.finish q8 q22 true q15 false (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.spot_intro q8 q22 5 q15 31 rfl rfl) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7)))) (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))) q207 0 (@Tropic.checked q8 q22 _ 31 rfl rfl) q211 :) :); have q214 := (Tropic.Step.promo_cmp _ _ _ _
                                                   (Classical.byContradiction q213) :); have q215 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q190) q82 :); have q216 := (Tropic.Mag.weak _ _ _ q64 _ _
                                                   (Tropic.spot_intro q8 q22 5 q15 31 rfl rfl) _ _ (Tropic.spot_intro q8 q22 6 q14 31 rfl rfl) q214 q215 (Tropic.Mag.twoMark q8 q43) :); have q249 := (fun
                                                   (q31 : Tropic.Promo q8 true q11 q9) => have q199 := (Tropic.Mag.weak _ _ _ q64 _ _ (Tropic.spot_intro q8 q22 0 q11 31 rfl rfl) _ _ (Tropic.spot_intro q8 q22 2 q9 31 rfl rfl)
                                                   (Tropic.Step.promo_cmp _ _ _ _ q31) q198 (Tropic.Mag.twoMark q8 q43) :); have q225 := (fun (q194 : Tropic.Cmp q8 q64 q10 q11) => have q217 := (Tropic.Mag.weak _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 1 q10 31 rfl rfl) _ _ (Tropic.spot_intro q8 q22 0 q11 31 rfl rfl) q194 q58 (Tropic.Mag.twoMark q8 q43) :); have q218 := (Tropic.Mag.plus _ _ _ _ q199 _
                                                   (Tropic.Mag.plus _ _ _ _ q216 _ q217) :); have q219 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q22 q43 _ q72 _ (@Tropic.Mag.plus q8 q22 q43 _ q191 _ q119)) _ q218 :);
                                                   have q220 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q52 _ q67) _ q219 :); have q221 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 13 q18 31 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 14 q6 31 rfl rfl) q1 q35 _ q220 (@Tropic.checked q8 q22 _ 31 rfl rfl) :); have q222 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q221 q129) q135 :);
                                                   have q223 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q222 q139) q144 :); have q224 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q223 q150)
                                                   (@Tropic.Mag.forceOut q8 q22 q43 q42 q18 _ (Tropic.spot_intro q8 q22 13 q18 31 rfl rfl) q14 _ (Tropic.spot_intro q8 q22 6 q14 31 rfl rfl) q63 q35 _ (@Tropic.Mag.plus q8 q22 q43 _
                                                   (Tropic.Mag.ofUnit _ _ q43 _ q124) _ (@Tropic.Mag.plus q8 q22 q43 _ q62 _ q65)) (@Tropic.checked q8 q22 _ 31 rfl rfl)) :); (Tropic.Mag.finish _ _ q224 :) :);
                                                   have q226 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q22 0 q11 31 rfl rfl) q225 :); have q230 := (fun (q192 : ¬Tropic.Cmp q8 q64 q10 q13) =>
                                                   have q227 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q8 q22 4 q13 31 rfl rfl) q192 :); have q228 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 31 0))) q226 (Tropic.Pack.spot (Nat.pow 31 4)) q227 :); (Tropic.Lin.finish q8 q22 true q10 true (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.spot_intro q8 q22 1 q10 31 rfl rfl)
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 1)) 2)))
                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))))
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.spot (Nat.pow 31 4)))) (Tropic.Lin.plus _ _ _ _ _ q193 _ q228) 0 (@Tropic.checked q8 q22 _ 31 rfl rfl)
                                                   (@Iff.mp _ _ (Tropic.Op.ltNot q8 q54 q10) (HB.a_pos (Slot.I t))) :) :); have q231 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 1 q10 31 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 4 q13 31 rfl rfl) (Classical.byContradiction q230) q58 (Tropic.Mag.twoMark q8 q43) :); have q232 := (Tropic.Mag.plus _ _ _ _ q72 _
                                                   (Tropic.Mag.plus _ _ _ _ q191 _ q231) :); have q237 := (fun (q234 : Tropic.Good q8 true false q13) => have q235 := (Tropic.Step.sign_zero _ _ q234 (@Iff.mp _ _ (@Tropic.Op.leSub q8 q9 _)
                                                   (@b_le t)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q230) q58 q235 :) :); have q239 := (fun (q233 : ¬Tropic.Promo q8 true q13 q9) =>
                                                   Tropic.Lin.finish q8 q22 true q13 false (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.spot_intro q8 q22 4 q13 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) 2)
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 1)) 2))))
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))) (Tropic.Pack.plus
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 0)) 2))) (@Tropic.Lin.plus q8 q22 _ q13 _ (@Tropic.Lin.ofZero q8 q22 _ q13 _
                                                   (Tropic.Lin.rzPlus _ _ _ q24 _ q29)) _ (@Tropic.Lin.plus q8 q22 _ q13 _ (@Tropic.Lin.ofNotPromo q8 q22 q13 _ q9 _ (Tropic.spot_intro q8 q22 2 q9 31 rfl rfl) q233) _ q167)) 0
                                                   (@Tropic.checked q8 q22 _ 31 rfl rfl) q237 :); have q240 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q239) :); have q241 := (Tropic.Step.cmp_link _ _ _ _
                                                   (Classical.byContradiction q230) q58 :); have q242 := (Tropic.Mag.weak _ _ _ q64 _ _ (Tropic.spot_intro q8 q22 4 q13 31 rfl rfl) _ _ (Tropic.spot_intro q8 q22 2 q9 31 rfl rfl) q240 q241
                                                   (Tropic.Mag.twoMark q8 q43) :); have q243 := (Tropic.Mag.plus _ _ _ _ q119 _ (Tropic.Mag.plus _ _ _ _ q242 _ q216) :); have q244 := (Tropic.Mag.plus _ _ _ _
                                                   (Tropic.Mag.plus _ _ _ _ q52 _ q67) _ (Tropic.Mag.plus _ _ _ _ q232 _ q243) :); have q245 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 13 q18 31 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 14 q6 31 rfl rfl) q1 q35 _ q244 (@Tropic.checked q8 q22 _ 31 rfl rfl) :); have q246 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q245 q129) q135 :);
                                                   have q247 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q246 q139) q144 :); have q248 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q247 q150)
                                                   (@Tropic.Mag.forceOut q8 q22 q43 q42 q18 _ (Tropic.spot_intro q8 q22 13 q18 31 rfl rfl) q14 _ (Tropic.spot_intro q8 q22 6 q14 31 rfl rfl) q63 q35 _ (@Tropic.Mag.plus q8 q22 q43 _
                                                   (Tropic.Mag.ofUnit _ _ q43 _ q124) _ (@Tropic.Mag.plus q8 q22 q43 _ q62 _ q65)) (@Tropic.checked q8 q22 _ 31 rfl rfl)) :); (Tropic.Mag.finish _ _ q248 :) :);
                                                   have q250 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q22 2 q9 31 rfl rfl) q249 :); have q253 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 31 2))) q250 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))) q252 :);
                                                   (Tropic.Lin.finish q8 q22 true q11 true (Tropic.Pack.spot (Nat.pow 31 0)) (@Tropic.spot_intro _ _ 0 _ 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) 2) (Tropic.Pack.plus
                                                      (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 1)) 2)))) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q253) 1 (@Tropic.checked q8 q22 _ 31 rfl rfl) q256 :)
                                                 exact Classical.byContradiction q258)) pos
    (x := z.ask p t - z.ask p s) (by
      rw [div_mul_cancel₀ _ t.b_pos.ne',sub_mul]
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 _
       let q2 := z.toParams
       let q3 := q2.toSettings
       let q4 := Scale.v q3.G
       let q5 := Slot.t t * HPrime.log p - Slot.t s * HPrime.log p
       let q6 := ask q2 p t
       let q7 := ask q2 p s
       let q8 := q6 - q7
       have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q11 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q10 }
       let q12 := Tropic.Step.two q11
       let q13 := q5 - q8
       let q14 := max q13 0
       let q15 := Tropic.Step.one q11
       let q16 := Tropic.Op.sub q11 q14 q13
       let q17 : (Tropic.Basis q11) := { base := 23, env := Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q7 - Slot.t s * HPrime.log p) (Tropic.fork q11 1 (fun h => q15) fun h => q14)) (Tropic.fork q11 4
                                           (Tropic.fork q11 3 (fun h => q5) fun h => Slot.t s * HPrime.log p) (Tropic.fork q11 5 (fun h => Slot.t t * HPrime.log p) fun h => q8))) (Tropic.fork q11 9 (Tropic.fork q11 7 (fun h => q7)
         (Tropic.fork q11 8 (fun h => q6) fun h => q13)) (Tropic.fork q11 11 (Tropic.fork q11 10 (fun h => q16) fun h => q6 - Slot.t t * HPrime.log p) (Tropic.fork q11 12 (fun h => Tropic.Op.sub q11 q14 (Tropic.Step.zero q11)) fun h =>
         Tropic.Step.zero q11))) }
       have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q17 6 q8 23 rfl rfl) _ _ (Tropic.spot_intro q11 q17 7 q7 23 rfl rfl) _ _ (Tropic.spot_intro q11 q17 8 q6 23 rfl rfl) (Tropic.Op.subRow q11 q6 q7)
       have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q17 9 q13 23 rfl rfl) _ _ (Tropic.spot_intro q11 q17 6 q8 23 rfl rfl) _ _ (Tropic.spot_intro q11 q17 3 q5 23 rfl rfl) (Tropic.Op.subRow q11 q5 q8)
       have q20 := Tropic.Lin.rzPlus _ _ _ q18 _ (Tropic.Lin.rzNeg _ _ _ q19)
       have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 _ _ (@Tropic.Lin.radd q11 _ q5 _ (@Tropic.spot_intro q11 _ 3 q5 23 rfl rfl) _ _ (@Tropic.spot_intro q11 _ 4 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q11 _ 5 _ 23 rfl rfl)
         (@Tropic.Op.subRow q11 _ _))) _ q20
       have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q17 10 q16 23 rfl rfl) _ _ (Tropic.spot_intro q11 q17 9 q13 23 rfl rfl) _ _ (Tropic.spot_intro q11 q17 2 q14 23 rfl rfl) (Tropic.Op.subRow q11 q14 q13)
       have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q11 q17 _ _ (@Tropic.spot_intro q11 q17 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q11 q17 4 _ 23 rfl rfl) q7 _ (Tropic.spot_intro q11 q17 7 q7 23 rfl rfl)
         (@Tropic.Op.subRow q11 q7 _)) _ (@Tropic.Lin.rzNeg q11 q17 _ (@Tropic.Lin.radd q11 q17 _ _ (@Tropic.spot_intro q11 q17 11 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q11 q17 5 _ 23 rfl rfl) q6 _
         (Tropic.spot_intro q11 q17 8 q6 23 rfl rfl) (@Tropic.Op.subRow q11 q6 _)))
       have q24 := Tropic.Lin.rzPlus _ _ _ q21 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q23)
       have q28 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
       have q29 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v (d q2)) q3.bar q15) (@Iff.refl _) (@And.right _ _ (@gaps_d q2))
       have q30 := Tropic.Step.cmp_link q11 (Scale.v q3.r) q3.bar q15 (And.left q28) (Tropic.Step.cmp_z _ _ _ _ q29)
       have q33 := Tropic.spot_intro q11 q17 13 (Tropic.Step.zero q11) 23 rfl rfl
       have q53 := Tropic.spot_intro q11 q17 0 (q7 - Slot.t s * HPrime.log p) 23 rfl rfl
       have q54 := @Iff.mp _ (¬Tropic.Cmp q11 q4 q15 (q7 - Slot.t s * HPrime.log p)) (@Iff.refl _) (ask_approx _ hp s)
       have q57 := Tropic.checked q11 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) 23 rfl rfl
       have q59 := fun (q1 : ¬AlmostLE q4 q5 q8) => have q27 := (fun (q26 : ¬Tropic.Cmp q11 q4 q15 q14) => q1 (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27) q30 :);
         have q39 := (fun (q32 : ¬Tropic.Good q11 false false q16) => have q34 := (Tropic.Op.maxComp q11 q13 (Tropic.Step.zero q11) q32 :); have q35 := (Tropic.Lin.ofGood _ _ false q14 true _ _
         (@Tropic.spot_intro q11 q17 12 _ 23 rfl rfl) q34 :); have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Lin.ofGood _ _ false q14 true _ _ q33 rfl) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 23 12))) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q17 _ q14 _ (@Tropic.Lin.radd q11 q17 _ _ (@Tropic.spot_intro q11 q17 12 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q11 q17 13 _ 23 rfl rfl) q14 _
         (Tropic.spot_intro q11 q17 2 q14 23 rfl rfl) (@Tropic.Op.subRow q11 q14 _))) _ q36 :); (Tropic.Lin.finish q11 q17 false q14 true (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q11 q17 2 q14 23 rfl rfl) (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 23 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))))) q37 0 (@Tropic.checked q11 q17 _ 23 rfl rfl) q31 :) :); have q41 := (fun (q25 : Tropic.Cmp q11 q12 q14 q16) => Tropic.Step.cmp_link _ _ _ _ q25 q31
         (Classical.byContradiction q39) :); have q42 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q11 q17 10 q16 23 rfl rfl) q41 :); have q43 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q14 _ q24)
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q42 :); have q46 := (fun (q44 : Tropic.Cmp q11 q12 q14 (q6 - Slot.t t * HPrime.log p)) => have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (@Tropic.spot_intro q11 q17 11 _ 23 rfl rfl) _ _ (Tropic.spot_intro q11 q17 1 q15 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@ask_approx q2 p hp t)) (@Tropic.Step.cmp_link q11 q12 q14 _ q44 q31) _ (@Tropic.Mag.plus q11 q17 q4 _
         (@Tropic.Mag.weak q11 q17 q4 q4 q15 _ (Tropic.spot_intro q11 q17 1 q15 23 rfl rfl) q14 _ (Tropic.spot_intro q11 q17 2 q14 23 rfl rfl) (Classical.byContradiction q27) q30 (@Tropic.Mag.rootMark q11 q4)) _
         (@Tropic.Mag.weak q11 q17 q4 q12 q14 _ (Tropic.spot_intro q11 q17 2 q14 23 rfl rfl) _ _ (@Tropic.spot_intro q11 q17 11 _ 23 rfl rfl) q44 q31 (@Tropic.Mag.twoMark q11 q4))) (@Tropic.checked q11 q17 _ 23 rfl rfl) :);
         (Tropic.Mag.finish _ _ q45 :) :); have q47 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q11 q17 11 _ 23 rfl rfl) q46 :); have q51 := (fun (q9 : ¬Tropic.Cmp q11 q12 q14 (q7 - Slot.t s * HPrime.log p)) =>
         have q48 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (@Tropic.spot_intro q11 q17 0 _ 23 rfl rfl) q9 :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q48 (Tropic.Pack.spot
         (Nat.pow 23 11)) q47 :); (Tropic.Lin.finish q11 q17 false q14 true (Tropic.Pack.spot (Nat.pow 23 2)) (@Tropic.spot_intro q11 _ 2 q14 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot
         (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.swap
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))
         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.spot (Nat.pow 23 11)))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q49) 0 (@Tropic.checked q11 q17 _ 23 rfl rfl) q31 :) :);
         have q52 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q51) q31 :); have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q17 1 q15 23 rfl rfl) _ _ (Tropic.spot_intro q11 q17 2 q14 23 rfl rfl)
         (Classical.byContradiction q27) q30 (Tropic.Mag.rootMark q11 q4) :); have q56 := (Tropic.Mag.plus _ _ _ _ q55 _ (@Tropic.Mag.weak q11 q17 q4 q12 q14 _ (Tropic.spot_intro q11 q17 2 q14 23 rfl rfl) _ _ q53
         (Classical.byContradiction q51) q31 (@Tropic.Mag.twoMark q11 q4)) :); have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _ q53 _ _ (Tropic.spot_intro q11 q17 1 q15 23 rfl rfl) q54 q52 _ q56 q57 :); (Tropic.Mag.finish _ _ q58 :)
       exact Classical.byContradiction q59))
  exact h.marks_Lo.le (z.marks_hull_roll hp hs z.valid_canon u)
    (Wind.mono _ ((h.slit_u r).trans le_sup_right))

lemma ker_Lo_layer {w : Slot} (l : w ≤ s) (e : w.I = s.I) :
    (z.sightLo s t p).ker ⊓ (z.clipHull s w p .canon).ker ≤
      (z.hull s p .canon).obj.rollIm (z.G.res ((t.t - (s.t-w.t))*p.log/t.b)) := by
  have hs := h.low; have ht := h.high; have hp := h.has; have hw := hs.mono l
  rcases le_or_gt (z.G.res ((t.t - (s.t-w.t))*p.log/t.b)) 0 with neg|pos
  · rw [rollIm_nonpos' _ neg]; exact le_top
  obtain ⟨d,u,r⟩ := z.pulse_low (p := p) ht (by (set_option backward.isDefEq.respectTransparency false in
                                                 rename_i qi1 _
                                                 let q2 := z.toParams
                                                 let q3 := q2.toSettings
                                                 let q4 := q3.G
                                                 let q5 := Slot.t t - (Slot.t s - Slot.t w)
                                                 let q6 := q5 * HPrime.log p
                                                 let q7 := q6 / Slot.b t
                                                 have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let q10 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                                                 let q11 := Tropic.Step.two q10
                                                 let q12 := HB.a (Slot.I t)
                                                 let q13 := HB.b (Slot.I t)
                                                 have q14 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                 let q15 := Scale.v (d q2)
                                                 let q16 := Tropic.Step.one q10
                                                 have q17 := @Iff.mp _ (¬Tropic.Cmp q10 q15 q3.bar q16) (@Iff.refl _) (@And.right _ _ (@gaps_d q2))
                                                 let q18 := Scale.v q3.r
                                                 have q19 := Tropic.Step.cmp_link q10 q18 q3.bar q16 (And.left q14) (Tropic.Step.cmp_z _ _ _ _ q17)
                                                 let q22 := Scale.v q4
                                                 have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                 let q25 := Tropic.Op.sub q10 q13 (2 * Slot.a t)
                                                 let q26 := (Slot.a t)⁻¹
                                                 let q27 := slotCap q2
                                                 let q28 := floorWide q2
                                                 let q29 := Tropic.Op.sub q10 (Slot.t s) q27
                                                 let q30 := Tropic.Op.sub q10 (Slot.t t) q27
                                                 let q31 := Tropic.Op.sub q10 (Slot.t w) q27
                                                 let q32 : (Tropic.Basis q10) := { base := 29, env := Tropic.fork q10 14 (Tropic.fork q10 6 (Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q13) (Tropic.fork q10 1 (fun h => q12) fun h =>
                                                                                     q25)) (Tropic.fork q10 4 (Tropic.fork q10 3 (fun h => Tropic.Op.sub q10 q26 q27) fun h => q27) (Tropic.fork q10 5 (fun h => q26) fun h => q16)))
                                                                                     (Tropic.fork q10 10 (Tropic.fork q10 8 (Tropic.fork q10 7 (fun h => q7) fun h => q5) (Tropic.fork q10 9 (fun h => HPrime.log p) fun h => q6))
                                                                                     (Tropic.fork q10 12 (Tropic.fork q10 11 (fun h => Tropic.Op.inv q10 q13) fun h => Tropic.Step.cost q10 q27) (Tropic.fork q10 13 (fun h => q28) fun h =>
                                                                                     Tropic.Step.cost q10 q28)))) (Tropic.fork q10 22 (Tropic.fork q10 18 (Tropic.fork q10 16 (Tropic.fork q10 15 (fun h => q15) fun h =>
                                                   Tropic.Step.cost q10 q15) (Tropic.fork q10 17 (fun h => q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q10 20 (Tropic.fork q10 19 (fun h => Tropic.Step.cost q10 (Scale.v q3.h)) fun h => q22)
                                                   (Tropic.fork q10 21 (fun h => Tropic.Step.cost q10 q22) fun h => q29))) (Tropic.fork q10 26 (Tropic.fork q10 24 (Tropic.fork q10 23 (fun h => Slot.t s) fun h => q30) (Tropic.fork q10 25
                                                   (fun h => Slot.t t) fun h => Slot.t s - Slot.t w)) (Tropic.fork q10 28 (Tropic.fork q10 27 (fun h => Slot.t w) fun h => q31) (Tropic.fork q10 29 (fun h => 2 * Slot.a t) fun h =>
                                                   Tropic.Op.sub q10 q13 q12)))) }
                                                 have q33 := Tropic.spot_intro q10 q32 9 (HPrime.log p) 29 rfl rfl
                                                 let q35 := Scale.v q3.u
                                                 let q36 := Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 q22 q27) q28) q15) q18) (Scale.v q3.h)) q35
                                                 have q37 := Tropic.spot_intro q10 q32 11 (Tropic.Op.inv q10 q13) 29 rfl rfl
                                                 have q39 := Tropic.Step.inv_good q10 q13 (Tropic.Op.inv q10 q13) rfl false false
                                                 let q46 := Tropic.Step.zero q10
                                                 have q50 := fun (q45 : Tropic.Good q10 false false q12) => have q47 := (Iff.mpr (Tropic.Step.inv_good q10 q12 q26 rfl false false) q45 :); have q48 := (Iff.mp
                                                   (Tropic.Step.inv_good q10 q12 q26 rfl true true) (Tropic.Step.of_zero q10 q26 true q47) :);
                                                   (@Iff.mp (0 < q12) (¬Tropic.Good q10 true true q12) (Tropic.Op.ltNot q10 q46 q12) (HB.a_pos (Slot.I t)) q48 :)
                                                 have q51 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q10 q32 1 q12 29 rfl rfl) _ _ (Tropic.spot_intro q10 q32 5 q26 29 rfl rfl) rfl q50
                                                 have q52 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q10 q36 _ _ (@Tropic.Mag.leftMark q10 q36 _ q35 (@Tropic.Mag.rootMark q10 q36)))
                                                 have q53 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q52)
                                                 have q54 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q32 12 _ 29 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q53)
                                                 have q55 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q36 _ q51) _ (Tropic.Mag.times _ _ _ _ q54 2)
                                                 have q57 := @Iff.mp _ (¬Tropic.Cmp q10 q35 q27 q16) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                                 have q58 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q10 q32 4 q27 29 rfl rfl) _ _ (@Tropic.spot_intro q10 q32 12 _ 29 rfl rfl) (Tropic.Step.cost_lb q10 q27)
                                                   (Tropic.Step.cmp_z _ _ _ _ q57) (Tropic.Mag.twoMark q10 q36)
                                                 have q65 := Tropic.spot_intro q10 q32 26 (Slot.t s - Slot.t w) 29 rfl rfl
                                                 have q66 := Tropic.spot_intro q10 q32 27 (Slot.t w) 29 rfl rfl
                                                 have q67 := Tropic.spot_intro q10 q32 23 (Slot.t s) 29 rfl rfl
                                                 have q68 := Tropic.Lin.radd _ _ _ _ q65 _ _ q66 _ _ q67 (Tropic.Op.subRow q10 (Slot.t s) (Slot.t w))
                                                 have q69 := Tropic.Lin.rzPlus _ _ _ q68 _ (@Tropic.Lin.rzNeg q10 q32 _ (@Tropic.Lin.radd q10 q32 q5 _ (Tropic.spot_intro q10 q32 8 q5 29 rfl rfl) _ _ q65 _ _
                                                   (@Tropic.spot_intro q10 q32 25 _ 29 rfl rfl) (@Tropic.Op.subRow q10 _ _)))
                                                 have q70 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q32 _ (@Tropic.Lin.radd q10 q32 q29 _ (@Tropic.spot_intro q10 q32 22 q29 29 rfl rfl) q27 _
                                                   (Tropic.spot_intro q10 q32 4 q27 29 rfl rfl) _ _ q67 (@Tropic.Op.subRow q10 _ q27))) _ (@Tropic.Lin.rzPlus q10 q32 _ (@Tropic.Lin.radd q10 q32 q30 _
                                                   (@Tropic.spot_intro q10 q32 24 q30 29 rfl rfl) q27 _ (Tropic.spot_intro q10 q32 4 q27 29 rfl rfl) _ _ (@Tropic.spot_intro q10 q32 25 _ 29 rfl rfl) (@Tropic.Op.subRow q10 _ q27)) _
                                                   (@Tropic.Lin.radd q10 q32 q31 _ (Tropic.spot_intro q10 q32 28 q31 29 rfl rfl) q27 _ (Tropic.spot_intro q10 q32 4 q27 29 rfl rfl) _ _ q66 (@Tropic.Op.subRow q10 _ q27)))
                                                 have q71 := Tropic.Lin.ofZero _ _ false q5 _ (Tropic.Lin.rzPlus _ _ _ q69 _ q70)
                                                 have q76 := Tropic.spot_intro q10 q32 3 (Tropic.Op.sub q10 q26 q27) 29 rfl rfl
                                                 have q77 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 q26 q27)) (Tropic.Op.leSub q10 q26 q27) (@And.left _ _ (@And.right _ _ ht))
                                                 have q82 := fun (q80 : Tropic.Good q10 true true q26) => @Iff.mp (0 < q12) (¬Tropic.Good q10 true true q12) (Tropic.Op.ltNot q10 q46 q12) (HB.a_pos (Slot.I t)) (@Iff.mp _ _
                                                   (Tropic.Step.inv_good q10 q12 q26 rfl true true) q80)
                                                 have q84 := fun (q74 : ¬Tropic.Cmp q10 q11 q26 q27) => have q75 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q32 4 q27 29 rfl rfl) q74 :);
                                                   have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) q75 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))
                                                   (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q76 q77) :); have q79 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q32 _ q26 _ (@Tropic.Lin.radd q10 q32 _ _
                                                   (@Tropic.spot_intro q10 q32 3 _ 29 rfl rfl) q27 _ (Tropic.spot_intro q10 q32 4 q27 29 rfl rfl) q26 _ (Tropic.spot_intro q10 q32 5 q26 29 rfl rfl) (@Tropic.Op.subRow q10 q26 q27))) _ q78 :);
                                                   (Tropic.Lin.finish q10 q32 true q26 true (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.spot_intro q10 q32 5 q26 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))))) q79 0 (@Tropic.checked q10 q32 _ 29 rfl rfl) q82 :)
                                                 have q87 := fun (q85 : Tropic.Good q10 false false q26) => @Iff.mp (0 < q12) (¬Tropic.Good q10 true true q12) (Tropic.Op.ltNot q10 q46 q12) (HB.a_pos (Slot.I t)) (@Iff.mp _ _
                                                   (Tropic.Step.inv_good q10 q12 q26 rfl true true) (@Tropic.Step.of_zero q10 q26 _ q85))
                                                 have q88 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q32 5 q26 29 rfl rfl) _ _ (Tropic.spot_intro q10 q32 4 q27 29 rfl rfl) (Classical.byContradiction q84) q87
                                                   (Tropic.Mag.twoMark q10 q36)
                                                 have q98 := @Iff.mp _ (¬Tropic.Cmp q10 q27 q28 q16) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                                 have q99 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q10 q32 6 q16 29 rfl rfl)
                                                 have q100 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q32 14 _ 29 rfl rfl) (@Tropic.Mag.rightMark q10 q36 _ q28 (Tropic.Mag.leftMark _ _ _ _ q52))
                                                 have q101 := @Iff.mp _ (¬Tropic.Cmp q10 q35 q28 q16) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                                 have q102 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q10 q32 13 q28 29 rfl rfl) _ _ (@Tropic.spot_intro q10 q32 14 _ 29 rfl rfl) (Tropic.Step.cost_lb q10 q28)
                                                   (Tropic.Step.cmp_z _ _ _ _ q101) (Tropic.Mag.twoMark q10 q36)
                                                 have q103 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q36 _ q99) _ (Tropic.Mag.plus _ _ _ _ q100 _ q102)
                                                 have q104 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 6 q16 29 rfl rfl) _ _ (Tropic.spot_intro q10 q32 13 q28 29 rfl rfl) q98 q19 _ q103
                                                   (@Tropic.checked q10 q32 _ 29 rfl rfl)
                                                 have q105 := @Iff.mp _ (¬Tropic.Cmp q10 q28 q15 q16) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                                 have q106 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q32 16 _ 29 rfl rfl) (@Tropic.Mag.rightMark q10 q36 _ q15 q52)
                                                 have q107 := @Iff.mp _ (¬Tropic.Cmp q10 q35 q15 q16) (@Iff.refl _) (@And.left _ _ (@gaps_d q2))
                                                 have q108 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q10 q32 15 q15 29 rfl rfl) _ _ (@Tropic.spot_intro q10 q32 16 _ 29 rfl rfl) (Tropic.Step.cost_lb q10 q15)
                                                   (Tropic.Step.cmp_z _ _ _ _ q107) (Tropic.Mag.twoMark q10 q36)
                                                 have q109 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q36 _ q99) _ (Tropic.Mag.plus _ _ _ _ q106 _ q108)
                                                 have q110 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 6 q16 29 rfl rfl) _ _ (Tropic.spot_intro q10 q32 15 q15 29 rfl rfl) q105 q19 _ q109
                                                   (@Tropic.checked q10 q32 _ 29 rfl rfl)
                                                 have q112 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q10 q36 _ _ (@Tropic.Mag.leftMark q10 q36 _ q35 (@Tropic.Mag.rootMark q10 q36)))
                                                 have q113 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q10 q32 17 _ 29 rfl rfl) _ _ (Tropic.spot_intro q10 q32 6 q16 29 rfl rfl) (And.left q14) (Tropic.Step.cmp_z _ _ _ _ q17) q112
                                                 have q114 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 6 q16 29 rfl rfl) _ _ (@Tropic.spot_intro q10 q32 17 _ 29 rfl rfl) q17 q19 _ q113
                                                   (@Tropic.checked q10 q32 _ 29 rfl rfl)
                                                 have q115 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q32 19 _ 29 rfl rfl) (@Tropic.Mag.rightMark q10 q36 _ _ (@Tropic.Mag.leftMark q10 q36 _ q35 (@Tropic.Mag.rootMark q10 q36)))
                                                 have q116 := @Iff.mp _ (¬Tropic.Cmp q10 q18 (Scale.v q3.h) q16) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q14))
                                                 have q117 := Tropic.Mag.weak _ _ _ q11 _ _ (@Tropic.spot_intro q10 q32 18 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q10 q32 19 _ 29 rfl rfl) (@Tropic.Step.cost_lb q10 _)
                                                   (Tropic.Step.cmp_z _ _ _ _ q116) (Tropic.Mag.twoMark q10 q36)
                                                 have q118 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q36 _ q99) _ (Tropic.Mag.plus _ _ _ _ q115 _ q117)
                                                 have q119 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 6 q16 29 rfl rfl) _ _ (@Tropic.spot_intro q10 q32 18 _ 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                   (@And.right _ _ q14))) q19 _ q118 (@Tropic.checked q10 q32 _ 29 rfl rfl)
                                                 have q121 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q32 21 _ 29 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q53)
                                                 have q122 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q3.h) q22 q16) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q14))
                                                 have q123 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q10 q32 20 q22 29 rfl rfl) _ _ (@Tropic.spot_intro q10 q32 21 _ 29 rfl rfl) (Tropic.Step.cost_lb q10 q22)
                                                   (Tropic.Step.cmp_z _ _ _ _ q122) (Tropic.Mag.twoMark q10 q36)
                                                 have q124 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q36 _ q99) _ (Tropic.Mag.plus _ _ _ _ q121 _ q123)
                                                 have q125 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 6 q16 29 rfl rfl) _ _ (Tropic.spot_intro q10 q32 20 q22 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                   (@And.right _ _ q14))) q19 _ q124 (@Tropic.checked q10 q32 _ 29 rfl rfl)
                                                 have q134 := fun (q132 : ¬Tropic.Good q10 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q10 true true (Slot.t s)) (Tropic.Op.ltNot q10 q46 (Slot.t s)) (Slot.t_pos s)
                                                   (Tropic.Step.sign_cover _ _ q132)
                                                 have q135 := Tropic.Lin.ofGood _ _ _ q29 _ _ _ q67 (Classical.byContradiction q134)
                                                 have q156 := Tropic.spot_intro q10 q32 25 (Slot.t t) 29 rfl rfl
                                                 have q159 := fun (q157 : ¬Tropic.Good q10 true false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q10 true true (Slot.t t)) (Tropic.Op.ltNot q10 q46 (Slot.t t)) (Slot.t_pos t)
                                                   (Tropic.Step.sign_cover _ _ q157)
                                                 have q160 := Tropic.Lin.ofGood _ _ _ q30 _ _ _ q156 (Classical.byContradiction q159)
                                                 have q189 := fun (q187 : ¬Tropic.Good q10 true false (Slot.t w)) => @Iff.mp (0 < Slot.t w) (¬Tropic.Good q10 true true (Slot.t w)) (Tropic.Op.ltNot q10 q46 (Slot.t w)) (Slot.t_pos w)
                                                   (Tropic.Step.sign_cover _ _ q187)
                                                 have q190 := Tropic.Lin.ofGood _ _ _ q31 _ _ _ q66 (Classical.byContradiction q189)
                                                 have q204 := Tropic.checked q10 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 29 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 29 1)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 28)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8)))))) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 28))))))))) 29 rfl rfl
                                                 have q211 := Tropic.spot_intro q10 q32 29 (2 * Slot.a t) 29 rfl rfl
                                                 have q212 := Tropic.Op.scaleMul q10 2 q12 (2 * Slot.a t) 1 2 rfl (Tropic.Op.castRow q10 2)
                                                 have q213 := Tropic.Lin.rscale _ _ _ _ q211 _ _ (Tropic.spot_intro q10 q32 1 q12 29 rfl rfl) _ _ q212
                                                 have q214 := Tropic.Lin.rzPlus _ _ _ q213 _ (@Tropic.Lin.rzNeg q10 q32 _ (@Tropic.Lin.radd q10 q32 q25 _ (Tropic.spot_intro q10 q32 2 q25 29 rfl rfl) _ _ q211 q13 _
                                                   (Tropic.spot_intro q10 q32 0 q13 29 rfl rfl) (@Tropic.Op.subRow q10 q13 _)))
                                                 have q302 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q10 q32 _ (@Tropic.Lin.radd q10 q32 _ _ (@Tropic.spot_intro q10 q32 30 _ 29 rfl rfl) q12 _
                                                   (Tropic.spot_intro q10 q32 1 q12 29 rfl rfl) q13 _ (Tropic.spot_intro q10 q32 0 q13 29 rfl rfl) (@Tropic.Op.subRow q10 q13 q12))) 2
                                                 have q303 := Tropic.Lin.rzPlus _ _ _ q302 _ (@Tropic.Lin.rzPlus q10 q32 _ (@Tropic.Lin.rzNeg q10 q32 _ q213) _ (@Tropic.Lin.radd q10 q32 q25 _
                                                   (Tropic.spot_intro q10 q32 2 q25 29 rfl rfl) _ _ q211 q13 _ (Tropic.spot_intro q10 q32 0 q13 29 rfl rfl) (@Tropic.Op.subRow q10 q13 _)))
                                                 have q307 := fun (q305 : ¬Tropic.Good q10 true false (Tropic.Op.sub q10 q13 q12)) => Iff.mp (Tropic.Op.ltNot q10 q12 q13) (HB.lt (Slot.I t)) (@Iff.mpr _ _ (@Tropic.Op.leSub q10 q13 q12)
                                                   (@Tropic.Step.sign_cover q10 _ q305))
                                                 have q308 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (@Tropic.spot_intro q10 q32 30 _ 29 rfl rfl) (Classical.byContradiction q307)
                                                 have q309 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 30)) q308 2
                                                 have q321 := Tropic.checked q10 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 29 2)))))) 29 rfl rfl
                                                 have q323 := fun (q1 : ¬Scale.Mod q4 q7) => have q23 := (fun (q20 : Tropic.Good q10 false false q6) => have q21 := (Tropic.Step.prod_left q10 q6 (Tropic.Op.inv q10 q13) q7
                                                   (Tropic.Op.divRow q10 q6 q13) q20 :); (Tropic.Step.cmp_z q10 q22 q7 q16 q1 q21 :) :); have q34 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q32 8 q5 29 rfl rfl) _ _ q33 _ _
                                                   (Tropic.spot_intro q10 q32 10 q6 29 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q6) q23 :); have q41 := (fun (q38 : Tropic.Good q10 false false q13) =>
                                                   have q40 := (Tropic.Step.prod_right _ q6 _ q7 (Tropic.Op.divRow q10 q6 q13) (Iff.mpr q39 q38) :); (Tropic.Step.cmp_z q10 q22 q7 q16 q1 q40 :) :); have q42 := (Tropic.Mag.ofInv _ _ _ _
                                                   (Tropic.spot_intro q10 q32 0 q13 29 rfl rfl) _ _ q37 rfl q41 :); have q43 := (Tropic.Mag.ofUnit _ _ q36 _ (Tropic.Mag.negUnit _ _ _ q42) :); have q44 := (Tropic.Mag.plus _ _ _ _
                                                   (Tropic.Mag.ofUnit _ _ q36 _ q34) _ q43 :); have q56 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q32 q36 _ (@Tropic.Mag.ofMul q10 q32 q6 _
                                                   (Tropic.spot_intro q10 q32 10 q6 29 rfl rfl) _ _ q37 q7 _ (@Tropic.spot_intro q10 q32 7 q7 29 rfl rfl) (Tropic.Op.divRow q10 q6 q13) (@Tropic.Step.cmp_z q10 q22 q7 q16 q1))) _ q55 :);
                                                   have q62 := (fun (q59 : Tropic.Good q10 false false (HPrime.log p)) => have q60 := (Tropic.Step.prod_right q10 q5 (HPrime.log p) q6 rfl q59 :); have q61 := (Tropic.Step.prod_left q10 q6
                                                   (Tropic.Op.inv q10 q13) q7 (Tropic.Op.divRow q10 q6 q13) q60 :); (Tropic.Step.cmp_z q10 q22 q7 q16 q1 q61 :) :); have q63 := (Tropic.Mag.weak _ _ _ _ _ _ q33 _ _
                                                   (Tropic.spot_intro q10 q32 6 q16 29 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) q62 (@Tropic.Mag.rightMark q10 q36 _ q35 (@Tropic.Mag.rootMark q10 q36)) :); have q92 := (fun
                                                   (q89 : Tropic.Good q10 false false q5) => have q90 := (Tropic.Step.prod_left q10 q5 (HPrime.log p) q6 rfl q89 :); have q91 := (Tropic.Step.prod_left q10 q6 (Tropic.Op.inv q10 q13) q7
                                                   (Tropic.Op.divRow q10 q6 q13) q90 :); (Tropic.Step.cmp_z q10 q22 q7 q16 q1 q91 :) :); have q209 := (fun (q8 : Tropic.Cmp q10 q11 q12 q13) => have q73 := (Tropic.Mag.weak _ _ _ _ _ _
                                                   (Tropic.spot_intro q10 q32 1 q12 29 rfl rfl) _ _ (Tropic.spot_intro q10 q32 0 q13 29 rfl rfl) q8 q50 (Tropic.Mag.twoMark q10 q36) :); have q127 := (fun (q72 : Tropic.Cmp q10 q11 q5 q27) =>
                                                   have q93 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q32 8 q5 29 rfl rfl) _ _ (Tropic.spot_intro q10 q32 4 q27 29 rfl rfl) q72 q92 (Tropic.Mag.twoMark q10 q36) :);
                                                   have q94 := (Tropic.Mag.plus _ _ _ _ q73 _ (Tropic.Mag.plus _ _ _ _ q88 _ q93) :); have q95 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q32 q36 _
                                                   (Tropic.Mag.times _ _ _ _ q58 2) _ q63) _ q94 :); have q96 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q44 _ q56) _ q95 :); have q97 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                   (Tropic.spot_intro q10 q32 6 q16 29 rfl rfl) _ _ (Tropic.spot_intro q10 q32 7 q7 29 rfl rfl) q1 q19 _ q96 (@Tropic.checked q10 q32 _ 29 rfl rfl) :); have q111 := (Tropic.Mag.joinOut _ _ _ _
                                                   (Tropic.Mag.joinOut _ _ _ _ q97 q104) q110 :); have q120 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q111 q114) q119 :); have q126 := (Tropic.Mag.joinOut _ _ _ _
                                                   (Tropic.Mag.joinOut _ _ _ _ q120 q125) (@Tropic.Mag.forceOut q10 q32 q36 q35 q16 _ (Tropic.spot_intro q10 q32 6 q16 29 rfl rfl) q27 _ (Tropic.spot_intro q10 q32 4 q27 29 rfl rfl) q57 q19 _
                                                   (@Tropic.Mag.plus q10 q32 q36 _ (Tropic.Mag.ofUnit _ _ q36 _ q99) _ (@Tropic.Mag.plus q10 q32 q36 _ q54 _ q58)) (@Tropic.checked q10 q32 _ 29 rfl rfl)) :);
                                                   (Tropic.Mag.finish _ _ q126 :) :); have q128 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q32 4 q27 29 rfl rfl) q127 :); have q129 := (Tropic.Lin.plus _ _ _ _ _ q71
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) q128 :); have q152 := (fun (q130 : Tropic.Cmp q10 q11 q5 q29) => have q141 := (fun (q139 : Tropic.Good q10 true false q29) =>
                                                   have q140 := (Tropic.Step.sign_zero _ _ q139 (@Iff.mp _ _ (@Tropic.Op.leSub q10 _ q27) (@And.right _ _ (@And.right _ _ hs))) :); (Tropic.Step.cmp_link _ _ _ _ q130 q92 q140 :) :);
                                                   have q143 := (fun (q131 : ¬Tropic.Cmp q10 q11 q29 q27) => have q136 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q32 4 q27 29 rfl rfl) q131 :);
                                                   have q137 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 23)) q135 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) q136 :); have q138 := (Tropic.Lin.plus _ _ _ _ _
                                                   (@Tropic.Lin.ofZero q10 q32 _ q29 _ (@Tropic.Lin.radd q10 q32 q29 _ (Tropic.spot_intro q10 q32 22 q29 29 rfl rfl) q27 _ (Tropic.spot_intro q10 q32 4 q27 29 rfl rfl) _ _ q67
                                                   (@Tropic.Op.subRow q10 _ q27))) _ q137 :); (Tropic.Lin.finish q10 q32 true q29 false (Tropic.Pack.spot (Nat.pow 29 22)) (Tropic.spot_intro q10 q32 22 q29 29 rfl rfl) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 22)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 23)))) (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 29 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))) q138 0 (@Tropic.checked q10 q32 _ 29 rfl rfl) q141 :) :); have q144 := (Tropic.Mag.weak _ _ _ _ _ _
                                                   (Tropic.spot_intro q10 q32 22 q29 29 rfl rfl) _ _ (Tropic.spot_intro q10 q32 4 q27 29 rfl rfl) (Classical.byContradiction q143) (Tropic.Step.cmp_link _ _ _ _ q130 q92)
                                                   (Tropic.Mag.twoMark q10 q36) :); have q145 := (Tropic.Mag.plus _ _ _ _ q73 _ (Tropic.Mag.plus _ _ _ _ q88 _ q144) :); have q146 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q32 q36 _
                                                   (Tropic.Mag.times _ _ _ _ q58 2) _ (@Tropic.Mag.plus q10 q32 q36 _ q63 _ (@Tropic.Mag.weak q10 q32 q36 q11 q5 _ (Tropic.spot_intro q10 q32 8 q5 29 rfl rfl) q29 _
                                                   (Tropic.spot_intro q10 q32 22 q29 29 rfl rfl) q130 q92 (Tropic.Mag.twoMark q10 q36)))) _ q145 :); have q147 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q44 _ q56) _ q146 :);
                                                   have q148 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 6 q16 29 rfl rfl) _ _ (Tropic.spot_intro q10 q32 7 q7 29 rfl rfl) q1 q19 _ q147
                                                   (@Tropic.checked q10 q32 _ 29 rfl rfl) :); have q149 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q148 q104) q110 :); have q150 := (Tropic.Mag.joinOut _ _ _ _
                                                   (Tropic.Mag.joinOut _ _ _ _ q149 q114) q119 :); have q151 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q150 q125) (@Tropic.Mag.forceOut q10 q32 q36 q35 q16 _
                                                   (Tropic.spot_intro q10 q32 6 q16 29 rfl rfl) q27 _ (Tropic.spot_intro q10 q32 4 q27 29 rfl rfl) q57 q19 _ (@Tropic.Mag.plus q10 q32 q36 _ (Tropic.Mag.ofUnit _ _ q36 _ q99) _
                                                   (@Tropic.Mag.plus q10 q32 q36 _ q54 _ q58)) (@Tropic.checked q10 q32 _ 29 rfl rfl)) :); (Tropic.Mag.finish _ _ q151 :) :); have q153 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                   (Tropic.spot_intro q10 q32 22 q29 29 rfl rfl) q152 :); have q177 := (fun (q154 : Tropic.Cmp q10 q11 q5 q30) => have q166 := (fun (q164 : Tropic.Good q10 true false q30) =>
                                                   have q165 := (Tropic.Step.sign_zero _ _ q164 (@Iff.mp _ _ (@Tropic.Op.leSub q10 _ q27) (@And.right _ _ (@And.right _ _ ht))) :); (Tropic.Step.cmp_link _ _ _ _ q154 q92 q165 :) :);
                                                   have q168 := (fun (q155 : ¬Tropic.Cmp q10 q11 q30 q27) => have q161 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q32 4 q27 29 rfl rfl) q155 :);
                                                   have q162 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 25)) q160 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) q161 :); have q163 := (Tropic.Lin.plus _ _ _ _ _
                                                   (@Tropic.Lin.ofZero q10 q32 _ q30 _ (@Tropic.Lin.radd q10 q32 q30 _ (Tropic.spot_intro q10 q32 24 q30 29 rfl rfl) q27 _ (Tropic.spot_intro q10 q32 4 q27 29 rfl rfl) _ _
                                                   (@Tropic.spot_intro q10 q32 25 _ 29 rfl rfl) (@Tropic.Op.subRow q10 _ q27))) _ q162 :); (Tropic.Lin.finish q10 q32 true q30 false (Tropic.Pack.spot (Nat.pow 29 24))
                                                   (Tropic.spot_intro q10 q32 24 q30 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 24)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 29 25)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 25)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))) q163 0
                                                   (@Tropic.checked q10 q32 _ 29 rfl rfl) q166 :) :); have q169 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q32 24 q30 29 rfl rfl) _ _ (Tropic.spot_intro q10 q32 4 q27 29 rfl rfl)
                                                   (Classical.byContradiction q168) (Tropic.Step.cmp_link _ _ _ _ q154 q92) (Tropic.Mag.twoMark q10 q36) :); have q170 := (Tropic.Mag.plus _ _ _ _ q73 _
                                                   (Tropic.Mag.plus _ _ _ _ q88 _ q169) :); have q171 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q32 q36 _ (Tropic.Mag.times _ _ _ _ q58 2) _ (@Tropic.Mag.plus q10 q32 q36 _ q63 _
                                                   (@Tropic.Mag.weak q10 q32 q36 q11 q5 _ (Tropic.spot_intro q10 q32 8 q5 29 rfl rfl) q30 _ (Tropic.spot_intro q10 q32 24 q30 29 rfl rfl) q154 q92 (Tropic.Mag.twoMark q10 q36)))) _ q170 :);
                                                   have q172 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q44 _ q56) _ q171 :); have q173 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 6 q16 29 rfl rfl) _ _
                                                   (Tropic.spot_intro q10 q32 7 q7 29 rfl rfl) q1 q19 _ q172 (@Tropic.checked q10 q32 _ 29 rfl rfl) :); have q174 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q173 q104) q110 :);
                                                   have q175 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q174 q114) q119 :); have q176 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q175 q125)
                                                   (@Tropic.Mag.forceOut q10 q32 q36 q35 q16 _ (Tropic.spot_intro q10 q32 6 q16 29 rfl rfl) q27 _ (Tropic.spot_intro q10 q32 4 q27 29 rfl rfl) q57 q19 _ (@Tropic.Mag.plus q10 q32 q36 _
                                                   (Tropic.Mag.ofUnit _ _ q36 _ q99) _ (@Tropic.Mag.plus q10 q32 q36 _ q54 _ q58)) (@Tropic.checked q10 q32 _ 29 rfl rfl)) :); (Tropic.Mag.finish _ _ q176 :) :);
                                                   have q178 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q32 24 q30 29 rfl rfl) q177 :); have q183 := (fun (q64 : ¬Tropic.Cmp q10 q11 q5 q31) =>
                                                   have q179 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q32 28 q31 29 rfl rfl) q64 :); have q180 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 29 24))) q178 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 28))) q179 :); have q181 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 22)) q153 _ q180 :);
                                                   (Tropic.Lin.finish q10 q32 false q5 true (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.spot_intro q10 q32 8 q5 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 26)) (Tropic.Pack.spot (Nat.pow 29 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 23))))
                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 25))))))
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 22)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 29 23))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 24)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 29 25)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 28)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 27)))))))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 22)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 24)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 28)))))) (Tropic.Lin.plus _ _ _ _ _ q129 _ q181) 0 (@Tropic.checked q10 q32 _ 29 rfl rfl) q92 :) :);
                                                   have q184 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q32 8 q5 29 rfl rfl) _ _ (Tropic.spot_intro q10 q32 28 q31 29 rfl rfl) (Classical.byContradiction q183) q92
                                                   (Tropic.Mag.twoMark q10 q36) :); have q185 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q58 2) _ (Tropic.Mag.plus _ _ _ _ q63 _ q184) :); have q197 := (fun
                                                   (q194 : Tropic.Good q10 true false q31) => have q195 := (Tropic.Step.sign_zero _ _ q194 (@Iff.mp _ _ (@Tropic.Op.leSub q10 _ q27) (@And.right _ _ (@And.right _ _ hw))) :);
                                                   (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q183) q92 q195 :) :); have q199 := (fun (q186 : ¬Tropic.Cmp q10 q11 q31 q27) => have q191 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                   (Tropic.spot_intro q10 q32 4 q27 29 rfl rfl) q186 :); have q192 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 27)) q190 (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 29 4))) q191 :); have q193 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q32 _ q31 _ (@Tropic.Lin.radd q10 q32 q31 _ (Tropic.spot_intro q10 q32 28 q31 29 rfl rfl) q27 _
                                                   (Tropic.spot_intro q10 q32 4 q27 29 rfl rfl) _ _ q66 (@Tropic.Op.subRow q10 _ q27))) _ q192 :); (Tropic.Lin.finish q10 q32 true q31 false (Tropic.Pack.spot (Nat.pow 29 28))
                                                   (Tropic.spot_intro q10 q32 28 q31 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 28)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 29 27)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 27)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))) q193 0
                                                   (@Tropic.checked q10 q32 _ 29 rfl rfl) q197 :) :); have q200 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q183) q92 :); have q201 := (Tropic.Mag.weak _ _ _ _ _ _
                                                   (Tropic.spot_intro q10 q32 28 q31 29 rfl rfl) _ _ (Tropic.spot_intro q10 q32 4 q27 29 rfl rfl) (Classical.byContradiction q199) q200 (Tropic.Mag.twoMark q10 q36) :);
                                                   have q202 := (Tropic.Mag.plus _ _ _ _ q73 _ (Tropic.Mag.plus _ _ _ _ q88 _ q201) :); have q203 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q44 _ q56) _
                                                   (Tropic.Mag.plus _ _ _ _ q185 _ q202) :); have q205 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 6 q16 29 rfl rfl) _ _
                                                   (Tropic.spot_intro q10 q32 7 q7 29 rfl rfl) q1 q19 _ q203 q204 :); have q206 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q205 q104) q110 :);
                                                   have q207 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q206 q114) q119 :); have q208 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q207 q125)
                                                   (@Tropic.Mag.forceOut q10 q32 q36 q35 q16 _ (Tropic.spot_intro q10 q32 6 q16 29 rfl rfl) q27 _ (Tropic.spot_intro q10 q32 4 q27 29 rfl rfl) q57 q19 _ (@Tropic.Mag.plus q10 q32 q36 _
                                                   (Tropic.Mag.ofUnit _ _ q36 _ q99) _ (@Tropic.Mag.plus q10 q32 q36 _ q54 _ q58)) (@Tropic.checked q10 q32 _ 29 rfl rfl)) :); (Tropic.Mag.finish _ _ q208 :) :); have q293 := (fun
                                                   (q215 : Tropic.Promo q10 true q12 q13) => have q224 := (fun (q217 : Tropic.Cmp q10 q11 q5 q27) => have q218 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q32 q36 _
                                                   (Tropic.Mag.times _ _ _ _ q58 2) _ q63) _ (@Tropic.Mag.plus q10 q32 q36 _ (@Tropic.Mag.weak q10 q32 q36 q11 q12 _ (Tropic.spot_intro q10 q32 1 q12 29 rfl rfl) q13 _
                                                   (Tropic.spot_intro q10 q32 0 q13 29 rfl rfl) (@Tropic.Step.promo_cmp q10 q12 q13 _ q215) q50 (Tropic.Mag.twoMark q10 q36)) _ (@Tropic.Mag.plus q10 q32 q36 _ q88 _
                                                   (@Tropic.Mag.weak q10 q32 q36 q11 q5 _ (Tropic.spot_intro q10 q32 8 q5 29 rfl rfl) q27 _ (Tropic.spot_intro q10 q32 4 q27 29 rfl rfl) q217 q92 (Tropic.Mag.twoMark q10 q36)))) :);
                                                   have q219 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q44 _ q56) _ q218 :); have q220 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 6 q16 29 rfl rfl) _ _
                                                   (Tropic.spot_intro q10 q32 7 q7 29 rfl rfl) q1 q19 _ q219 (@Tropic.checked q10 q32 _ 29 rfl rfl) :); have q221 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q220 q104) q110 :);
                                                   have q222 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q221 q114) q119 :); have q223 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q222 q125)
                                                   (@Tropic.Mag.forceOut q10 q32 q36 q35 q16 _ (Tropic.spot_intro q10 q32 6 q16 29 rfl rfl) q27 _ (Tropic.spot_intro q10 q32 4 q27 29 rfl rfl) q57 q19 _ (@Tropic.Mag.plus q10 q32 q36 _
                                                   (Tropic.Mag.ofUnit _ _ q36 _ q99) _ (@Tropic.Mag.plus q10 q32 q36 _ q54 _ q58)) (@Tropic.checked q10 q32 _ 29 rfl rfl)) :); (Tropic.Mag.finish _ _ q223 :) :);
                                                   have q225 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q32 4 q27 29 rfl rfl) q224 :); have q226 := (Tropic.Lin.plus _ _ _ _ _ q71 (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 29 4))) q225 :); have q228 := (Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q10 q32 1 q12 29 rfl rfl) _ _ (Tropic.spot_intro q10 q32 0 q13 29 rfl rfl)
                                                   (Tropic.Step.promo_cmp _ _ _ _ q215) q50 (Tropic.Mag.twoMark q10 q36) :); have q246 := (fun (q227 : Tropic.Cmp q10 q11 q5 q29) => have q235 := (fun
                                                   (q233 : Tropic.Good q10 true false q29) => have q234 := (Tropic.Step.sign_zero _ _ q233 (@Iff.mp _ _ (@Tropic.Op.leSub q10 _ q27) (@And.right _ _ (@And.right _ _ hs))) :);
                                                   (Tropic.Step.cmp_link _ _ _ _ q227 q92 q234 :) :); have q237 := (fun (q229 : ¬Tropic.Cmp q10 q11 q29 q27) => have q230 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                   (Tropic.spot_intro q10 q32 4 q27 29 rfl rfl) q229 :); have q231 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 23)) q135 (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 29 4))) q230 :); have q232 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q32 _ q29 _ (@Tropic.Lin.radd q10 q32 q29 _ (Tropic.spot_intro q10 q32 22 q29 29 rfl rfl) q27 _
                                                   (Tropic.spot_intro q10 q32 4 q27 29 rfl rfl) _ _ q67 (@Tropic.Op.subRow q10 _ q27))) _ q231 :); (Tropic.Lin.finish q10 q32 true q29 false (Tropic.Pack.spot (Nat.pow 29 22))
                                                   (Tropic.spot_intro q10 q32 22 q29 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 22)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 29 23)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))) q232 0
                                                   (@Tropic.checked q10 q32 _ 29 rfl rfl) q235 :) :); have q238 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q32 22 q29 29 rfl rfl) _ _ (Tropic.spot_intro q10 q32 4 q27 29 rfl rfl)
                                                   (Classical.byContradiction q237) (Tropic.Step.cmp_link _ _ _ _ q227 q92) (Tropic.Mag.twoMark q10 q36) :); have q239 := (Tropic.Mag.plus _ _ _ _ q228 _
                                                   (Tropic.Mag.plus _ _ _ _ q88 _ q238) :); have q240 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q32 q36 _ (Tropic.Mag.times _ _ _ _ q58 2) _ (@Tropic.Mag.plus q10 q32 q36 _ q63 _
                                                   (@Tropic.Mag.weak q10 q32 q36 q11 q5 _ (Tropic.spot_intro q10 q32 8 q5 29 rfl rfl) q29 _ (Tropic.spot_intro q10 q32 22 q29 29 rfl rfl) q227 q92 (Tropic.Mag.twoMark q10 q36)))) _ q239 :);
                                                   have q241 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q44 _ q56) _ q240 :); have q242 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 6 q16 29 rfl rfl) _ _
                                                   (Tropic.spot_intro q10 q32 7 q7 29 rfl rfl) q1 q19 _ q241 (@Tropic.checked q10 q32 _ 29 rfl rfl) :); have q243 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q242 q104) q110 :);
                                                   have q244 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q243 q114) q119 :); have q245 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q244 q125)
                                                   (@Tropic.Mag.forceOut q10 q32 q36 q35 q16 _ (Tropic.spot_intro q10 q32 6 q16 29 rfl rfl) q27 _ (Tropic.spot_intro q10 q32 4 q27 29 rfl rfl) q57 q19 _ (@Tropic.Mag.plus q10 q32 q36 _
                                                   (Tropic.Mag.ofUnit _ _ q36 _ q99) _ (@Tropic.Mag.plus q10 q32 q36 _ q54 _ q58)) (@Tropic.checked q10 q32 _ 29 rfl rfl)) :); (Tropic.Mag.finish _ _ q245 :) :);
                                                   have q247 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q32 22 q29 29 rfl rfl) q246 :); have q266 := (fun (q248 : Tropic.Cmp q10 q11 q5 q30) => have q255 := (fun
                                                   (q253 : Tropic.Good q10 true false q30) => have q254 := (Tropic.Step.sign_zero _ _ q253 (@Iff.mp _ _ (@Tropic.Op.leSub q10 _ q27) (@And.right _ _ (@And.right _ _ ht))) :);
                                                   (Tropic.Step.cmp_link _ _ _ _ q248 q92 q254 :) :); have q257 := (fun (q249 : ¬Tropic.Cmp q10 q11 q30 q27) => have q250 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                   (Tropic.spot_intro q10 q32 4 q27 29 rfl rfl) q249 :); have q251 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 25)) q160 (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 29 4))) q250 :); have q252 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q32 _ q30 _ (@Tropic.Lin.radd q10 q32 q30 _ (Tropic.spot_intro q10 q32 24 q30 29 rfl rfl) q27 _
                                                   (Tropic.spot_intro q10 q32 4 q27 29 rfl rfl) _ _ q156 (@Tropic.Op.subRow q10 _ q27))) _ q251 :); (Tropic.Lin.finish q10 q32 true q30 false (Tropic.Pack.spot (Nat.pow 29 24))
                                                   (Tropic.spot_intro q10 q32 24 q30 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 24)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 29 25)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 25)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))) q252 0
                                                   (@Tropic.checked q10 q32 _ 29 rfl rfl) q255 :) :); have q258 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q32 24 q30 29 rfl rfl) _ _ (Tropic.spot_intro q10 q32 4 q27 29 rfl rfl)
                                                   (Classical.byContradiction q257) (Tropic.Step.cmp_link _ _ _ _ q248 q92) (Tropic.Mag.twoMark q10 q36) :); have q259 := (Tropic.Mag.plus _ _ _ _ q228 _
                                                   (Tropic.Mag.plus _ _ _ _ q88 _ q258) :); have q260 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q32 q36 _ (Tropic.Mag.times _ _ _ _ q58 2) _ (@Tropic.Mag.plus q10 q32 q36 _ q63 _
                                                   (@Tropic.Mag.weak q10 q32 q36 q11 q5 _ (Tropic.spot_intro q10 q32 8 q5 29 rfl rfl) q30 _ (Tropic.spot_intro q10 q32 24 q30 29 rfl rfl) q248 q92 (Tropic.Mag.twoMark q10 q36)))) _ q259 :);
                                                   have q261 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q44 _ q56) _ q260 :); have q262 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 6 q16 29 rfl rfl) _ _
                                                   (Tropic.spot_intro q10 q32 7 q7 29 rfl rfl) q1 q19 _ q261 (@Tropic.checked q10 q32 _ 29 rfl rfl) :); have q263 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q262 q104) q110 :);
                                                   have q264 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q263 q114) q119 :); have q265 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q264 q125)
                                                   (@Tropic.Mag.forceOut q10 q32 q36 q35 q16 _ (Tropic.spot_intro q10 q32 6 q16 29 rfl rfl) q27 _ (Tropic.spot_intro q10 q32 4 q27 29 rfl rfl) q57 q19 _ (@Tropic.Mag.plus q10 q32 q36 _
                                                   (Tropic.Mag.ofUnit _ _ q36 _ q99) _ (@Tropic.Mag.plus q10 q32 q36 _ q54 _ q58)) (@Tropic.checked q10 q32 _ 29 rfl rfl)) :); (Tropic.Mag.finish _ _ q265 :) :);
                                                   have q267 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q32 24 q30 29 rfl rfl) q266 :); have q272 := (fun (q216 : ¬Tropic.Cmp q10 q11 q5 q31) =>
                                                   have q268 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q32 28 q31 29 rfl rfl) q216 :); have q269 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 29 24))) q267 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 28))) q268 :); have q270 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 22)) q247 _ q269 :);
                                                   (Tropic.Lin.finish q10 q32 false q5 true (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.spot_intro q10 q32 8 q5 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 26)) (Tropic.Pack.spot (Nat.pow 29 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 23))))
                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 25))))))
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 22)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 29 23))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 24)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 29 25)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 28)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 27)))))))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 22)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 24)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 28)))))) (Tropic.Lin.plus _ _ _ _ _ q226 _ q270) 0 (@Tropic.checked q10 q32 _ 29 rfl rfl) q92 :) :);
                                                   have q273 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q32 8 q5 29 rfl rfl) _ _ (Tropic.spot_intro q10 q32 28 q31 29 rfl rfl) (Classical.byContradiction q272) q92
                                                   (Tropic.Mag.twoMark q10 q36) :); have q274 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q58 2) _ (Tropic.Mag.plus _ _ _ _ q63 _ q273) :); have q282 := (fun
                                                   (q279 : Tropic.Good q10 true false q31) => have q280 := (Tropic.Step.sign_zero _ _ q279 (@Iff.mp _ _ (@Tropic.Op.leSub q10 _ q27) (@And.right _ _ (@And.right _ _ hw))) :);
                                                   (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q272) q92 q280 :) :); have q284 := (fun (q275 : ¬Tropic.Cmp q10 q11 q31 q27) => have q276 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                   (Tropic.spot_intro q10 q32 4 q27 29 rfl rfl) q275 :); have q277 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 27)) q190 (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 29 4))) q276 :); have q278 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q32 _ q31 _ (@Tropic.Lin.radd q10 q32 q31 _ (Tropic.spot_intro q10 q32 28 q31 29 rfl rfl) q27 _
                                                   (Tropic.spot_intro q10 q32 4 q27 29 rfl rfl) _ _ q66 (@Tropic.Op.subRow q10 _ q27))) _ q277 :); (Tropic.Lin.finish q10 q32 true q31 false (Tropic.Pack.spot (Nat.pow 29 28))
                                                   (Tropic.spot_intro q10 q32 28 q31 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 28)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 29 27)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 27)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))) q278 0
                                                   (@Tropic.checked q10 q32 _ 29 rfl rfl) q282 :) :); have q285 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q272) q92 :); have q286 := (Tropic.Mag.weak _ _ _ _ _ _
                                                   (Tropic.spot_intro q10 q32 28 q31 29 rfl rfl) _ _ (Tropic.spot_intro q10 q32 4 q27 29 rfl rfl) (Classical.byContradiction q284) q285 (Tropic.Mag.twoMark q10 q36) :);
                                                   have q287 := (Tropic.Mag.plus _ _ _ _ q228 _ (Tropic.Mag.plus _ _ _ _ q88 _ q286) :); have q288 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q44 _ q56) _
                                                   (Tropic.Mag.plus _ _ _ _ q274 _ q287) :); have q289 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 6 q16 29 rfl rfl) _ _
                                                   (Tropic.spot_intro q10 q32 7 q7 29 rfl rfl) q1 q19 _ q288 q204 :); have q290 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q289 q104) q110 :);
                                                   have q291 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q290 q114) q119 :); have q292 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q291 q125)
                                                   (@Tropic.Mag.forceOut q10 q32 q36 q35 q16 _ (Tropic.spot_intro q10 q32 6 q16 29 rfl rfl) q27 _ (Tropic.spot_intro q10 q32 4 q27 29 rfl rfl) q57 q19 _ (@Tropic.Mag.plus q10 q32 q36 _
                                                   (Tropic.Mag.ofUnit _ _ q36 _ q99) _ (@Tropic.Mag.plus q10 q32 q36 _ q54 _ q58)) (@Tropic.checked q10 q32 _ 29 rfl rfl)) :); (Tropic.Mag.finish _ _ q292 :) :);
                                                   have q294 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q32 0 q13 29 rfl rfl) q293 :); have q299 := (fun (q210 : ¬Tropic.Cmp q10 q11 q12 q25) =>
                                                   have q295 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q10 q32 2 q25 29 rfl rfl) q210 :); have q296 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 29 0))) q294 (Tropic.Pack.spot (Nat.pow 29 2)) q295 :); have q297 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q214) _ q296 :);
                                                   (Tropic.Lin.finish q10 q32 true q12 true (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.spot_intro q10 q32 1 q12 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 29)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.spot (Nat.pow 29 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 29 0))) (Tropic.Pack.spot (Nat.pow 29 2)))) q297 1 (@Tropic.checked q10 q32 _ 29 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q10 q46 q12) (HB.a_pos (Slot.I t))) :) :);
                                                   have q300 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q32 1 q12 29 rfl rfl) _ _ (Tropic.spot_intro q10 q32 2 q25 29 rfl rfl) (Classical.byContradiction q299) q50
                                                   (Tropic.Mag.rootMark q10 q11) :); have q315 := (fun (q312 : Tropic.Good q10 true false q25) => have q313 := (Tropic.Step.sign_zero _ _ q312 (@Iff.mp _ _ (@Tropic.Op.leSub q10 q13 _)
                                                   (@b_le t)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q299) q50 q313 :) :); have q317 := (fun (q301 : ¬Tropic.Promo q10 true q25 q13) =>
                                                   have q304 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q32 0 q13 29 rfl rfl) q301 :); have q310 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 29 0))) q304 _ q309 :); have q311 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q25 _ q303) _ q310 :); (Tropic.Lin.finish q10 q32 true q25 false (Tropic.Pack.spot
                                                   (Nat.pow 29 2)) (Tropic.spot_intro q10 q32 2 q25 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 29 30)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                   (Tropic.Pack.spot (Nat.pow 29 29)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2))
                                                   (Tropic.Pack.spot (Nat.pow 29 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.times
                                                   (Tropic.Pack.spot (Nat.pow 29 30)) 2))) q311 0 (@Tropic.checked q10 q32 _ 29 rfl rfl) q315 :) :); have q318 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q317) :);
                                                   have q319 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q299) q50 :); have q320 := (Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q10 q32 2 q25 29 rfl rfl) _ _
                                                   (Tropic.spot_intro q10 q32 0 q13 29 rfl rfl) q318 q319 (Tropic.Mag.rootMark q10 q11) :); have q322 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 0 q13 29 rfl rfl) _ _
                                                   (Tropic.spot_intro q10 q32 1 q12 29 rfl rfl) q209 q41 _ (Tropic.Mag.plus _ _ _ _ q300 _ q320) q321 :); (Tropic.Mag.finish _ _ q322 :)
                                                 exact Classical.byContradiction q323)) pos
    (x := z.ask p t + z.ask p w - z.ask p s) (by
      rw [div_mul_cancel₀ _ t.b_pos.ne',sub_mul,sub_mul]
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 _
       let q2 := z.toParams
       let q3 := q2.toSettings
       let q4 := Scale.v q3.G
       let q5 := Slot.t t * HPrime.log p - (Slot.t s * HPrime.log p - Slot.t w * HPrime.log p)
       let q6 := ask q2 p t
       let q7 := ask q2 p w
       let q8 := ask q2 p s
       let q9 := q6 + q7 - q8
       have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q12 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q11 }
       let q13 := Tropic.Step.two q12
       let q14 := q5 - q9
       let q15 := max q14 0
       have q16 := Tropic.Op.subRow q12 (Slot.t s * HPrime.log p) (Slot.t w * HPrime.log p)
       let q17 := Tropic.Step.one q12
       let q18 := Tropic.Op.sub q12 q15 q14
       let q19 : (Tropic.Basis q12) := { base := 33, env := Tropic.fork q12 8 (Tropic.fork q12 3 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q8 - Slot.t s * HPrime.log p) fun h => q17) (Tropic.fork q12 2 (fun h => q15) fun h =>
                                           Slot.t s * HPrime.log p - Slot.t w * HPrime.log p)) (Tropic.fork q12 5 (Tropic.fork q12 4 (fun h => Slot.t w * HPrime.log p) fun h => Slot.t s * HPrime.log p) (Tropic.fork q12 6 (fun h => q5)
                                           (Tropic.fork q12 7 (fun h => Slot.t t * HPrime.log p) fun h => q6)))) (Tropic.fork q12 13 (Tropic.fork q12 10 (Tropic.fork q12 9 (fun h => q7) fun h => q6 + q7) (Tropic.fork q12 11 (fun h => q9)
         (Tropic.fork q12 12 (fun h => q8) fun h => q14))) (Tropic.fork q12 15 (Tropic.fork q12 14 (fun h => q18) fun h => q6 - Slot.t t * HPrime.log p) (Tropic.fork q12 16 (fun h => q7 - Slot.t w * HPrime.log p) (Tropic.fork q12 17
         (fun h => Tropic.Op.sub q12 q15 (Tropic.Step.zero q12)) fun h => Tropic.Step.zero q12)))) }
       have q20 := Tropic.spot_intro q12 q19 3 (Slot.t s * HPrime.log p - Slot.t w * HPrime.log p) 33 rfl rfl
       have q21 := Tropic.spot_intro q12 q19 4 (Slot.t w * HPrime.log p) 33 rfl rfl
       have q22 := Tropic.spot_intro q12 q19 5 (Slot.t s * HPrime.log p) 33 rfl rfl
       have q23 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q12 q19 q5 _ (@Tropic.spot_intro q12 q19 6 q5 33 rfl rfl) _ _ q20 _ _ (@Tropic.spot_intro q12 q19 7 _ 33 rfl rfl) (@Tropic.Op.subRow q12 _ _))
       have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q20 _ _ q21 _ _ q22 q16) _ q23
       have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q19 _ (@Tropic.Lin.radd q12 q19 q6 _ (@Tropic.spot_intro q12 q19 8 q6 33 rfl rfl) q7 _ (@Tropic.spot_intro q12 q19 9 q7 33 rfl rfl) _ _
         (@Tropic.spot_intro q12 q19 10 _ 33 rfl rfl) rfl)) _ (@Tropic.Lin.radd q12 q19 q9 _ (@Tropic.spot_intro q12 q19 11 q9 33 rfl rfl) q8 _ (@Tropic.spot_intro q12 q19 12 q8 33 rfl rfl) _ _ (@Tropic.spot_intro q12 q19 10 _ 33 rfl rfl)
         (@Tropic.Op.subRow q12 _ q8))
       have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q19 14 q18 33 rfl rfl) _ _ (Tropic.spot_intro q12 q19 13 q14 33 rfl rfl) _ _ (Tropic.spot_intro q12 q19 2 q15 33 rfl rfl) (Tropic.Op.subRow q12 q15 q14)
       have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q19 _ (@Tropic.Lin.radd q12 q19 q14 _ (@Tropic.spot_intro q12 q19 13 q14 33 rfl rfl) q9 _ (@Tropic.spot_intro q12 q19 11 q9 33 rfl rfl) q5 _
         (@Tropic.spot_intro q12 q19 6 q5 33 rfl rfl) (@Tropic.Op.subRow q12 q5 q9))) _ q26
       have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q19 _ (@Tropic.Lin.radd q12 q19 _ _ (@Tropic.spot_intro q12 q19 15 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q12 q19 7 _ 33 rfl rfl) q6 _
         (@Tropic.spot_intro q12 q19 8 q6 33 rfl rfl) (@Tropic.Op.subRow q12 q6 _))) _ (@Tropic.Lin.rzNeg q12 q19 _ (@Tropic.Lin.radd q12 q19 _ _ (@Tropic.spot_intro q12 q19 16 _ 33 rfl rfl) _ _ q21 q7 _
         (@Tropic.spot_intro q12 q19 9 q7 33 rfl rfl) (@Tropic.Op.subRow q12 q7 _)))
       have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 q19 _ _ (@Tropic.spot_intro q12 q19 0 _ 33 rfl rfl) _ _ q22 q8 _ (@Tropic.spot_intro q12 q19 12 q8 33 rfl rfl) (@Tropic.Op.subRow q12 q8 _)) _ q28
       have q30 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q24 _ q25) _ (Tropic.Lin.rzPlus _ _ _ q27 _ q29)
       have q34 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
       have q35 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v (d q2)) q3.bar q17) (@Iff.refl _) (@And.right _ _ (@gaps_d q2))
       have q36 := Tropic.Step.cmp_link q12 (Scale.v q3.r) q3.bar q17 (And.left q34) (Tropic.Step.cmp_z _ _ _ _ q35)
       have q39 := Tropic.spot_intro q12 q19 18 (Tropic.Step.zero q12) 33 rfl rfl
       have q64 := Tropic.spot_intro q12 q19 0 (q8 - Slot.t s * HPrime.log p) 33 rfl rfl
       have q65 := @Iff.mp _ (¬Tropic.Cmp q12 q4 q17 (q8 - Slot.t s * HPrime.log p)) (@Iff.refl _) (ask_approx _ hp s)
       have q68 := Tropic.checked q12 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))))) 33 rfl rfl
       have q70 := fun (q1 : ¬AlmostLE q4 q5 q9) => have q33 := (fun (q32 : ¬Tropic.Cmp q12 q4 q17 q15) => q1 (@Iff.mpr _ _ (@Iff.refl _) q32) :); have q37 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q36 :);
         have q45 := (fun (q38 : ¬Tropic.Good q12 false false q18) => have q40 := (Tropic.Op.maxComp q12 q14 (Tropic.Step.zero q12) q38 :); have q41 := (Tropic.Lin.ofGood _ _ false q15 true _ _
         (@Tropic.spot_intro q12 q19 17 _ 33 rfl rfl) q40 :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 18))) (Tropic.Lin.ofGood _ _ false q15 true _ _ q39 rfl) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 33 17))) q41 :); have q43 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q19 _ q15 _ (@Tropic.Lin.radd q12 q19 _ _ (@Tropic.spot_intro q12 q19 17 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q12 q19 18 _ 33 rfl rfl) q15 _
         (Tropic.spot_intro q12 q19 2 q15 33 rfl rfl) (@Tropic.Op.subRow q12 q15 _))) _ q42 :); (Tropic.Lin.finish q12 q19 false q15 true (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.spot_intro q12 q19 2 q15 33 rfl rfl) (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 17)) (Tropic.Pack.spot (Nat.pow 33 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 33 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17))))) q43 0 (@Tropic.checked q12 q19 _ 33 rfl rfl) q37 :) :); have q47 := (fun (q31 : Tropic.Cmp q12 q13 q15 q18) => Tropic.Step.cmp_link _ _ _ _ q31 q37
         (Classical.byContradiction q45) :); have q48 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q19 14 q18 33 rfl rfl) q47 :); have q49 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q15 _ q30)
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))) q48 :); have q52 := (fun (q50 : Tropic.Cmp q12 q13 q15 (q6 - Slot.t t * HPrime.log p)) => have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (@Tropic.spot_intro q12 q19 15 _ 33 rfl rfl) _ _ (Tropic.spot_intro q12 q19 1 q17 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@ask_approx q2 p hp t)) (@Tropic.Step.cmp_link q12 q13 q15 _ q50 q37) _ (@Tropic.Mag.plus q12 q19 q4 _
         (@Tropic.Mag.weak q12 q19 q4 q4 q17 _ (Tropic.spot_intro q12 q19 1 q17 33 rfl rfl) q15 _ (Tropic.spot_intro q12 q19 2 q15 33 rfl rfl) (Classical.byContradiction q33) q36 (@Tropic.Mag.rootMark q12 q4)) _
         (@Tropic.Mag.weak q12 q19 q4 q13 q15 _ (Tropic.spot_intro q12 q19 2 q15 33 rfl rfl) _ _ (@Tropic.spot_intro q12 q19 15 _ 33 rfl rfl) q50 q37 (@Tropic.Mag.twoMark q12 q4))) (@Tropic.checked q12 q19 _ 33 rfl rfl) :);
         (Tropic.Mag.finish _ _ q51 :) :); have q53 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q12 q19 15 _ 33 rfl rfl) q52 :); have q56 := (fun (q54 : Tropic.Cmp q12 q13 q15 (q7 - Slot.t w * HPrime.log p)) =>
         have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q12 q19 16 _ 33 rfl rfl) _ _ (Tropic.spot_intro q12 q19 1 q17 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@ask_approx q2 p hp w))
         (@Tropic.Step.cmp_link q12 q13 q15 _ q54 q37) _ (@Tropic.Mag.plus q12 q19 q4 _ (@Tropic.Mag.weak q12 q19 q4 q4 q17 _ (Tropic.spot_intro q12 q19 1 q17 33 rfl rfl) q15 _ (Tropic.spot_intro q12 q19 2 q15 33 rfl rfl)
         (Classical.byContradiction q33) q36 (@Tropic.Mag.rootMark q12 q4)) _ (@Tropic.Mag.weak q12 q19 q4 q13 q15 _ (Tropic.spot_intro q12 q19 2 q15 33 rfl rfl) _ _ (@Tropic.spot_intro q12 q19 16 _ 33 rfl rfl) q54 q37
         (@Tropic.Mag.twoMark q12 q4))) (@Tropic.checked q12 q19 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q55 :) :); have q57 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q12 q19 16 _ 33 rfl rfl) q56 :);
         have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 15)) q53 (Tropic.Pack.spot (Nat.pow 33 16)) q57 :); have q62 := (fun (q10 : ¬Tropic.Cmp q12 q13 q15 (q8 - Slot.t s * HPrime.log p)) =>
         have q59 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (@Tropic.spot_intro q12 q19 0 _ 33 rfl rfl) q10 :); have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))) q59 _ q58 :);
         (Tropic.Lin.finish q12 q19 false q15 true (Tropic.Pack.spot (Nat.pow 33 2)) (@Tropic.spot_intro q12 _ 2 q15 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6))
         (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.spot (Nat.pow 33 9)))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))))))
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 13)) (Tropic.Pack.spot (Nat.pow 33 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))))
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 14)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15))
         (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 16)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 33 9))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15))
         (Tropic.Pack.spot (Nat.pow 33 16))))) (Tropic.Lin.plus _ _ _ _ _ q49 _ q60) 0 (@Tropic.checked q12 q19 _ 33 rfl rfl) q37 :) :); have q63 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q62) q37 :);
         have q66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q19 1 q17 33 rfl rfl) _ _ (Tropic.spot_intro q12 q19 2 q15 33 rfl rfl) (Classical.byContradiction q33) q36 (Tropic.Mag.rootMark q12 q4) :);
         have q67 := (Tropic.Mag.plus _ _ _ _ q66 _ (@Tropic.Mag.weak q12 q19 q4 q13 q15 _ (Tropic.spot_intro q12 q19 2 q15 33 rfl rfl) _ _ q64 (Classical.byContradiction q62) q37 (@Tropic.Mag.twoMark q12 q4)) :);
         have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ q64 _ _ (Tropic.spot_intro q12 q19 1 q17 33 rfl rfl) q65 q63 _ q67 q68 :); (Tropic.Mag.finish _ _ q69 :)
       exact Classical.byContradiction q70))
  refine (h.marks_Lo.inf (z.plot_clipHull hp hs z.valid_canon l).ker).le
    (z.marks_hull_roll hp hs z.valid_canon u) ?_
  rw [Rod.one_pull,stern,← z.stroke_two_four,wake,← Wind.inf,Wind.le_iff,
    ← z.berth_pad l .canon,Wind.sup,z.ghost_wind,
    inf_comm,sup_inf_assoc_of_le _ h.fourth_slits.1,inf_comm]
  exact sup_le_sup le_rfl (h.slit_layer l e r)
end Hinge

end Boat
end OAI.NumberTheory.RankCircuits.Square
