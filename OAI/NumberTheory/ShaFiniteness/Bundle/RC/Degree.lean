-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Portal

/-! Relaxation laws in realification. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open RC
open OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square
open OAI.NumberTheory.HeckeWeil.AR Stage Tower WC
set_option synthInstance.maxSize 4096

variable {G : Scale}
  {κ : HX.Sig G} {C : HX G κ}
  {κH : HX.Sig G} {H : HX G κH}
  {t : Roof G} {R : Curve C H t}
  {K : Type} [Field K] [NumberField K]
  {wt : FinPlace K → ℝ}

namespace RCPortal

variable [H.Rolls] {V : Venue K R} {W : WC wt} {P : RCPortal V W}
variable {X Y : C.Obj} {X' Y' : HPrime → H.Obj} {a : R.Bundle X X'} {b : R.Bundle Y Y'}
variable {A B : W.Bundle}

namespace Link
variable (l : P.Link a A) [W.Sound]

/-- Normalization shift (value of the unnormalized relaxation at zero). -/
def bias (l : P.Link a A) : ℝ := P.bias₀ l.toSeed

theorem lower (U) {r : ℝ} (h : G.ofReal r ≤ₐ[2] a.d U) :
    ↑(r - l.bias) ≤ A.deg (l.cold.cut U) := by
  erw [l.matchCoat.degree]
  exact P.lower₀ l.toSeed U h

theorem attain {u : A.obj.Cut} {r : ℝ} (h : A.deg u = ↑r) :
    ∃ U, l.cold.cut U = u ∧ HasSt (a.d U) (r + l.bias) := by
  apply P.attain₀ l.toSeed
  exact (l.matchCoat.degree u).symm.trans h

theorem bias_nonneg : 0 ≤ l.bias := by
  have h := l.lower ⊥ (r:=0) (by simp [St.cast_zero]; try (set_option backward.isDefEq.respectTransparency false in
                                                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                           have q3 := @Scale.instIsStrictOrderedRingR G
                                                           let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
                                                           let q5 : (Scale.R G) := max (0 - 0) 0
                                                           let q6 := Tropic.Step.zero q4
                                                           let q7 := Tropic.Op.sub q4 q5 q6
                                                           let q8 : (Tropic.Basis q4) := { base := 13, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 0 - 0) fun h => q6) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 q5 (0 - 0))
                                                             (Tropic.fork q4 3 (fun h => q5) fun h => q7)) }
                                                           have q9 := Tropic.spot_intro q4 q8 2 (Tropic.Op.sub q4 q5 (0 - 0)) 13 rfl rfl
                                                           have q10 := Tropic.Lin.radd _ _ _ _ q9 _ _ (Tropic.spot_intro q4 q8 0 (0 - 0) 13 rfl rfl) _ _ (Tropic.spot_intro q4 q8 3 q5 13 rfl rfl) (Tropic.Op.subRow q4 q5 (0 - 0))
                                                           have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q8 4 q7 13 rfl rfl) _ _ (Tropic.spot_intro q4 q8 1 q6 13 rfl rfl) _ _ (Tropic.spot_intro q4 q8 3 q5 13 rfl rfl)
                                                             (Tropic.Op.subRow q4 q5 q6)
                                                           have q12 := Tropic.Lin.rzPlus _ _ _ q10 _ (Tropic.Lin.rzNeg _ _ _ q11)
                                                           have q13 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) _ _
                                                             (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ q12
                                                           have q14 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q6)
                                                           have q15 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q4 q8 1 q6 13 rfl rfl) q14
                                                           let q18 := Tropic.Step.two q4
                                                           let q20 := Tropic.Step.one q4
                                                           have q24 := fun (q22 : Tropic.Good q4 false false q20) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q22)
                                                           have q26 := Tropic.Lin.ofGood _ _ false q5 false _ _ (Tropic.spot_intro q4 q8 1 q6 13 rfl rfl) rfl
                                                           have q30 := Tropic.checked q4 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot
                                                             (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.swap
                                                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 3)) 1))) 13 rfl rfl
                                                           have q43 := fun (q1 : @Not (@AlmostLE (Scale.R G) _ _ 2 0 0)) => have q21 := (fun (q19 : ¬Tropic.Cmp q4 q18 q20 q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q19) :);
                                                             have q25 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) q24 :); have q32 := (fun (q17 : ¬Tropic.Cmp q4 q18 q5 q7) =>
                                                             have q27 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q8 4 q7 13 rfl rfl) q17 :); have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 1)) q26
                                                             (Tropic.Pack.spot (Nat.pow 13 4)) q27 :); have q29 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q8 _ q5 _ (Tropic.Lin.rzNeg _ _ _ q11)) _ q28 :);
                                                             (Tropic.Lin.finish q4 q8 false q5 false (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q4 q8 3 q5 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                             (Nat.pow 13 1)) (Tropic.Pack.spot (Nat.pow 13 4)))) q29 0 q30 q25 :) :); have q34 := (fun (q16 : ¬Tropic.Good q4 false false (Tropic.Op.sub q4 q5 (0 - 0))) =>
                                                             Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) q25 (Tropic.Op.maxComp q4 (0 - 0) q6 q16) :); have q35 := (Tropic.Step.of_zero _ _ true
                                                             (Classical.byContradiction q34) :); have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 1)) q15 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))
                                                             (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q9 q35) :); have q37 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q13) _ q36 :); have q41 := (fun
                                                             (q38 : Tropic.Good q4 true true q7) => have q39 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxY q4 (0 - 0) q6) q38 :); (Tropic.Step.cmp_link _ _ _ _
                                                             (Classical.byContradiction q32) q25 q39 :) :); (Tropic.Lin.finish q4 q8 true q7 true (Tropic.Pack.spot (Nat.pow 13 4)) (@Tropic.spot_intro _ _ 4 _ 13 rfl rfl) (Tropic.Pack.plus
                                                                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot
                                                                                                               (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                               (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))
                                                                                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 1)))
                                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap
                                                                                                               (Tropic.Pack.spot (Nat.pow 13 2))))) q37 0 (@Tropic.checked q4 q8 _ 13 rfl rfl) q41 :)
                                                           exact Classical.byContradiction q43))
  simpa using h

theorem good {U} (h : a.d U ≼ 1) : A.Good (l.cold.cut U) := by
  have k := l.lower U (r:=sts (a.d U)) (((HasSt.ofReal G _).le (has_sts h)).mp le_rfl)
  exact ((WithBot.bot_lt_coe _).trans_le k).ne'


/-- Comparison even if source degree isn't limited below. -/
theorem bound (U) {r : ℝ} (h : A.deg (l.cold.cut U) ≤ ↑r) :
    a.d U ≤ₐ[2] G.ofReal (r + l.bias) := by
  by_contra he
  obtain ⟨c,hc,k⟩ := l.fits.upper
  have hx : a.d U ≼ 1 := by
    have := (HasSt.ofReal G (r+l.bias)).bdd
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 _
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 := Curve.Bundle.d a U
     have q5 := @Scale.instIsStrictOrderedRingR G
     let q6 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q5 }
     let q7 := Tropic.Step.two q6
     let q8 := max (q3 - c) 0
     let q9 := Tropic.Op.sub q6 q8 (q3 - c)
     let q10 := Scale.ofReal G (r + bias l)
     let q11 := q3 - q10
     let q12 := max q11 0
     let q13 := Tropic.Step.one q6
     let q14 : (Tropic.Basis q6) := { base := 25, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 q12 (Tropic.Step.zero q6)) (Tropic.fork q6 1 (fun h => Tropic.Step.zero q6) fun h => q12))
                                        (Tropic.fork q6 3 (fun h => q3 - c) (Tropic.fork q6 4 (fun h => c) fun h => q3))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q9) (Tropic.fork q6 7 (fun h => q8) fun h => Tropic.Op.sub q6 q8
       (Tropic.Step.zero q6))) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => q11) fun h => q10) (Tropic.fork q6 11 (fun h => Tropic.Op.sub q6 q12 q11) fun h => q13))) }
     have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q14 6 q9 25 rfl rfl) _ _ (Tropic.spot_intro q6 q14 3 (q3 - c) 25 rfl rfl) _ _ (Tropic.spot_intro q6 q14 7 q8 25 rfl rfl) (Tropic.Op.subRow q6 q8 (q3 - c))
     have q16 := Tropic.spot_intro q6 q14 1 (Tropic.Step.zero q6) 25 rfl rfl
     have q17 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q6 q14 8 _ 25 rfl rfl) _ _ q16 _ _ (Tropic.spot_intro q6 q14 7 q8 25 rfl rfl) (Tropic.Op.subRow q6 q8 (Tropic.Step.zero q6))
     have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q17
     have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 3 _ 25 rfl rfl) c _ (@Tropic.spot_intro q6 _ 4 c 25 rfl rfl) q3 _ (@Tropic.spot_intro q6 _ 5 q3 25 rfl rfl) (@Tropic.Op.subRow q6 q3 c)) _ q18
     have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 11 _ 25 rfl rfl) q11 _ (@Tropic.spot_intro q6 q14 9 q11 25 rfl rfl) q12 _ (@Tropic.spot_intro q6 q14 2 q12 25 rfl rfl)
       (@Tropic.Op.subRow q6 q12 q11)) _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 0 _ 25 rfl rfl) _ _ q16 q12 _ (@Tropic.spot_intro q6 q14 2 q12 25 rfl rfl) (@Tropic.Op.subRow q6 q12 _)))
     have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 q11 _ (@Tropic.spot_intro q6 q14 9 q11 25 rfl rfl) q10 _ (@Tropic.spot_intro q6 q14 10 q10 25 rfl rfl) q3 _
       (@Tropic.spot_intro q6 q14 5 q3 25 rfl rfl) (@Tropic.Op.subRow q6 q3 q10))) _ q20
     have q22 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q21)
     have q25 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q13 q8) (@Iff.refl _) (k U)
     have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 _ _ (Tropic.spot_intro q6 q14 3 (q3 - c) 25 rfl rfl) c _ (Tropic.spot_intro q6 q14 4 c 25 rfl rfl) q3 _ (Tropic.spot_intro q6 q14 5 q3 25 rfl rfl)
       (@Tropic.Op.subRow q6 q3 c))) _ q15
     have q34 := Tropic.Lin.ofZero _ _ false q3 _ q32
     have q49 := Tropic.spot_intro q6 q14 8 (Tropic.Op.sub q6 q8 (Tropic.Step.zero q6)) 25 rfl rfl
     have q62 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q6 q14 0 _ 25 rfl rfl) (Tropic.Op.maxY q6 q11 (Tropic.Step.zero q6))
     have q74 := Tropic.spot_intro q6 q14 0 (Tropic.Op.sub q6 q12 (Tropic.Step.zero q6)) 25 rfl rfl
     have q75 := Tropic.Lin.ofGood _ _ false q12 true _ _ q16 rfl
     have q78 := Tropic.Lin.ofZero _ _ false q12 _ (@Tropic.Lin.radd q6 q14 _ _ q74 _ _ q16 q12 _ (@Tropic.spot_intro q6 q14 2 q12 25 rfl rfl) (@Tropic.Op.subRow q6 q12 _))
     have q81 := fun (q79 : ¬Tropic.Cmp q6 q7 q13 q12) => @Iff.mp _ (¬¬Grow 2 1 q12) (@Iff.refl _) he (@Iff.mpr _ _ (@Iff.refl _) q79)
     have q82 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q81) (Tropic.Step.cmp_z _ _ _ _ q25)
     have q84 := fun (q1 : ¬Grow 2 q3 1) => have q30 := (fun (q24 : Tropic.Cmp q6 q7 q3 c) => have q26 := (Tropic.Step.cmp_link _ _ _ _ q24 (Tropic.Step.cmp_z q6 q7 q3 q13 q1) :); have q27 := (Tropic.Mag.weak _ _ _ q7 _ _
       (Tropic.spot_intro q6 q14 4 c 25 rfl rfl) _ _ (Tropic.spot_intro q6 q14 12 q13 25 rfl rfl) hc q26 (Tropic.Mag.rootMark q6 q7) :); have q28 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 5 q3 25 rfl rfl) _ _
       (Tropic.spot_intro q6 q14 4 c 25 rfl rfl) q24 (Tropic.Step.cmp_z q6 q7 q3 q13 q1) (Tropic.Mag.rootMark q6 q7) :); have q29 := (Tropic.Mag.forceOut _ _ _ q7 _ _ (Tropic.spot_intro q6 q14 12 q13 25 rfl rfl) _ _
       (Tropic.spot_intro q6 q14 5 q3 25 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q25) _ (Tropic.Mag.plus _ _ _ _ q27 _ q28) (@Tropic.checked q6 q14 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q29 :) :);
       have q33 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q14 4 c 25 rfl rfl) q30 :); have q35 := (Tropic.Lin.plus _ _ _ _ _ q34 (Tropic.Pack.spot (Nat.pow 25 4)) q33 :); have q38 := (fun
       (q36 : Tropic.Cmp q6 q7 q3 q8) => have q37 := (Tropic.Mag.forceOut _ _ _ q7 _ _ (Tropic.spot_intro q6 q14 12 q13 25 rfl rfl) _ _ (Tropic.spot_intro q6 q14 5 q3 25 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q25) _
       (@Tropic.Mag.plus q6 q14 q7 _ (@Tropic.Mag.strong q6 q14 q7 q7 q8 _ (Tropic.spot_intro q6 q14 7 q8 25 rfl rfl) q13 _ (Tropic.spot_intro q6 q14 12 q13 25 rfl rfl) q25 (@Tropic.Step.cmp_link q6 q7 q3 q8 q36
       (Tropic.Step.cmp_z q6 q7 q3 q13 q1))) _ (@Tropic.Mag.weak q6 q14 q7 q7 q3 _ (Tropic.spot_intro q6 q14 5 q3 25 rfl rfl) q8 _ (Tropic.spot_intro q6 q14 7 q8 25 rfl rfl) q36 (Tropic.Step.cmp_z q6 q7 q3 q13 q1)
       (Tropic.Mag.rootMark q6 q7))) (@Tropic.checked q6 q14 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q37 :) :); have q39 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q14 7 q8 25 rfl rfl) q38 :); have q43 := (fun
       (q31 : ¬Tropic.Cmp q6 q7 q3 q9) => have q40 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q14 6 q9 25 rfl rfl) q31 :); have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 7)) q39 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 25 6))) q40 :); (Tropic.Lin.finish q6 q14 false q3 false (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.spot_intro q6 q14 5 q3 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6))
       (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))))) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))))
       (Tropic.Lin.plus _ _ _ _ _ q35 _ q41) 0 (@Tropic.checked q6 q14 _ 25 rfl rfl) (Tropic.Step.cmp_z q6 q7 q3 q13 q1) :) :); have q44 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43)
       (Tropic.Step.cmp_z q6 q7 q3 q13 q1) :); have q47 := (fun (q23 : Tropic.Promo q6 true q9 c) => have q45 := (Tropic.Step.cmp_link _ q7 _ _ (Tropic.Step.promo_cmp _ _ _ _ q23) q44 :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q6 q14 4 c 25 rfl rfl) _ _ (Tropic.spot_intro q6 q14 5 q3 25 rfl rfl) q30 q45 _ (@Tropic.Mag.plus q6 q14 q7 _ (@Tropic.Mag.weak q6 q14 q7 q7 q3 _ (Tropic.spot_intro q6 q14 5 q3 25 rfl rfl) q9 _
       (Tropic.spot_intro q6 q14 6 q9 25 rfl rfl) (Classical.byContradiction q43) (Tropic.Step.cmp_z q6 q7 q3 q13 q1) (Tropic.Mag.rootMark q6 q7)) _ (@Tropic.Mag.weak q6 q14 q7 q7 q9 _ (Tropic.spot_intro q6 q14 6 q9 25 rfl rfl) c _
       (Tropic.spot_intro q6 q14 4 c 25 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q23) q44 (Tropic.Mag.rootMark q6 q7))) (@Tropic.checked q6 q14 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q46 :) :);
       have q48 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q14 4 c 25 rfl rfl) q47 :); have q50 := (Tropic.Op.maxComp q6 (q3 - c) (Tropic.Step.zero q6) q44 :); have q51 := (Tropic.Step.of_zero _ (Tropic.Op.sub q6 q8
       (Tropic.Step.zero q6)) true q50 :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) q48 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q49 q51) :);
       have q56 := (fun (q54 : Tropic.Cmp q6 q7 q3 q10) => have q55 := (Tropic.Mag.forceOut _ _ _ q7 _ _ (Tropic.spot_intro q6 q14 12 q13 25 rfl rfl) _ _ (Tropic.spot_intro q6 q14 5 q3 25 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q25) _
       (@Tropic.Mag.plus q6 q14 q7 _ (@Tropic.Mag.weak q6 q14 q7 q7 q10 _ (Tropic.spot_intro q6 q14 10 q10 25 rfl rfl) q13 _ (Tropic.spot_intro q6 q14 12 q13 25 rfl rfl) this (@Tropic.Step.cmp_link q6 q7 q3 q10 q54
       (Tropic.Step.cmp_z q6 q7 q3 q13 q1)) (Tropic.Mag.rootMark q6 q7)) _ (@Tropic.Mag.weak q6 q14 q7 q7 q3 _ (Tropic.spot_intro q6 q14 5 q3 25 rfl rfl) q10 _ (Tropic.spot_intro q6 q14 10 q10 25 rfl rfl) q54
       (Tropic.Step.cmp_z q6 q7 q3 q13 q1) (Tropic.Mag.rootMark q6 q7))) (@Tropic.checked q6 q14 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q55 :) :); have q59 := (fun (q53 : Tropic.Promo q6 false q9 q10) =>
       have q57 := (Tropic.Step.cmp_link _ q7 _ _ (Tropic.Step.promo_cmp _ _ _ _ q53) q44 :); have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q14 10 q10 25 rfl rfl) _ _ (Tropic.spot_intro q6 q14 5 q3 25 rfl rfl) q56 q57 _
       (@Tropic.Mag.plus q6 q14 q7 _ (@Tropic.Mag.weak q6 q14 q7 q7 q3 _ (Tropic.spot_intro q6 q14 5 q3 25 rfl rfl) q9 _ (Tropic.spot_intro q6 q14 6 q9 25 rfl rfl) (Classical.byContradiction q43) (Tropic.Step.cmp_z q6 q7 q3 q13 q1)
       (Tropic.Mag.rootMark q6 q7)) _ (@Tropic.Mag.weak q6 q14 q7 q7 q9 _ (Tropic.spot_intro q6 q14 6 q9 25 rfl rfl) q10 _ (Tropic.spot_intro q6 q14 10 q10 25 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q53) q44 (Tropic.Mag.rootMark q6 q7)))
       (@Tropic.checked q6 q14 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q58 :) :); have q60 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q14 10 q10 25 rfl rfl) q59 :); have q69 := (fun (q66 : Tropic.Good q6 true true q9) =>
       have q67 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxX q6 (q3 - c) (Tropic.Step.zero q6)) q66 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) (Tropic.Step.cmp_z q6 q7 q3 q13 q1) q67 :) :); have q71 := (fun
       (q4 : ¬Tropic.Cmp q6 q7 q9 (Tropic.Op.sub q6 q12 q11)) => have q61 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q6 q14 11 _ 25 rfl rfl) q4 :); have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 25 11))) q61 (Tropic.Pack.spot (Nat.pow 25 0)) q62 :); have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 10)) q60 _ q63 :); have q65 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.plus _ _ _ _ _ q22 _ q52) _ q64 :); (Tropic.Lin.finish q6 q14 true q9 true (Tropic.Pack.spot (Nat.pow 25 6)) (@Tropic.spot_intro q6 _ 6 q9 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot
       (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 25 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.spot (Nat.pow 25 0))))) q65 0
       (@Tropic.checked q6 q14 _ 25 rfl rfl) q69 :) :); have q72 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q71) q44 :); have q73 := (Tropic.Op.maxComp q6 q11 (Tropic.Step.zero q6) q72 :);
       have q76 := (Tropic.Lin.ofGood q6 q14 false q12 true (Tropic.Op.sub q6 q12 (Tropic.Step.zero q6)) (Tropic.Pack.spot (Nat.pow 25 0)) q74 q73 :); have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 25 1))) q75 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) q76 :); (Tropic.Lin.finish q6 q14 false q12 true (Tropic.Pack.spot (Nat.pow 25 2)) (@Tropic.spot_intro _ _ 2 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))
                                                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))))
                                                                                            (Tropic.Lin.plus _ _ _ _ _ q78 _ q77) 0 (@Tropic.checked q6 q14 _ 25 rfl rfl) q82 :)
     exact Classical.byContradiction q84)
  have hs := has_sts hx
  have e := WithBot.coe_le_coe.mp ((l.lower U ((HasSt.le (HasSt.ofReal G _) hs).mp le_rfl)).trans h)
  exact he ((hs.le (HasSt.ofReal G _)).mp (sub_le_iff_le_add.mp e))

theorem mass_lower : a.vol ≤ₐ[2] G.ofReal (A.mass + l.bias) :=
  l.bound ⊤ (by simp [A.deg_top])

/-- Comparison when dropping negligible colength has no bonus
(e.g., finite uniform lower quotient slope). -/
theorem mass_exact
    (h : ∀ U : X.Sub, U.dim =ₐ[2] X.dim → a.d U ≤ₐ[2] a.vol) :
    HasSt (a.vol) (A.mass + l.bias) := by
  obtain ⟨U,e,k⟩ := l.attain A.deg_top
  have t := h U (((l.cold.st_len U).eq l.cold.st_vol).mp (by rw [e]; rfl))
  exact k.of_approx (by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4 qi5
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 := Curve.Bundle.vol a
     let q4 := Curve.Bundle.d a U
     have q6 := @Scale.instIsStrictOrderedRingR G
     let q7 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q6 }
     let q8 := Tropic.Step.two q7
     let q9 := q3 - q4
     let q10 := q4 - EmbedStd.up (Bundle.mass A + bias l)
     let q14 := q3 - Scale.ofReal G (Bundle.mass A + bias l)
     let q15 := max q14 0
     let q16 := Tropic.Op.sub q7 q15 q14
     let q17 : (Tropic.Basis q7) := { base := 29, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q9) (Tropic.fork q7 2 (fun h => q16) fun h => Tropic.Step.one q7)) (Tropic.fork q7 5
                                        (Tropic.fork q7 4 (fun h => q4 - q3) fun h => q3) (Tropic.fork q7 6 (fun h => q4) fun h => Tropic.Op.sub q7 (max (q4 - q3) 0) (q4 - q3)))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8
       (fun h => max (q4 - q3) 0) fun h => EmbedStd.up (Bundle.mass A + bias l)) (Tropic.fork q7 10 (fun h => q14) fun h => Scale.ofReal G (Bundle.mass A + bias l))) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q15) fun h =>
       Tropic.Op.sub q7 q15 (Tropic.Step.zero q7)) (Tropic.fork q7 14 (fun h => Tropic.Step.zero q7) fun h => Tropic.Op.sub q7 (EmbedStd.up (Bundle.mass A + bias l)) (Scale.ofReal G (Bundle.mass A + bias l))))) }
     have q18 := Tropic.spot_intro q7 q17 3 (Tropic.Step.one q7) 29 rfl rfl
     have q19 := @mass_lower G κ C κH H qi1 R _ _ qi3 _ qi4 V _ P X X' a A l qi5
     have q20 := @Iff.mp _ (¬Tropic.Cmp q7 q8 (Tropic.Step.one q7) q15) (@Iff.refl _) q19
     have q23 := @Iff.mp _ (¬Tropic.Cmp q7 q8 (Tropic.Step.one q7) q10) (@Iff.refl _) k
     have q24 := Tropic.checked q7 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))))) 29 rfl rfl
     have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q17 _ (@Tropic.Lin.radd q7 q17 _ _ (@Tropic.spot_intro q7 q17 7 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 4 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 8 _ 29 rfl rfl)
       (@Tropic.Op.subRow q7 _ _))) _ (@Tropic.Lin.rzNeg q7 q17 _ (@Tropic.Lin.radd q7 q17 q10 _ (Tropic.spot_intro q7 q17 0 q10 29 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 9 _ 29 rfl rfl) q4 _ (@Tropic.spot_intro q7 q17 6 q4 29 rfl rfl)
       (@Tropic.Op.subRow q7 q4 _)))
     have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q17 _ _ (@Tropic.spot_intro q7 q17 4 _ 29 rfl rfl) q3 _ (@Tropic.spot_intro q7 q17 5 q3 29 rfl rfl) q4 _ (@Tropic.spot_intro q7 q17 6 q4 29 rfl rfl)
       (@Tropic.Op.subRow q7 q4 q3)) _ q28
     have q30 := Tropic.spot_intro q7 q17 11 (Scale.ofReal G (Bundle.mass A + bias l)) 29 rfl rfl
     have q31 := Tropic.Op.subRow q7 q3 (Scale.ofReal G (Bundle.mass A + bias l))
     have q32 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q17 10 q14 29 rfl rfl) _ _ q30 _ _ (Tropic.spot_intro q7 q17 5 q3 29 rfl rfl) q31
     have q33 := Tropic.Lin.rzPlus _ _ _ q32 _ (@Tropic.Lin.rzNeg q7 q17 _ (@Tropic.Lin.radd q7 q17 q16 _ (Tropic.spot_intro q7 q17 2 q16 29 rfl rfl) q14 _ (Tropic.spot_intro q7 q17 10 q14 29 rfl rfl) q15 _
       (@Tropic.spot_intro q7 q17 12 q15 29 rfl rfl) (@Tropic.Op.subRow q7 q15 q14)))
     have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q17 _ _ (@Tropic.spot_intro q7 q17 13 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 14 _ 29 rfl rfl) q15 _ (@Tropic.spot_intro q7 q17 12 q15 29 rfl rfl)
       (@Tropic.Op.subRow q7 q15 _)) _ (@Tropic.Lin.rzNeg q7 q17 _ (@Tropic.Lin.radd q7 q17 _ _ (@Tropic.spot_intro q7 q17 15 _ 29 rfl rfl) _ _ q30 _ _ (@Tropic.spot_intro q7 q17 9 _ 29 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
     have q35 := Tropic.Lin.rzPlus _ _ _ q29 _ (Tropic.Lin.rzPlus _ _ _ q33 _ q34)
     have q36 := Tropic.spot_intro q7 q17 14 (Tropic.Step.zero q7) 29 rfl rfl
     have q37 := Tropic.Step.of_zero _ _ true (@Eq.refl (Scale.R G) (Tropic.Step.zero q7))
     have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q17 _ (@Tropic.Lin.radd q7 q17 q9 _ (Tropic.spot_intro q7 q17 1 q9 29 rfl rfl) q4 _ (@Tropic.spot_intro q7 q17 6 q4 29 rfl rfl) q3 _ (Tropic.spot_intro q7 q17 5 q3 29 rfl rfl)
       (@Tropic.Op.subRow q7 q3 q4))) _ (@Tropic.Lin.rzNeg q7 q17 _ (@Tropic.Lin.radd q7 q17 q10 _ (Tropic.spot_intro q7 q17 0 q10 29 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 9 _ 29 rfl rfl) q4 _ (@Tropic.spot_intro q7 q17 6 q4 29 rfl rfl)
       (@Tropic.Op.subRow q7 q4 _)))
     have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q17 _ (@Tropic.Lin.radd q7 q17 q16 _ (Tropic.spot_intro q7 q17 2 q16 29 rfl rfl) q14 _ (Tropic.spot_intro q7 q17 10 q14 29 rfl rfl) q15 _
       (@Tropic.spot_intro q7 q17 12 q15 29 rfl rfl) (@Tropic.Op.subRow q7 q15 q14))) _ (@Tropic.Lin.rzNeg q7 q17 _ (@Tropic.Lin.radd q7 q17 _ _ (@Tropic.spot_intro q7 q17 15 _ 29 rfl rfl) _ _ q30 _ _
       (@Tropic.spot_intro q7 q17 9 _ 29 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
     have q42 := Tropic.Lin.rzPlus _ _ _ q40 _ (Tropic.Lin.rzPlus _ _ _ q32 _ q41)
     have q44 := Tropic.Lin.ofZero _ _ false q9 _ q42
     have q51 := Tropic.spot_intro q7 q17 15 (Tropic.Op.sub q7 (EmbedStd.up (Bundle.mass A + bias l)) (Scale.ofReal G (Bundle.mass A + bias l))) 29 rfl rfl
     have q52 := Tropic.Op.eqSub q7 (EmbedStd.up (Bundle.mass A + bias l)) (Scale.ofReal G (Bundle.mass A + bias l))
     have q53 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 (EmbedStd.up (Bundle.mass A + bias l)) (Scale.ofReal G (Bundle.mass A + bias l)))) q52 (EmbedStd.residue G (Bundle.mass A + bias l))
     have q54 := Tropic.Lin.ofGood q7 q17 false q9 false (Tropic.Op.sub q7 (EmbedStd.up (Bundle.mass A + bias l)) (Scale.ofReal G (Bundle.mass A + bias l))) (Tropic.Pack.spot (Nat.pow 29 15)) q51 q53
     have q62 := Tropic.spot_intro q7 q17 8 (max (q4 - q3) 0) 29 rfl rfl
     have q63 := @Iff.mp _ (¬Tropic.Cmp q7 q8 (Tropic.Step.one q7) (max (q4 - q3) 0)) (@Iff.refl _) t
     have q64 := Tropic.checked q7 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))))) 29 rfl rfl
     have q71 := Tropic.Lin.ofGood _ _ true q16 false _ _ (@Tropic.spot_intro q7 q17 7 _ 29 rfl rfl) (@Tropic.Op.maxX q7 _ _)
     have q73 := Tropic.spot_intro q7 q17 13 (Tropic.Op.sub q7 q15 (Tropic.Step.zero q7)) 29 rfl rfl
     have q76 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ q51 (Tropic.Step.of_zero _ _ false q53)
     have q88 := Tropic.checked q7 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))))) 29 rfl rfl
     have q90 := fun (q1 : ¬AlmostEq 2 q3 q4) => have q12 := (fun (q11 : ¬Tropic.Cmp q7 q8 (Tropic.Step.one q7) q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q11) :); have q13 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q12)
       (@Tropic.Step.cmp_z q7 q8 _ _ (@Iff.mp _ _ (@Iff.refl _) (@mass_lower G κ C κH H qi1 R K _ qi3 wt _ V W P X X' a A l qi5))) :); have q21 := (Tropic.Mag.weak _ _ _ _ _ _ q18 _ _ (Tropic.spot_intro q7 q17 1 q9 29 rfl rfl)
       (Classical.byContradiction q12) (Tropic.Step.cmp_z _ _ _ _ q20) (Tropic.Mag.rootMark q7 q8) :); have q26 := (fun (q5 : Tropic.Cmp q7 q8 q9 q10) => have q22 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q7 q17 1 q9 29 rfl rfl) _ _ (Tropic.spot_intro q7 q17 0 q10 29 rfl rfl) q5 q13 (Tropic.Mag.rootMark q7 q8) :); have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q17 0 q10 29 rfl rfl) _ _ q18 q23
       (Tropic.Step.cmp_link _ _ _ _ q5 q13) _ (Tropic.Mag.plus _ _ _ _ q21 _ q22) q24 :); (Tropic.Mag.finish _ _ q25 :) :); have q43 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q17 0 q10 29 rfl rfl) q26 :);
       have q45 := (Tropic.Lin.plus _ _ _ _ _ q44 (Tropic.Pack.spot (Nat.pow 29 0)) q43 :); have q48 := (fun (q46 : Tropic.Cmp q7 q8 q9 q15) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q7 q17 q8 q8 q15 _
       (Tropic.spot_intro q7 q17 12 q15 29 rfl rfl) _ _ q18 q20 (@Tropic.Step.cmp_link q7 q8 q9 q15 q46 q13) _ (@Tropic.Mag.plus q7 q17 q8 _ q21 _ (@Tropic.Mag.weak q7 q17 q8 q8 q9 _ (Tropic.spot_intro q7 q17 1 q9 29 rfl rfl) q15 _
       (Tropic.spot_intro q7 q17 12 q15 29 rfl rfl) q46 q13 (Tropic.Mag.rootMark q7 q8))) (@Tropic.checked q7 q17 _ 29 rfl rfl)) :); have q49 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q17 12 q15 29 rfl rfl) q48 :);
       have q58 := (fun (q39 : ¬Tropic.Cmp q7 q8 q9 q16) => have q50 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q17 2 q16 29 rfl rfl) q39 :); have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 2)) q50
       (Tropic.Pack.spot (Nat.pow 29 15)) q54 :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) q49 _ q55 :); (Tropic.Lin.finish q7 q17 false q9 true (Tropic.Pack.spot (Nat.pow 29 1))
       (Tropic.spot_intro q7 q17 1 q9 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.spot
       (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5)))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 29 15)) (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9)))))))) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.spot (Nat.pow 29 15))))) (Tropic.Lin.plus _ _ _ _ _ q45 _ q56) 0 (@Tropic.checked q7 q17 _ 29 rfl rfl) q13 :) :);
       have q59 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q58) q13 :); have q66 := (fun (q38 : Tropic.Promo q7 true q16 (max (q4 - q3) 0)) => have q60 := (Tropic.Step.cmp_link _ q8 _ _
       (@Tropic.Step.promo_cmp q7 q16 _ _ q38) q59 :); have q61 := (Tropic.Mag.plus _ _ _ _ q21 _ (@Tropic.Mag.plus q7 q17 q8 _ (@Tropic.Mag.weak q7 q17 q8 q8 q9 _ (Tropic.spot_intro q7 q17 1 q9 29 rfl rfl) q16 _
       (Tropic.spot_intro q7 q17 2 q16 29 rfl rfl) (Classical.byContradiction q58) q13 (Tropic.Mag.rootMark q7 q8)) _ (@Tropic.Mag.weak q7 q17 q8 q8 q16 _ (Tropic.spot_intro q7 q17 2 q16 29 rfl rfl) _ _
       (@Tropic.spot_intro q7 q17 8 _ 29 rfl rfl) (@Tropic.Step.promo_cmp q7 q16 _ _ q38) q59 (Tropic.Mag.rootMark q7 q8))) :); have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ q62 _ _ q18 q63 q60 _ q61 q64 :); (Tropic.Mag.finish _ _ q65 :) :);
       have q67 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q7 q17 8 _ 29 rfl rfl) q66 :); have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q36 q37)
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) q67 :); have q69 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q35) _ q68 :); have q74 := (Tropic.Op.maxComp q7 q14 (Tropic.Step.zero q7) q59 :);
       have q75 := (Tropic.Step.of_zero _ (Tropic.Op.sub q7 q15 (Tropic.Step.zero q7)) true q74 :); have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q73 q75)
       (Tropic.Pack.spot (Nat.pow 29 15)) q76 :); have q82 := (fun (q79 : Tropic.Good q7 true true q16) => have q80 := (Tropic.Step.sign_zero _ q16 (Tropic.Op.maxX q7 q14 (Tropic.Step.zero q7)) q79 :); (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q58) q13 q80 :) :); have q84 := (fun (q27 : ¬Tropic.Promo q7 false q16 q10) => have q70 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q17 0 q10 29 rfl rfl) q27 :);
       have q72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 7)) q71 (Tropic.Pack.spot (Nat.pow 29 0)) q70 :); have q78 := (Tropic.Lin.plus _ _ _ _ _ q69 _ (Tropic.Lin.plus _ _ _ _ _ q72 _ q77) :);
       (Tropic.Lin.finish q7 q17 true q16 true (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro q7 q17 2 q16 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7))
       (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12)))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot (Nat.pow 29 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 29 15)) (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.spot
       (Nat.pow 29 15))))) q78 0 (@Tropic.checked q7 q17 _ 29 rfl rfl) q82 :) :); have q85 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q84) :); have q86 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q7 q17 1 q9 29 rfl rfl) _ _ (Tropic.spot_intro q7 q17 2 q16 29 rfl rfl) (Classical.byContradiction q58) q13 (Tropic.Mag.rootMark q7 q8) :); have q87 := (Tropic.Mag.weak _ _ _ q8 _ _
       (Tropic.spot_intro q7 q17 2 q16 29 rfl rfl) _ _ (Tropic.spot_intro q7 q17 0 q10 29 rfl rfl) q85 q59 (Tropic.Mag.rootMark q7 q8) :); have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q17 0 q10 29 rfl rfl) _ _
       (Tropic.spot_intro q7 q17 1 q9 29 rfl rfl) q26 (Tropic.Step.cmp_link _ q8 _ _ q85 q59) _ (Tropic.Mag.plus _ _ _ _ q86 _ q87) q88 :); (Tropic.Mag.finish _ _ q89 :)
     exact Classical.byContradiction q90))


theorem bias_zero (h : ∀ U, a.d U ≤ₐ[2] (0 : G.R)) : l.bias = 0 := by
  obtain ⟨U,_,k⟩ := l.attain (u:=⊥) (r:=0) (by simp)
  rw [zero_add] at k
  exact le_antisymm ((k.le HasSt.zero).mpr (h U)) l.bias_nonneg

include l in
theorem deg_nonpos (h : ∀ U, a.d U ≤ₐ[2] (0 : G.R)) (u) : A.deg u ≤ 0 := by
  by_contra! hp
  lift (A.deg u) to ℝ using (bot_le.trans_lt hp).ne' with r e
  obtain ⟨U,_,k⟩ := l.attain e.symm
  rw [l.bias_zero h, add_zero] at k
  exact hp.not_ge (WithBot.coe_le_coe.mpr ((k.le HasSt.zero).mpr (h U)))

theorem neutral (h : ∀ U, a.d U ≤ₐ[2] (0 : G.R)) {U} (k : (0:G.R) ≤ₐ[2] a.d U) :
    A.Neutral (l.cold.cut U) :=
  le_antisymm (l.deg_nonpos h _) (by
    simpa [l.bias_zero h] using l.lower U (r:=0) (by simpa))

include l in
theorem semistable (h : ∀ U, a.d U ≤ₐ[2] (0 : G.R)) (k : (0:G.R) ≤ₐ[2] a.vol) :
    A.Semistable :=
  ⟨by simpa only [l.cold.cut_top] using l.neutral h (U:=⊤) k,l.deg_nonpos h⟩

end OAI.NumberTheory.ShaFiniteness.RCPortal.Link
