-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.WC.Clip

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj
open scoped HX.Sizes

set_option synthInstance.maxSize 4096

namespace Curve.Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t t' : Roof G} {W : Curve C H t} {W' : Curve C H t'}
  {X : C.Obj} {X' X'' : HPrime → H.Obj}

/-- Passing to a label with controlled mark difference. -/
structure Tilt (a : W.Bundle X X') (b : W'.Bundle X X'') : Prop where
  same_h : t'.h = t.h
  same_r : t'.r = t.r
  mod_gap (U : X.Sub) : t.r.Mod (b.mark U - a.mark U)
  cont {U V : X.Sub} : t.r.Tiny (U.delta V) →
    b.mark U - a.mark U =ₐ[t.r.v] b.mark V - a.mark V

namespace Tilt

variable {a : W.Bundle X X'} {b : W'.Bundle X X''} (h : a.Tilt b)
include h

theorem symm : b.Tilt a where
  same_h := h.same_h.symm
  same_r := h.same_r.symm
  mod_gap U := by rw [h.same_r]; (set_option backward.isDefEq.respectTransparency false in
                                  let q2 := Scale.R.val (mark a U) - Scale.R.val (mark b U)
                                  have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                  have q7 := fun (q3 : Tropic.Good q5 false false (Tropic.Step.one q5)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                  have q9 := Tropic.Op.subRow q5 (Scale.R.val (mark a U)) (Scale.R.val (mark b U))
                                  have q10 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => Scale.R.val (mark b U) - Scale.R.val
                                    (mark a U)) (Tropic.fork q5 3 (fun h => Scale.R.val (mark b U)) fun h => Scale.R.val (mark a U))) }) 1 q2 9 rfl rfl
                                  have q11 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => Scale.R.val (mark b U) - Scale.R.val
                                    (mark a U)) (Tropic.fork q5 3 (fun h => Scale.R.val (mark b U)) fun h => Scale.R.val (mark a U))) }) 3 (Scale.R.val (mark b U)) 9 rfl rfl
                                  have q12 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => Scale.R.val (mark b U) - Scale.R.val
                                    (mark a U)) (Tropic.fork q5 3 (fun h => Scale.R.val (mark b U)) fun h => Scale.R.val (mark a U))) }) 4 (Scale.R.val (mark a U)) 9 rfl rfl
                                  have q13 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 q9)
                                  have q14 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 2 _ 9 rfl rfl) _ _ q12 _ _ q11 (@Tropic.Op.subRow q5 _ _))
                                  have q15 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzPlus _ _ _ q13 _ q14)
                                  have q16 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => Scale.R.val (mark b U) - Scale.R.val
                                    (mark a U)) (Tropic.fork q5 3 (fun h => Scale.R.val (mark b U)) fun h => Scale.R.val (mark a U))) }) 2 (Scale.R.val (mark b U) - Scale.R.val (mark a U)) 9 rfl rfl
                                  have q22 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => Scale.R.val (mark b U) - Scale.R.val
                                    (mark a U)) (Tropic.fork q5 3 (fun h => Scale.R.val (mark b U)) fun h => Scale.R.val (mark a U))) }) 0 (Tropic.Step.one q5) 9 rfl rfl
                                  have q25 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => Scale.R.val (mark b U) - Scale.R.val (mark a U))
                                    (Tropic.fork q5 3 (fun h => Scale.R.val (mark b U)) fun h => Scale.R.val (mark a U))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))))) 9 rfl rfl
                                  have q27 := fun (q1 : ¬Scale.Mod t.r q2) => have q18 := (Tropic.Step.cmp_z q5 (Scale.v t.r) q2 (Tropic.Step.one q5) q1 :); have q20 := (fun (q8 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 (Scale.R.val
                                    (mark b U) - Scale.R.val (mark a U))) => have q17 := (Tropic.Lin.plus _ _ _ _ _ q15 (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q16 q8) :); (Tropic.Lin.finish q5
                                    ({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => Scale.R.val (mark b U) - Scale.R.val (mark a U)) (Tropic.fork q5 3 (fun h =>
                                    Scale.R.val (mark b U)) fun h => Scale.R.val (mark a U))) }) false q2 true (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))))) (Tropic.Pack.spot (Nat.pow 9 2))) q17 0
                                    (@Tropic.checked q5 _ _ 9 rfl rfl) q18 :) :); have q21 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) q18 :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q16 _ _ q22 (mod_gap h U) q21
                                    (Tropic.Mag.rootMark q5 (Scale.v t.r)) :); have q24 := (Tropic.Mag.plus _ _ _ _ q23 _ (@Tropic.Mag.weak q5 _ _ _ q2 _ q10 _ _ q16 (Classical.byContradiction q20) q18 (@Tropic.Mag.twoMark q5 _)) :);
                                    have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q10 q1 q7 _ q24 q25 :); (Tropic.Mag.finish _ _ q26 :)
                                  exact Classical.byContradiction q27)
  cont := by rw [h.same_r]; intros _ _ e; (set_option backward.isDefEq.respectTransparency false in
                                           rename_i qi1 qi2
                                           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                           let q5 := Scale.R.val (mark a qi1) - Scale.R.val (mark b qi1) - (Scale.R.val (mark a qi2) - Scale.R.val (mark b qi2))
                                           have q6 := Tropic.Op.subRow q4 (Scale.R.val (mark a qi2)) (Scale.R.val (mark b qi2))
                                           have q7 := Tropic.spot_intro q4 ({ base := 21, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val (mark b qi1) - Scale.R.val (mark a qi1) - (Scale.R.val
                                                                                (mark b qi2) - Scale.R.val (mark a qi2))) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q5) (Tropic.fork q4 3 (fun h => Scale.R.val
                                                                                (mark a qi1) - Scale.R.val (mark b qi1)) fun h => Scale.R.val (mark b qi1)))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Scale.R.val (mark a qi1))
                                             (Tropic.fork q4 6 (fun h => Scale.R.val (mark a qi2) - Scale.R.val (mark b qi2)) fun h => Scale.R.val (mark b qi2))) (Tropic.fork q4 8 (fun h => Scale.R.val (mark a qi2)) (Tropic.fork q4 9
                                             (fun h => Scale.R.val (mark b qi1) - Scale.R.val (mark a qi1)) fun h => Scale.R.val (mark b qi2) - Scale.R.val (mark a qi2)))) }) 6 (Scale.R.val (mark a qi2) - Scale.R.val
                                             (mark b qi2)) 21 rfl rfl
                                           have q8 := Tropic.spot_intro q4 ({ base := 21, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val (mark b qi1) - Scale.R.val (mark a qi1) - (Scale.R.val
                                                                                (mark b qi2) - Scale.R.val (mark a qi2))) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q5) (Tropic.fork q4 3 (fun h => Scale.R.val
                                                                                (mark a qi1) - Scale.R.val (mark b qi1)) fun h => Scale.R.val (mark b qi1)))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Scale.R.val (mark a qi1))
                                             (Tropic.fork q4 6 (fun h => Scale.R.val (mark a qi2) - Scale.R.val (mark b qi2)) fun h => Scale.R.val (mark b qi2))) (Tropic.fork q4 8 (fun h => Scale.R.val (mark a qi2)) (Tropic.fork q4 9
                                             (fun h => Scale.R.val (mark b qi1) - Scale.R.val (mark a qi1)) fun h => Scale.R.val (mark b qi2) - Scale.R.val (mark a qi2)))) }) 7 (Scale.R.val (mark b qi2)) 21 rfl rfl
                                           have q9 := Tropic.spot_intro q4 ({ base := 21, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val (mark b qi1) - Scale.R.val (mark a qi1) - (Scale.R.val
                                                                                (mark b qi2) - Scale.R.val (mark a qi2))) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q5) (Tropic.fork q4 3 (fun h => Scale.R.val
                                                                                (mark a qi1) - Scale.R.val (mark b qi1)) fun h => Scale.R.val (mark b qi1)))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Scale.R.val (mark a qi1))
                                             (Tropic.fork q4 6 (fun h => Scale.R.val (mark a qi2) - Scale.R.val (mark b qi2)) fun h => Scale.R.val (mark b qi2))) (Tropic.fork q4 8 (fun h => Scale.R.val (mark a qi2)) (Tropic.fork q4 9
                                             (fun h => Scale.R.val (mark b qi1) - Scale.R.val (mark a qi1)) fun h => Scale.R.val (mark b qi2) - Scale.R.val (mark a qi2)))) }) 8 (Scale.R.val (mark a qi2)) 21 rfl rfl
                                           have q10 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 q6)
                                           have q11 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 _ 2 q5 21 rfl rfl) _ _ q7 _ _ (@Tropic.spot_intro q4 _ 3 _ 21 rfl rfl) (@Tropic.Op.subRow q4 _ _)
                                           have q12 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 3 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 4 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 5 _ 21 rfl rfl)
                                             (@Tropic.Op.subRow q4 _ _)) _ (Tropic.Lin.rzPlus _ _ _ q10 _ q11)
                                           have q13 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 10 _ 21 rfl rfl) _ _ q9 _ _ q8 (@Tropic.Op.subRow q4 _ _))) _
                                             (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 0 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 10 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 9 _ 21 rfl rfl) (@Tropic.Op.subRow q4 _ _))
                                           have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 9 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 5 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 4 _ 21 rfl rfl)
                                             (@Tropic.Op.subRow q4 _ _)) _ q13
                                           have q15 := Tropic.Lin.ofZero _ _ false q5 _ (Tropic.Lin.rzPlus _ _ _ q12 _ q14)
                                           have q16 := Tropic.spot_intro q4 ({ base := 21, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val (mark b qi1) - Scale.R.val (mark a qi1) - (Scale.R.val
                                                                                 (mark b qi2) - Scale.R.val (mark a qi2))) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q5) (Tropic.fork q4 3 (fun h => Scale.R.val
                                                                                 (mark a qi1) - Scale.R.val (mark b qi1)) fun h => Scale.R.val (mark b qi1)))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Scale.R.val (mark a qi1))
                                             (Tropic.fork q4 6 (fun h => Scale.R.val (mark a qi2) - Scale.R.val (mark b qi2)) fun h => Scale.R.val (mark b qi2))) (Tropic.fork q4 8 (fun h => Scale.R.val (mark a qi2)) (Tropic.fork q4 9
                                             (fun h => Scale.R.val (mark b qi1) - Scale.R.val (mark a qi1)) fun h => Scale.R.val (mark b qi2) - Scale.R.val (mark a qi2)))) }) 0 (Scale.R.val (mark b qi1) - Scale.R.val
                                             (mark a qi1) - (Scale.R.val (mark b qi2) - Scale.R.val (mark a qi2))) 21 rfl rfl
                                           have q24 := Tropic.spot_intro q4 ({ base := 21, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val (mark b qi1) - Scale.R.val (mark a qi1) - (Scale.R.val
                                                                                 (mark b qi2) - Scale.R.val (mark a qi2))) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q5) (Tropic.fork q4 3 (fun h => Scale.R.val
                                                                                 (mark a qi1) - Scale.R.val (mark b qi1)) fun h => Scale.R.val (mark b qi1)))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Scale.R.val (mark a qi1))
                                             (Tropic.fork q4 6 (fun h => Scale.R.val (mark a qi2) - Scale.R.val (mark b qi2)) fun h => Scale.R.val (mark b qi2))) (Tropic.fork q4 8 (fun h => Scale.R.val (mark a qi2)) (Tropic.fork q4 9
                                             (fun h => Scale.R.val (mark b qi1) - Scale.R.val (mark a qi1)) fun h => Scale.R.val (mark b qi2) - Scale.R.val (mark a qi2)))) }) 1 (Tropic.Step.one q4) 21 rfl rfl
                                           have q25 := Tropic.spot_intro q4 ({ base := 21, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val (mark b qi1) - Scale.R.val (mark a qi1) - (Scale.R.val
                                                                                 (mark b qi2) - Scale.R.val (mark a qi2))) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q5) (Tropic.fork q4 3 (fun h => Scale.R.val
                                                                                 (mark a qi1) - Scale.R.val (mark b qi1)) fun h => Scale.R.val (mark b qi1)))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Scale.R.val (mark a qi1))
                                             (Tropic.fork q4 6 (fun h => Scale.R.val (mark a qi2) - Scale.R.val (mark b qi2)) fun h => Scale.R.val (mark b qi2))) (Tropic.fork q4 8 (fun h => Scale.R.val (mark a qi2)) (Tropic.fork q4 9
                                             (fun h => Scale.R.val (mark b qi1) - Scale.R.val (mark a qi1)) fun h => Scale.R.val (mark b qi2) - Scale.R.val (mark a qi2)))) }) 2 q5 21 rfl rfl
                                           have q26 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v t.r) (Tropic.Step.one q4) (Scale.R.val (mark b qi1) - Scale.R.val (mark a qi1) - (Scale.R.val (mark b qi2) - Scale.R.val (mark a qi2)))) (@Iff.refl _)
                                             (cont h e)
                                           have q29 := Tropic.checked q4 ({ base := 21, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val (mark b qi1) - Scale.R.val (mark a qi1) - (Scale.R.val
                                                                              (mark b qi2) - Scale.R.val (mark a qi2))) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q5) (Tropic.fork q4 3 (fun h => Scale.R.val
                                                                              (mark a qi1) - Scale.R.val (mark b qi1)) fun h => Scale.R.val (mark b qi1)))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Scale.R.val (mark a qi1))
                                             (Tropic.fork q4 6 (fun h => Scale.R.val (mark a qi2) - Scale.R.val (mark b qi2)) fun h => Scale.R.val (mark b qi2))) (Tropic.fork q4 8 (fun h => Scale.R.val (mark a qi2)) (Tropic.fork q4 9
                                             (fun h => Scale.R.val (mark b qi1) - Scale.R.val (mark a qi1)) fun h => Scale.R.val (mark b qi2) - Scale.R.val (mark a qi2)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))) 21 rfl rfl
                                           have q31 := fun (q1 : ¬AlmostEq (Scale.v t.r) (Scale.R.val (mark a qi1) - Scale.R.val (mark b qi1)) (Scale.R.val (mark a qi2) - Scale.R.val (mark b qi2))) => have q19 := (fun (q18 : ¬Tropic.Cmp q4
                                             (Scale.v t.r) (Tropic.Step.one q4) q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q18) :); have q20 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) (@Tropic.Step.cmp_z q4 _ _ _
                                             (@Iff.mp _ _ (@Iff.refl _) (@cont G κC C κH H t t' W W' X X' X'' a b h qi1 qi2 e))) :); have q22 := (fun (q2 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q5 (Scale.R.val (mark b qi1) - Scale.R.val
                                             (mark a qi1) - (Scale.R.val (mark b qi2) - Scale.R.val (mark a qi2)))) => have q17 := (Tropic.Lin.plus _ _ _ _ _ q15 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))
                                             (Tropic.Lin.ofSmall _ _ false _ true _ _ q16 q2) :); (Tropic.Lin.finish q4
                                             ({ base := 21, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val (mark b qi1) - Scale.R.val (mark a qi1) - (Scale.R.val (mark b qi2) - Scale.R.val (mark a qi2)))
                                                  fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q5) (Tropic.fork q4 3 (fun h => Scale.R.val (mark a qi1) - Scale.R.val (mark b qi1)) fun h => Scale.R.val (mark b qi1))))
                                                  (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Scale.R.val (mark a qi1)) (Tropic.fork q4 6 (fun h => Scale.R.val (mark a qi2) - Scale.R.val (mark b qi2)) fun h => Scale.R.val (mark b qi2)))
                                             (Tropic.fork q4 8 (fun h => Scale.R.val (mark a qi2)) (Tropic.fork q4 9 (fun h => Scale.R.val (mark b qi1) - Scale.R.val (mark a qi1)) fun h => Scale.R.val (mark b qi2) - Scale.R.val
                                             (mark a qi2)))) }) false q5 false (Tropic.Pack.spot (Nat.pow 21 2)) (@Tropic.spot_intro q4 _ 2 q5 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9))
                                             (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10))
                                             (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 10)))
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) q17 0 (@Tropic.checked q4 _ _ 21 rfl rfl) q20 :) :);
                                             have q23 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) q20 :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _ q24 _ _ q25 (Classical.byContradiction q19)
                                             (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.rootMark q4 (Scale.v t.r)) :); have q28 := (Tropic.Mag.plus _ _ _ _ q27 _ (@Tropic.Mag.weak q4 _ _ _ q5 _ q25 _ _ q16
                                             (Classical.byContradiction q22) q20 (@Tropic.Mag.twoMark q4 _)) :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ q24 q26 q23 _ q28 q29 :); (Tropic.Mag.finish _ _ q30 :)
                                           exact Classical.byContradiction q31)

variable [C.Compact]

variable {U : X.Sub}

private theorem lower {V : X.Sub} (hv : a.Best U V t.fast) :
    b.mark V - a.mark V ≤ b.clip U t'.fast - a.clip U t.fast := by
  rw [hv.clip]
  have low := b.le_clip U V t'.fast
  rw [Roof.rate_fast,h.same_h] at low
  rw [Roof.rate_fast]
  (set_option backward.isDefEq.respectTransparency false in
   have q4 := fun (q1 : ¬mark b V - mark a V ≤ clip b U (Roof.fast t') - (mark a V - Scale.res G (Scale.v t.h) * Sub.delta U V)) =>
     have q2 : ((clip b U (Roof.fast t') - (mark a V - Scale.res G (Scale.v t.h) * Sub.delta U V)) : (Scale.R G)) < (mark b V - mark a V) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination low + q2 : (0 : (Scale.R G)) < 0) :)
   exact Classical.byContradiction q4)

theorem mod_d_gap (U : X.Sub) : t.r.Mod (b.d U - a.d U) := by
  have aux (U : X.Sub) : t.r.Mod (b.clip U t'.fast - a.clip U t.fast) := by
    obtain ⟨V,hv⟩ := a.best U t.fast
    obtain ⟨Y,hy⟩ := b.best U t'.fast
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _
     let q2 := Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U (Roof.fast t))
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     have q7 := fun (q3 : Tropic.Good q5 false false (Tropic.Step.one q5)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
     let q9 := Tropic.Step.two q5
     have q10 := Tropic.Op.subRow q5 (Scale.R.val (clip b U (Roof.fast t'))) (Scale.R.val (clip a U (Roof.fast t)))
     let q11 := Tropic.Op.sub q5 (Scale.R.val (mark a Y) - Scale.R.val (mark b Y)) (Scale.R.val (clip a U (Roof.fast t)) - Scale.R.val (clip b U (Roof.fast t')))
     let q12 : (Tropic.Basis q5) := { base := 23, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q2) fun h => Scale.R.val (mark b Y) - Scale.R.val (mark a Y)))
                                        (Tropic.fork q5 3 (fun h => Scale.R.val (clip a U (Roof.fast t))) (Tropic.fork q5 4 (fun h => Scale.R.val (clip b U (Roof.fast t'))) fun h => Scale.R.val (mark a Y) - Scale.R.val (mark b Y))))
                                        (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Scale.R.val (mark b Y)) (Tropic.fork q5 7 (fun h => Scale.R.val (mark a Y)) fun h => Scale.R.val (clip a U (Roof.fast t)) - Scale.R.val (clip b U
       (Roof.fast t')))) (Tropic.fork q5 9 (fun h => q11) (Tropic.fork q5 10 (fun h => Scale.R.val (mark b V) - Scale.R.val (mark a V)) fun h => Tropic.Op.sub q5 (Scale.R.val (mark b V) - Scale.R.val (mark a V)) q2))) }
     have q13 := Tropic.spot_intro q5 q12 3 (Scale.R.val (clip a U (Roof.fast t))) 23 rfl rfl
     have q14 := Tropic.spot_intro q5 q12 4 (Scale.R.val (clip b U (Roof.fast t'))) 23 rfl rfl
     have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 1 q2 23 rfl rfl) _ _ q13 _ _ q14 q10
     have q16 := Tropic.spot_intro q5 q12 6 (Scale.R.val (mark b Y)) 23 rfl rfl
     have q17 := Tropic.spot_intro q5 q12 7 (Scale.R.val (mark a Y)) 23 rfl rfl
     have q18 := Tropic.Op.subRow q5 (Scale.R.val (mark a Y)) (Scale.R.val (mark b Y))
     have q19 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q12 5 _ 23 rfl rfl) _ _ q16 _ _ q17 q18
     have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q19
     have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 8 _ 23 rfl rfl) _ _ q14 _ _ q13 (@Tropic.Op.subRow q5 _ _))) _ (@Tropic.Lin.rzPlus q5 q12 _
       (@Tropic.Lin.radd q5 q12 q11 _ (@Tropic.spot_intro q5 q12 9 q11 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 8 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 5 _ 23 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.radd q5 q12 _ _
       (@Tropic.spot_intro q5 q12 2 _ 23 rfl rfl) _ _ q17 _ _ q16 (@Tropic.Op.subRow q5 _ _)))
     have q22 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q21)
     have q24 := Tropic.spot_intro q5 q12 0 (Tropic.Step.one q5) 23 rfl rfl
     have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ (@Tropic.Lin.rzPlus q5 q12 _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 11 _ 23 rfl rfl) q2 _ (Tropic.spot_intro q5 q12 1 q2 23 rfl rfl) _ _
       (@Tropic.spot_intro q5 q12 10 _ 23 rfl rfl) (@Tropic.Op.subRow q5 _ q2)) _ q19)
     have q27 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q21)
     have q37 := Tropic.spot_intro q5 q12 11 (Tropic.Op.sub q5 (Scale.R.val (mark b V) - Scale.R.val (mark a V)) q2) 23 rfl rfl
     have q38 := @Iff.mp (Scale.R.val (mark b V - mark a V) ≤ Scale.R.val (clip b U (Roof.fast t') - clip a U (Roof.fast t))) (Tropic.Good q5 true true (Tropic.Op.sub q5 (Scale.R.val (mark b V) - Scale.R.val (mark a V)) q2))
       (@Tropic.Op.leSub q5 _ q2) (@Iff.mp _ _ (@RTrop.le G _ _) (@lower G κC C κH H t t' W W' X X' X'' a b h qi1 U V hv))
     have q41 := @Iff.mp (Scale.R.val (mark a Y - mark b Y) ≤ Scale.R.val (clip a U (Roof.fast t) - clip b U (Roof.fast t'))) (Tropic.Good q5 true true q11) (@Tropic.Op.leSub q5 _ _) (@Iff.mp _ _ (@RTrop.le G _ _)
       (@lower G κC C κH H t' t W' W X X'' X' b a (@symm G κC C κH H t t' W W' X X' X'' a b h) qi1 U Y hy))
     have q58 := Tropic.spot_intro q5 q12 2 (Scale.R.val (mark b Y) - Scale.R.val (mark a Y)) 23 rfl rfl
     have q61 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))))) 23 rfl rfl
     have q63 := fun (q1 : ¬Scale.Mod t.r q2) => have q30 := (Tropic.Step.cmp_z q5 (Scale.v t.r) q2 (Tropic.Step.one q5) q1 :); have q51 := (fun (q23 : Tropic.Cmp q5 q9 q2 q11) => have q31 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q5 q12 1 q2 23 rfl rfl) _ _ (Tropic.spot_intro q5 q12 9 q11 23 rfl rfl) q23 q30 (Tropic.Mag.twoMark q5 (Scale.v t.r)) :); have q34 := (fun (q28 : Tropic.Promo q5 false q11 (Scale.R.val (mark b V) - Scale.R.val
       (mark a V))) => have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 q12 10 _ 23 rfl rfl) _ _ q24 (mod_gap h V) (@Tropic.Step.cmp_link q5 q9 q11 _ (@Tropic.Step.promo_cmp q5 q11 _ _ q28)
       (@Tropic.Step.cmp_link q5 q9 q2 q11 q23 (@Tropic.Step.cmp_z q5 _ q2 _ q1))) (Tropic.Mag.rootMark q5 (Scale.v t.r)) :); have q32 := (Tropic.Mag.plus _ _ _ _ q31 _ (@Tropic.Mag.weak q5 q12 _ q9 q11 _
       (Tropic.spot_intro q5 q12 9 q11 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 10 _ 23 rfl rfl) (@Tropic.Step.promo_cmp q5 q11 _ _ q28) (@Tropic.Step.cmp_link q5 q9 q2 q11 q23 q30) (Tropic.Mag.twoMark q5 (Scale.v t.r))) :);
       have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ (Tropic.spot_intro q5 q12 1 q2 23 rfl rfl) q1 q7 _ (Tropic.Mag.plus _ _ _ _ q29 _ q32) (@Tropic.checked q5 q12 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q33 :) :);
       have q35 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q12 10 _ 23 rfl rfl) q34 :); have q36 := (Tropic.Lin.plus _ _ _ _ _ q27 (Tropic.Pack.spot (Nat.pow 23 10)) q35 :); have q43 := (fun
       (q40 : Tropic.Good q5 true false q11) => Tropic.Step.cmp_link _ _ _ _ q23 q30 (Tropic.Step.sign_zero _ _ q40 q41) :); have q45 := (fun (q25 : ¬Tropic.Promo q5 true q11 (Scale.R.val (mark b Y) - Scale.R.val (mark a Y))) =>
       have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q37 q38) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) (@Tropic.Lin.ofNotPromo q5 q12 q11 _ _ _
       (@Tropic.spot_intro q5 q12 2 _ 23 rfl rfl) q25) :); (Tropic.Lin.finish q5 q12 true q11 false (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.spot_intro q5 q12 9 q11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot
       (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))))) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q39) 0 (@Tropic.checked q5 q12 _ 23 rfl rfl) q43 :) :); have q46 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction q45) :); have q47 := (Tropic.Step.cmp_link _ q9 _ _ q46 (Tropic.Step.cmp_link _ _ _ _ q23 q30) :); have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 q12 2 _ 23 rfl rfl) _ _ q24
       (mod_gap h Y) q47 (Tropic.Mag.rootMark q5 (Scale.v t.r)) :); have q49 := (Tropic.Mag.plus _ _ _ _ q48 _ (@Tropic.Mag.plus q5 q12 _ _ q31 _ (@Tropic.Mag.weak q5 q12 _ q9 q11 _ (Tropic.spot_intro q5 q12 9 q11 23 rfl rfl) _ _
       (@Tropic.spot_intro q5 q12 2 _ 23 rfl rfl) q46 (Tropic.Step.cmp_link _ _ _ _ q23 q30) (Tropic.Mag.twoMark q5 (Scale.v t.r)))) :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _
       (Tropic.spot_intro q5 q12 1 q2 23 rfl rfl) q1 q7 _ q49 (@Tropic.checked q5 q12 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q50 :) :); have q52 := (Tropic.Lin.ofSmall _ _ false _ true _ _
       (Tropic.spot_intro q5 q12 9 q11 23 rfl rfl) q51 :); have q56 := (fun (q8 : ¬Tropic.Cmp q5 q9 q2 (Scale.R.val (mark b Y) - Scale.R.val (mark a Y))) => have q53 := (Tropic.Lin.ofSmall _ _ false _ true _ _
       (@Tropic.spot_intro q5 q12 2 _ 23 rfl rfl) q8 :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q52 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) q53 :);
       (Tropic.Lin.finish q5 q12 false q2 true (Tropic.Pack.spot (Nat.pow 23 1)) (@Tropic.spot_intro q5 _ 1 q2 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 6)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 2))))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q54) 0 (@Tropic.checked q5 q12 _ 23 rfl rfl) q30 :) :); have q57 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q56) q30 :);
       have q59 := (Tropic.Mag.weak _ _ _ _ _ _ q58 _ _ q24 (mod_gap h Y) q57 (Tropic.Mag.rootMark q5 (Scale.v t.r)) :); have q60 := (Tropic.Mag.plus _ _ _ _ q59 _ (@Tropic.Mag.weak q5 q12 _ q9 q2 _
       (Tropic.spot_intro q5 q12 1 q2 23 rfl rfl) _ _ q58 (Classical.byContradiction q56) q30 (Tropic.Mag.twoMark q5 (Scale.v t.r))) :); have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _
       (Tropic.spot_intro q5 q12 1 q2 23 rfl rfl) q1 q7 _ q60 q61 :); (Tropic.Mag.finish _ _ q62 :)
     exact Classical.byContradiction q63)
  unfold d
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Scale.R.val (clip b U (Roof.fast t') - clip b ⊥ (Roof.fast t')) - Scale.R.val (clip a U (Roof.fast t) - clip a ⊥ (Roof.fast t))
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   have q7 := fun (q3 : Tropic.Good q5 false false (Tropic.Step.one q5)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
   let q9 := Tropic.Step.two q5
   have q10 := Tropic.Op.subRow q5 (Scale.R.val (clip b U (Roof.fast t'))) (Scale.R.val (clip b ⊥ (Roof.fast t')))
   have q11 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val
                                         (clip a ⊥ (Roof.fast t))) (Tropic.fork q5 3 (fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip b ⊥ (Roof.fast t'))) fun h => Scale.R.val (clip b ⊥ (Roof.fast t')))))
                                         (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Scale.R.val (clip b U (Roof.fast t'))) fun h => Scale.R.val (clip a U (Roof.fast t)) - Scale.R.val (clip a ⊥ (Roof.fast t))) (Tropic.fork q5 7 (fun h =>
     Scale.R.val (clip a ⊥ (Roof.fast t))) (Tropic.fork q5 8 (fun h => Scale.R.val (clip a U (Roof.fast t))) fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U (Roof.fast t))))) }) 3 (Scale.R.val (clip b U
     (Roof.fast t')) - Scale.R.val (clip b ⊥ (Roof.fast t'))) 19 rfl rfl
   have q12 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val
                                         (clip a ⊥ (Roof.fast t))) (Tropic.fork q5 3 (fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip b ⊥ (Roof.fast t'))) fun h => Scale.R.val (clip b ⊥ (Roof.fast t')))))
                                         (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Scale.R.val (clip b U (Roof.fast t'))) fun h => Scale.R.val (clip a U (Roof.fast t)) - Scale.R.val (clip a ⊥ (Roof.fast t))) (Tropic.fork q5 7 (fun h =>
     Scale.R.val (clip a ⊥ (Roof.fast t))) (Tropic.fork q5 8 (fun h => Scale.R.val (clip a U (Roof.fast t))) fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U (Roof.fast t))))) }) 4 (Scale.R.val
     (clip b ⊥ (Roof.fast t'))) 19 rfl rfl
   have q13 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val
                                         (clip a ⊥ (Roof.fast t))) (Tropic.fork q5 3 (fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip b ⊥ (Roof.fast t'))) fun h => Scale.R.val (clip b ⊥ (Roof.fast t')))))
                                         (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Scale.R.val (clip b U (Roof.fast t'))) fun h => Scale.R.val (clip a U (Roof.fast t)) - Scale.R.val (clip a ⊥ (Roof.fast t))) (Tropic.fork q5 7 (fun h =>
     Scale.R.val (clip a ⊥ (Roof.fast t))) (Tropic.fork q5 8 (fun h => Scale.R.val (clip a U (Roof.fast t))) fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U (Roof.fast t))))) }) 5 (Scale.R.val (clip b U
     (Roof.fast t'))) 19 rfl rfl
   have q14 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 q10)
   have q15 := Tropic.Op.subRow q5 (Scale.R.val (clip a U (Roof.fast t))) (Scale.R.val (clip a ⊥ (Roof.fast t)))
   have q16 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val
                                         (clip a ⊥ (Roof.fast t))) (Tropic.fork q5 3 (fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip b ⊥ (Roof.fast t'))) fun h => Scale.R.val (clip b ⊥ (Roof.fast t')))))
                                         (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Scale.R.val (clip b U (Roof.fast t'))) fun h => Scale.R.val (clip a U (Roof.fast t)) - Scale.R.val (clip a ⊥ (Roof.fast t))) (Tropic.fork q5 7 (fun h =>
     Scale.R.val (clip a ⊥ (Roof.fast t))) (Tropic.fork q5 8 (fun h => Scale.R.val (clip a U (Roof.fast t))) fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U (Roof.fast t))))) }) 6 (Scale.R.val (clip a U
     (Roof.fast t)) - Scale.R.val (clip a ⊥ (Roof.fast t))) 19 rfl rfl
   have q17 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val
                                         (clip a ⊥ (Roof.fast t))) (Tropic.fork q5 3 (fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip b ⊥ (Roof.fast t'))) fun h => Scale.R.val (clip b ⊥ (Roof.fast t')))))
                                         (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Scale.R.val (clip b U (Roof.fast t'))) fun h => Scale.R.val (clip a U (Roof.fast t)) - Scale.R.val (clip a ⊥ (Roof.fast t))) (Tropic.fork q5 7 (fun h =>
     Scale.R.val (clip a ⊥ (Roof.fast t))) (Tropic.fork q5 8 (fun h => Scale.R.val (clip a U (Roof.fast t))) fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U (Roof.fast t))))) }) 7 (Scale.R.val
     (clip a ⊥ (Roof.fast t))) 19 rfl rfl
   have q18 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val
                                         (clip a ⊥ (Roof.fast t))) (Tropic.fork q5 3 (fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip b ⊥ (Roof.fast t'))) fun h => Scale.R.val (clip b ⊥ (Roof.fast t')))))
                                         (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Scale.R.val (clip b U (Roof.fast t'))) fun h => Scale.R.val (clip a U (Roof.fast t)) - Scale.R.val (clip a ⊥ (Roof.fast t))) (Tropic.fork q5 7 (fun h =>
     Scale.R.val (clip a ⊥ (Roof.fast t))) (Tropic.fork q5 8 (fun h => Scale.R.val (clip a U (Roof.fast t))) fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U (Roof.fast t))))) }) 8 (Scale.R.val (clip a U
     (Roof.fast t))) 19 rfl rfl
   have q19 := Tropic.Lin.rzPlus _ _ _ q14 _ (Tropic.Lin.radd _ _ _ _ q16 _ _ q17 _ _ q18 q15)
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 9 _ 19 rfl rfl) _ _ q18 _ _ q13 (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _
     (@Tropic.spot_intro q5 _ 2 _ 19 rfl rfl) _ _ q17 _ _ q12 (@Tropic.Op.subRow q5 _ _)))
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ q2 _ (@Tropic.spot_intro q5 _ 1 q2 19 rfl rfl) _ _ q16 _ _ q11 (@Tropic.Op.subRow q5 _ _))) _ q20
   have q22 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q21)
   have q24 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val
                                         (clip a ⊥ (Roof.fast t))) (Tropic.fork q5 3 (fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip b ⊥ (Roof.fast t'))) fun h => Scale.R.val (clip b ⊥ (Roof.fast t')))))
                                         (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Scale.R.val (clip b U (Roof.fast t'))) fun h => Scale.R.val (clip a U (Roof.fast t)) - Scale.R.val (clip a ⊥ (Roof.fast t))) (Tropic.fork q5 7 (fun h =>
     Scale.R.val (clip a ⊥ (Roof.fast t))) (Tropic.fork q5 8 (fun h => Scale.R.val (clip a U (Roof.fast t))) fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U (Roof.fast t))))) }) 9 (Scale.R.val (clip b U
     (Roof.fast t')) - Scale.R.val (clip a U (Roof.fast t))) 19 rfl rfl
   have q25 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val
                                         (clip a ⊥ (Roof.fast t))) (Tropic.fork q5 3 (fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip b ⊥ (Roof.fast t'))) fun h => Scale.R.val (clip b ⊥ (Roof.fast t')))))
                                         (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Scale.R.val (clip b U (Roof.fast t'))) fun h => Scale.R.val (clip a U (Roof.fast t)) - Scale.R.val (clip a ⊥ (Roof.fast t))) (Tropic.fork q5 7 (fun h =>
     Scale.R.val (clip a ⊥ (Roof.fast t))) (Tropic.fork q5 8 (fun h => Scale.R.val (clip a U (Roof.fast t))) fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U (Roof.fast t))))) }) 0 (Tropic.Step.one q5) 19 rfl rfl
   have q29 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val
                                         (clip a ⊥ (Roof.fast t))) (Tropic.fork q5 3 (fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip b ⊥ (Roof.fast t'))) fun h => Scale.R.val (clip b ⊥ (Roof.fast t')))))
                                         (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Scale.R.val (clip b U (Roof.fast t'))) fun h => Scale.R.val (clip a U (Roof.fast t)) - Scale.R.val (clip a ⊥ (Roof.fast t))) (Tropic.fork q5 7 (fun h =>
     Scale.R.val (clip a ⊥ (Roof.fast t))) (Tropic.fork q5 8 (fun h => Scale.R.val (clip a U (Roof.fast t))) fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U (Roof.fast t))))) }) 1 q2 19 rfl rfl
   have q30 := Tropic.checked q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val
                                      (clip a ⊥ (Roof.fast t))) (Tropic.fork q5 3 (fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip b ⊥ (Roof.fast t'))) fun h => Scale.R.val (clip b ⊥ (Roof.fast t'))))) (Tropic.fork q5 6
     (Tropic.fork q5 5 (fun h => Scale.R.val (clip b U (Roof.fast t'))) fun h => Scale.R.val (clip a U (Roof.fast t)) - Scale.R.val (clip a ⊥ (Roof.fast t))) (Tropic.fork q5 7 (fun h => Scale.R.val (clip a ⊥ (Roof.fast t)))
     (Tropic.fork q5 8 (fun h => Scale.R.val (clip a U (Roof.fast t))) fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U (Roof.fast t))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) 19 rfl rfl
   have q33 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val
                                         (clip a ⊥ (Roof.fast t))) (Tropic.fork q5 3 (fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip b ⊥ (Roof.fast t'))) fun h => Scale.R.val (clip b ⊥ (Roof.fast t')))))
                                         (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Scale.R.val (clip b U (Roof.fast t'))) fun h => Scale.R.val (clip a U (Roof.fast t)) - Scale.R.val (clip a ⊥ (Roof.fast t))) (Tropic.fork q5 7 (fun h =>
     Scale.R.val (clip a ⊥ (Roof.fast t))) (Tropic.fork q5 8 (fun h => Scale.R.val (clip a U (Roof.fast t))) fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U (Roof.fast t))))) }) 2 (Scale.R.val
     (clip b ⊥ (Roof.fast t')) - Scale.R.val (clip a ⊥ (Roof.fast t))) 19 rfl rfl
   have q40 := Tropic.checked q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val
                                      (clip a ⊥ (Roof.fast t))) (Tropic.fork q5 3 (fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip b ⊥ (Roof.fast t'))) fun h => Scale.R.val (clip b ⊥ (Roof.fast t'))))) (Tropic.fork q5 6
     (Tropic.fork q5 5 (fun h => Scale.R.val (clip b U (Roof.fast t'))) fun h => Scale.R.val (clip a U (Roof.fast t)) - Scale.R.val (clip a ⊥ (Roof.fast t))) (Tropic.fork q5 7 (fun h => Scale.R.val (clip a ⊥ (Roof.fast t)))
     (Tropic.fork q5 8 (fun h => Scale.R.val (clip a U (Roof.fast t))) fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U (Roof.fast t))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) 19 rfl rfl
   have q42 := fun (q1 : ¬Scale.Mod t.r q2) => have q26 := (Tropic.Step.cmp_z q5 (Scale.v t.r) q2 (Tropic.Step.one q5) q1 :); have q32 := (fun (q23 : Tropic.Cmp q5 q9 q2 (Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U
     (Roof.fast t)))) => have q27 := (Tropic.Mag.weak _ _ _ _ _ _ q24 _ _ q25 (aux U) (Tropic.Step.cmp_link _ _ _ _ q23 q26) (Tropic.Mag.rootMark q5 (Scale.v t.r)) :); have q28 := (Tropic.Mag.plus _ _ _ _ q27 _
     (@Tropic.Mag.weak q5 _ _ q9 q2 _ (@Tropic.spot_intro q5 _ 1 q2 19 rfl rfl) _ _ q24 q23 q26 (@Tropic.Mag.twoMark q5 _)) :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ q29 q1 q7 _ q28 q30 :); (Tropic.Mag.finish _ _ q31 :) :);
     have q36 := (fun (q8 : ¬Tropic.Cmp q5 q9 q2 (Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val (clip a ⊥ (Roof.fast t)))) => have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))
     (Tropic.Lin.ofSmall _ _ false _ true _ _ q24 q32) (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q33 q8) :); (Tropic.Lin.finish q5
     ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val (clip a ⊥ (Roof.fast t)))
          (Tropic.fork q5 3 (fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip b ⊥ (Roof.fast t'))) fun h => Scale.R.val (clip b ⊥ (Roof.fast t'))))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Scale.R.val (clip b U
     (Roof.fast t'))) fun h => Scale.R.val (clip a U (Roof.fast t)) - Scale.R.val (clip a ⊥ (Roof.fast t))) (Tropic.fork q5 7 (fun h => Scale.R.val (clip a ⊥ (Roof.fast t))) (Tropic.fork q5 8 (fun h => Scale.R.val (clip a U (Roof.fast t)))
     fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U (Roof.fast t))))) }) false q2 true (Tropic.Pack.spot (Nat.pow 19 1)) (@Tropic.spot_intro q5 _ 1 q2 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.spot
     (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q34) 0 (@Tropic.checked q5 _ _ 19 rfl rfl) q26 :) :); have q37 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q36) q26 :); have q38 := (Tropic.Mag.weak _ _ _ _ _ _ q33 _ _ q25 (aux ⊥) q37 (Tropic.Mag.rootMark q5 (Scale.v t.r)) :); have q39 := (Tropic.Mag.plus _ _ _ _ q38 _ (@Tropic.Mag.weak q5 _ _ q9 q2 _ q29 _ _ q33
     (Classical.byContradiction q36) q26 (@Tropic.Mag.twoMark q5 _)) :); have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ q29 q1 q7 _ q39 q40 :); (Tropic.Mag.finish _ _ q41 :)
   exact Classical.byContradiction q42)

theorem affordable (U : X.Sub) : t'.r.Mod (b.d U) ↔ t.r.Mod (a.d U) := by
  rw [h.same_r]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Scale.R.val (d b U)
   let q3 := Scale.R.val (d a U)
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.one q6
   have q13 := fun (q11 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q11)
   let q15 := Tropic.Step.two q6
   let q16 := q2 - q3
   have q17 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q2) (Tropic.fork q6 2 (fun h => q16) fun h => q3) }) 2 q16 7 rfl rfl
   have q18 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q2) (Tropic.fork q6 2 (fun h => q16) fun h => q3) }) 3 q3 7 rfl rfl
   have q19 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q2) (Tropic.fork q6 2 (fun h => q16) fun h => q3) }) 1 q2 7 rfl rfl
   have q20 := Tropic.Lin.radd _ _ _ _ q17 _ _ q18 _ _ q19 (Tropic.Op.subRow q6 q2 q3)
   have q21 := Tropic.Lin.ofZero _ _ false q3 _ (Tropic.Lin.rzNeg _ _ _ q20)
   have q30 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q2) (Tropic.fork q6 2 (fun h => q16) fun h => q3) }) 0 q7 7 rfl rfl
   have q52 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q2) (Tropic.fork q6 2 (fun h => q16) fun h => q3) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q54 := fun (q1 : ¬(Scale.Mod t.r q2 ↔ Scale.Mod t.r q3)) => have q34 := (fun (q4 : Tropic.Cmp q6 (Scale.v t.r) q2 q7) => have q10 := (fun (q8 : Tropic.Cmp q6 (Scale.v t.r) q3 q7) => have q9 := (Tropic.Op.iffPos (Scale.Mod t.r q2)
     (Scale.Mod t.r q3) q4 q8 :); (q1 q9 :) :); have q25 := (fun (q22 : Tropic.Cmp q6 q15 q3 q2) => have q23 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ _ _ q2 _ q19 q7 _ (@Tropic.spot_intro q6 _ 0 q7 7 rfl rfl) q4
     (@Tropic.Step.cmp_link q6 q15 q3 q2 q22 (@Tropic.Step.cmp_z q6 _ q3 q7 q10)) (@Tropic.Mag.rootMark q6 _)) _ (@Tropic.Mag.weak q6 _ _ q15 q3 _ q18 q2 _ q19 q22 (@Tropic.Step.cmp_z q6 _ q3 q7 q10) (@Tropic.Mag.twoMark q6 _)) :);
     have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 q7 7 rfl rfl) _ _ q18 q10 q13 _ q23 (@Tropic.checked q6 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q24 :) :); have q28 := (fun (q14 : ¬Tropic.Cmp q6 q15 q3 q16) =>
     have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q19 q25) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q17 q14) :);
     (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q6 _ 3 q3 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q21 _ q26) 0 (@Tropic.checked q6 _ _ 7 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q10) :) :); have q29 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q10) :); have q31 := (Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ q30 (@mod_d_gap _ _ _ _ _ _ _ _ _ _ _ _ _ _ h qi1 U) q29 (Tropic.Mag.rootMark q6 (Scale.v t.r)) :);
     have q32 := (Tropic.Mag.plus _ _ _ _ q31 _ (@Tropic.Mag.weak q6 _ _ q15 q3 _ q18 q16 _ q17 (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q10) (@Tropic.Mag.twoMark q6 _)) :); have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q6 _ 0 q7 7 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 3 q3 7 rfl rfl) q10 q13 _ q32 (@Tropic.checked q6 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q33 :) :); have q39 := (fun (q37 : ¬Tropic.Cmp q6 (Scale.v t.r) q3 q7) =>
     have q38 := (Tropic.Op.iffNeg (Scale.Mod t.r q2) (Scale.Mod t.r q3) q34 q37 :); (q1 q38 :) :); have q44 := (fun (q36 : Tropic.Cmp q6 q15 q2 q3) => have q40 := (Tropic.Step.cmp_link _ _ _ _ q36 (Tropic.Step.cmp_z _ _ _ _ q34) :);
     have q41 := (Tropic.Mag.weak _ _ _ _ _ _ q18 _ _ q30 (Classical.byContradiction q39) q40 (Tropic.Mag.rootMark q6 (Scale.v t.r)) :); have q42 := (Tropic.Mag.plus _ _ _ _ q41 _ (@Tropic.Mag.weak q6 _ _ q15 q2 _ q19 q3 _ q18 q36
     (Tropic.Step.cmp_z _ _ _ _ q34) (@Tropic.Mag.twoMark q6 _)) :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ q19 q34 q13 _ q42 (@Tropic.checked q6 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q43 :) :); have q48 := (fun
     (q35 : ¬Tropic.Cmp q6 q15 q2 q16) => have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q18 q44) (Tropic.Pack.spot (Nat.pow 7 2))
     (Tropic.Lin.ofSmall _ _ false _ false _ _ q17 q35) :); have q46 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q2 _ (Tropic.Lin.rzNeg _ _ _ q20)) _ q45 :); (Tropic.Lin.finish _ _ _ _ false _ q19 _ q46 0
     (@Tropic.checked q6 _ _ 7 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q34) :) :); have q49 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q48) (Tropic.Step.cmp_z _ _ _ _ q34) :);
     have q50 := (Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ q30 (@mod_d_gap _ _ _ _ _ _ _ _ _ _ _ _ _ _ h qi1 U) q49 (Tropic.Mag.rootMark q6 (Scale.v t.r)) :); have q51 := (Tropic.Mag.plus _ _ _ _ q50 _
     (@Tropic.Mag.weak q6 _ _ q15 q2 _ q19 q16 _ q17 (Classical.byContradiction q48) (Tropic.Step.cmp_z _ _ _ _ q34) (@Tropic.Mag.twoMark q6 _)) :); have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ q19 q34 q13 _ q51 q52 :);
     (Tropic.Mag.finish _ _ q53 :)
   exact Classical.byContradiction q54)

variable [W.Sound] [W'.Sound]

theorem clip_gap (u : t.r.Mod (a.d U)) :
    b.clip U t'.fast - a.clip U t.fast =ₐ[t.r.v] b.mark U - a.mark U := by
  obtain ⟨V,hv⟩ := a.best U t.fast
  obtain ⟨Y,hy⟩ := b.best U t'.fast
  have ey := hy.close ((h.affordable U).mpr u)
  rw [h.same_r] at ey
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 _
   let q2 := Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U (Roof.fast t))
   let q3 := Scale.R.val (mark b U) - Scale.R.val (mark a U)
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.two q6
   let q8 := q2 - q3
   let q9 := q3 - (Scale.R.val (mark b Y) - Scale.R.val (mark a Y))
   let q10 := Tropic.Op.sub q6 (Scale.R.val (mark a Y) - Scale.R.val (mark b Y)) (Scale.R.val (clip a U (Roof.fast t)) - Scale.R.val (clip b U (Roof.fast t')))
   let q11 : (Tropic.Basis q6) := { base := 29, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8) fun h => q2)) (Tropic.fork q6 5
                                      (Tropic.fork q6 4 (fun h => Scale.R.val (clip a U (Roof.fast t))) fun h => Scale.R.val (clip b U (Roof.fast t'))) (Tropic.fork q6 6 (fun h => q3) fun h => Scale.R.val (mark a Y) - Scale.R.val
                                      (mark b Y)))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Scale.R.val (mark b Y)) fun h => Scale.R.val (mark a Y)) (Tropic.fork q6 10 (fun h => Scale.R.val (clip a U
     (Roof.fast t)) - Scale.R.val (clip b U (Roof.fast t'))) fun h => q10)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Scale.R.val (mark b Y) - Scale.R.val (mark a Y)) fun h => q3 - (Scale.R.val (mark b V) - Scale.R.val (mark a V)))
     (Tropic.fork q6 14 (fun h => Tropic.Op.sub q6 (Scale.R.val (mark b V) - Scale.R.val (mark a V)) q2) fun h => Scale.R.val (mark b V) - Scale.R.val (mark a V)))) }
   have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q11 2 q8 29 rfl rfl) _ _ (Tropic.spot_intro q6 q11 6 q3 29 rfl rfl) _ _ (Tropic.spot_intro q6 q11 3 q2 29 rfl rfl) (Tropic.Op.subRow q6 q2 q3)
   have q13 := Tropic.spot_intro q6 q11 8 (Scale.R.val (mark b Y)) 29 rfl rfl
   have q14 := Tropic.spot_intro q6 q11 9 (Scale.R.val (mark a Y)) 29 rfl rfl
   have q15 := Tropic.Op.subRow q6 (Scale.R.val (mark a Y)) (Scale.R.val (mark b Y))
   have q16 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q6 q11 7 _ 29 rfl rfl) _ _ q13 _ _ q14 q15
   have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q16
   have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ q2 _ (@Tropic.spot_intro q6 _ 3 q2 29 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 4 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 5 _ 29 rfl rfl)
     (@Tropic.Op.subRow q6 _ _))) _ q17
   have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q11 _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 10 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 5 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 4 _ 29 rfl rfl)
     (@Tropic.Op.subRow q6 _ _))) _ (@Tropic.Lin.radd q6 q11 q10 _ (@Tropic.spot_intro q6 q11 11 q10 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 10 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 7 _ 29 rfl rfl) (@Tropic.Op.subRow q6 _ _))
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 12 _ 29 rfl rfl) _ _ q14 _ _ q13 (@Tropic.Op.subRow q6 _ _)) _ (@Tropic.Lin.rzNeg q6 q11 _ (@Tropic.Lin.radd q6 q11 q9 _
     (@Tropic.spot_intro q6 q11 0 q9 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 12 _ 29 rfl rfl) q3 _ (Tropic.spot_intro q6 q11 6 q3 29 rfl rfl) (@Tropic.Op.subRow q6 q3 _)))
   have q21 := Tropic.Lin.rzPlus _ _ _ q18 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20)
   have q23 := Tropic.spot_intro q6 q11 1 (Tropic.Step.one q6) 29 rfl rfl
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q11 _ (@Tropic.Lin.radd q6 q11 q2 _ (Tropic.spot_intro q6 q11 3 q2 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 4 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 5 _ 29 rfl rfl)
     (@Tropic.Op.subRow q6 _ _))) _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 14 _ 29 rfl rfl) q2 _ (Tropic.spot_intro q6 q11 3 q2 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 15 _ 29 rfl rfl) (@Tropic.Op.subRow q6 _ q2))
   have q26 := Tropic.Lin.rzPlus _ _ _ q16 _ (@Tropic.Lin.rzNeg q6 q11 _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 10 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 5 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 4 _ 29 rfl rfl)
     (@Tropic.Op.subRow q6 _ _)))
   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q11 _ (@Tropic.Lin.radd q6 q11 q10 _ (Tropic.spot_intro q6 q11 11 q10 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 10 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 7 _ 29 rfl rfl)
     (@Tropic.Op.subRow q6 _ _)) _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 13 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 15 _ 29 rfl rfl) q3 _ (Tropic.spot_intro q6 q11 6 q3 29 rfl rfl) (@Tropic.Op.subRow q6 q3 _))) _ q20
   have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q25 _ q26) _ q27
   have q29 := Tropic.spot_intro q6 q11 14 (Tropic.Op.sub q6 (Scale.R.val (mark b V) - Scale.R.val (mark a V)) q2) 29 rfl rfl
   have q30 := @Iff.mp (Scale.R.val (mark b V - mark a V) ≤ Scale.R.val (clip b U (Roof.fast t') - clip a U (Roof.fast t))) (Tropic.Good q6 true true (Tropic.Op.sub q6 (Scale.R.val (mark b V) - Scale.R.val (mark a V)) q2))
     (@Tropic.Op.leSub q6 _ q2) (@Iff.mp _ _ (@RTrop.le G _ _) (@lower G κC C κH H t t' W W' X X' X'' a b h qi1 U V hv))
   have q31 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q28) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q29 q30)
   have q35 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v t.r) (Tropic.Step.one q6) q9) (@Iff.refl _) (cont h ey)
   have q46 := @Iff.mp (Scale.R.val (mark a Y - mark b Y) ≤ Scale.R.val (clip a U (Roof.fast t) - clip b U (Roof.fast t'))) (Tropic.Good q6 true true q10) (@Tropic.Op.leSub q6 _ _) (@Iff.mp _ _ (@RTrop.le G _ _)
     (@lower G κC C κH H t' t W' W X X'' X' b a (@symm G κC C κH H t t' W W' X X' X'' a b h) qi1 U Y hy))
   have q64 := Tropic.checked q6 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))))) 29 rfl rfl
   have q66 := fun (q1 : ¬AlmostEq (Scale.v t.r) q2 q3) => have q34 := (fun (q33 : ¬Tropic.Cmp q6 (Scale.v t.r) (Tropic.Step.one q6) q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q33) :); have q36 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q35) :); have q38 := (Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ (Tropic.spot_intro q6 q11 2 q8 29 rfl rfl) (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q35)
     (Tropic.Mag.rootMark q6 (Scale.v t.r)) :); have q55 := (fun (q22 : Tropic.Cmp q6 q7 q8 q10) => have q41 := (fun (q32 : Tropic.Promo q6 true q10 (q3 - (Scale.R.val (mark b V) - Scale.R.val (mark a V)))) =>
     have q37 := (Tropic.Step.cmp_link _ q7 _ _ (@Tropic.Step.promo_cmp q6 q10 _ _ q32) (Tropic.Step.cmp_link _ _ _ _ q22 q36) :); have q39 := (Tropic.Mag.plus _ _ _ _ q38 _ (@Tropic.Mag.plus q6 q11 _ _ (@Tropic.Mag.weak q6 q11 _ q7 q8 _
     (Tropic.spot_intro q6 q11 2 q8 29 rfl rfl) q10 _ (Tropic.spot_intro q6 q11 11 q10 29 rfl rfl) q22 q36 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q11 _ q7 q10 _ (Tropic.spot_intro q6 q11 11 q10 29 rfl rfl) _ _
     (@Tropic.spot_intro q6 q11 13 _ 29 rfl rfl) (@Tropic.Step.promo_cmp q6 q10 _ _ q32) (Tropic.Step.cmp_link _ _ _ _ q22 q36) (@Tropic.Mag.twoMark q6 _))) :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q6 q11 13 _ 29 rfl rfl) _ _ q23 (@Iff.mp _ _ (@Iff.refl _) (@cont G κC C κH H t t' W W' X X' X'' a b h U V (@Best.close G κC C κH H t W X X' a qi1 qi2 U V hv u))) q37 _ q39 (@Tropic.checked q6 q11 _ 29 rfl rfl) :);
     (Tropic.Mag.finish _ _ q40 :) :); have q42 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q6 q11 13 _ 29 rfl rfl) q41 :); have q48 := (fun (q45 : Tropic.Good q6 true false q10) => Tropic.Step.cmp_link _ _ _ _ q22 q36
     (Tropic.Step.sign_zero _ _ q45 q46) :); have q50 := (fun (q24 : ¬Tropic.Promo q6 false q10 q9) => have q43 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q11 0 q9 29 rfl rfl) q24 :); have q44 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))) q42 (Tropic.Pack.spot (Nat.pow 29 0)) q43 :); (Tropic.Lin.finish q6 q11 true q10 false (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.spot_intro q6 q11 11 q10 29 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10))
     (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 10)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot (Nat.pow 29 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 13))) (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q44) 0 (@Tropic.checked q6 q11 _ 29 rfl rfl) q48 :) :); have q51 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q50) :);
     have q52 := (Tropic.Step.cmp_link _ q7 _ _ q51 (Tropic.Step.cmp_link _ _ _ _ q22 q36) :); have q53 := (Tropic.Mag.plus _ _ _ _ q38 _ (@Tropic.Mag.plus q6 q11 _ _ (@Tropic.Mag.weak q6 q11 _ q7 q8 _
     (Tropic.spot_intro q6 q11 2 q8 29 rfl rfl) q10 _ (Tropic.spot_intro q6 q11 11 q10 29 rfl rfl) q22 q36 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q11 _ q7 q10 _ (Tropic.spot_intro q6 q11 11 q10 29 rfl rfl) q9 _
     (Tropic.spot_intro q6 q11 0 q9 29 rfl rfl) q51 (Tropic.Step.cmp_link _ _ _ _ q22 q36) (@Tropic.Mag.twoMark q6 _))) :); have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q11 0 q9 29 rfl rfl) _ _ q23 (@Iff.mp _ _
     (@Iff.refl _) (@cont G κC C κH H t t' W W' X X' X'' a b h U Y ey)) q52 _ q53 (@Tropic.checked q6 q11 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q54 :) :); have q56 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q6 q11 11 q10 29 rfl rfl) q55 :); have q61 := (fun (q4 : ¬Tropic.Cmp q6 q7 q8 q9) => have q57 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q11 0 q9 29 rfl rfl) q4 :);
     have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))) q56 (Tropic.Pack.spot (Nat.pow 29 0)) q57 :); have q59 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q8 _ q21) _ q58 :);
     (Tropic.Lin.finish q6 q11 false q8 true (Tropic.Pack.spot (Nat.pow 29 2)) (@Tropic.spot_intro q6 _ 2 q8 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2))
     (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 12)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.spot (Nat.pow 29 0)))) q59 0 (@Tropic.checked q6 q11 _ 29 rfl rfl) q36 :) :);
     have q62 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q61) q36 :); have q63 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q11 2 q8 29 rfl rfl) _ _ (Tropic.spot_intro q6 q11 0 q9 29 rfl rfl)
     (Classical.byContradiction q61) q36 (Tropic.Mag.twoMark q6 (Scale.v t.r)) :); have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q11 0 q9 29 rfl rfl) _ _ q23 q35 q62 _ (Tropic.Mag.plus _ _ _ _ q38 _ q63) q64 :);
     (Tropic.Mag.finish _ _ q65 :)
   exact Classical.byContradiction q66)

theorem degree (u : t.r.Mod (a.d U)) :
    b.d U - a.d U =ₐ[t.r.v] b.mark U - a.mark U := by
  have z := h.clip_gap (U := ⊥) (by simp; (set_option backward.isDefEq.respectTransparency false in
                                           have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                           have q5 := fun (q1 : ¬Scale.Mod t.r 0) => Tropic.Step.cmp_z q3 (Scale.v t.r) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 (@Eq.refl (Hy ℝ) (Tropic.Step.zero q3))
                                           exact Classical.byContradiction q5))
  rw [mark_bot,mark_bot] at z
  unfold d
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3
   let q2 := Scale.R.val (clip b U (Roof.fast t') - clip b ⊥ (Roof.fast t')) - Scale.R.val (clip a U (Roof.fast t) - clip a ⊥ (Roof.fast t))
   let q3 := Scale.R.val (mark b U) - Scale.R.val (mark a U)
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.two q6
   let q8 := q2 - q3
   have q9 := Tropic.Op.subRow q6 (Scale.R.val (clip b U (Roof.fast t'))) (Scale.R.val (clip b ⊥ (Roof.fast t')))
   have q10 := Tropic.spot_intro q6 (@Tropic.Basis.mk q6 (nat_lit 31) (@Tropic.fork q6 (nat_lit 7) (@Tropic.fork q6 (nat_lit 3) (@Tropic.fork q6 (nat_lit 1) (@Tropic.fork q6 (nat_lit 0) (fun (x31 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val (clip a ⊥ (Roof.fast t))) (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0)
     (@Scale.R.val G 0))) (fun h => Tropic.Step.one q6)) (Tropic.fork q6 2 (fun h => q8) fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip b ⊥ (Roof.fast t')))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.R.val
     (clip b ⊥ (Roof.fast t'))) fun h => Scale.R.val (clip b U (Roof.fast t'))) (Tropic.fork q6 6 (fun h => Scale.R.val (clip a U (Roof.fast t)) - Scale.R.val (clip a ⊥ (Roof.fast t))) fun h => Scale.R.val (clip a ⊥ (Roof.fast t)))))
     (@Tropic.fork q6 (nat_lit 11) (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Scale.R.val (clip a U (Roof.fast t))) fun h => q2) (Tropic.fork q6 10 (fun h => q3) fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U
     (Roof.fast t)))) (@Tropic.fork q6 (nat_lit 13) (Tropic.fork q6 12 (fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U (Roof.fast t)) - q3) fun h => Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val
     (clip a ⊥ (Roof.fast t))) (@Tropic.fork q6 (nat_lit 14) (fun (x31 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (@Scale.R.val G 0)) (fun h => Tropic.Step.zero q6)))))) 3
     (Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip b ⊥ (Roof.fast t'))) 31 rfl rfl
   have q11 := Tropic.spot_intro q6 (@Tropic.Basis.mk q6 (nat_lit 31) (@Tropic.fork q6 (nat_lit 7) (@Tropic.fork q6 (nat_lit 3) (@Tropic.fork q6 (nat_lit 1) (@Tropic.fork q6 (nat_lit 0) (fun (x31 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val (clip a ⊥ (Roof.fast t))) (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0)
     (@Scale.R.val G 0))) (fun h => Tropic.Step.one q6)) (Tropic.fork q6 2 (fun h => q8) fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip b ⊥ (Roof.fast t')))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.R.val
     (clip b ⊥ (Roof.fast t'))) fun h => Scale.R.val (clip b U (Roof.fast t'))) (Tropic.fork q6 6 (fun h => Scale.R.val (clip a U (Roof.fast t)) - Scale.R.val (clip a ⊥ (Roof.fast t))) fun h => Scale.R.val (clip a ⊥ (Roof.fast t)))))
     (@Tropic.fork q6 (nat_lit 11) (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Scale.R.val (clip a U (Roof.fast t))) fun h => q2) (Tropic.fork q6 10 (fun h => q3) fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U
     (Roof.fast t)))) (@Tropic.fork q6 (nat_lit 13) (Tropic.fork q6 12 (fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U (Roof.fast t)) - q3) fun h => Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val
     (clip a ⊥ (Roof.fast t))) (@Tropic.fork q6 (nat_lit 14) (fun (x31 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (@Scale.R.val G 0)) (fun h => Tropic.Step.zero q6)))))) 4
     (Scale.R.val (clip b ⊥ (Roof.fast t'))) 31 rfl rfl
   have q12 := Tropic.spot_intro q6 (@Tropic.Basis.mk q6 (nat_lit 31) (@Tropic.fork q6 (nat_lit 7) (@Tropic.fork q6 (nat_lit 3) (@Tropic.fork q6 (nat_lit 1) (@Tropic.fork q6 (nat_lit 0) (fun (x31 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val (clip a ⊥ (Roof.fast t))) (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0)
     (@Scale.R.val G 0))) (fun h => Tropic.Step.one q6)) (Tropic.fork q6 2 (fun h => q8) fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip b ⊥ (Roof.fast t')))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.R.val
     (clip b ⊥ (Roof.fast t'))) fun h => Scale.R.val (clip b U (Roof.fast t'))) (Tropic.fork q6 6 (fun h => Scale.R.val (clip a U (Roof.fast t)) - Scale.R.val (clip a ⊥ (Roof.fast t))) fun h => Scale.R.val (clip a ⊥ (Roof.fast t)))))
     (@Tropic.fork q6 (nat_lit 11) (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Scale.R.val (clip a U (Roof.fast t))) fun h => q2) (Tropic.fork q6 10 (fun h => q3) fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U
     (Roof.fast t)))) (@Tropic.fork q6 (nat_lit 13) (Tropic.fork q6 12 (fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U (Roof.fast t)) - q3) fun h => Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val
     (clip a ⊥ (Roof.fast t))) (@Tropic.fork q6 (nat_lit 14) (fun (x31 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (@Scale.R.val G 0)) (fun h => Tropic.Step.zero q6)))))) 5
     (Scale.R.val (clip b U (Roof.fast t'))) 31 rfl rfl
   have q13 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 q9)
   have q14 := Tropic.Op.subRow q6 (Scale.R.val (clip a U (Roof.fast t))) (Scale.R.val (clip a ⊥ (Roof.fast t)))
   have q15 := Tropic.spot_intro q6 (@Tropic.Basis.mk q6 (nat_lit 31) (@Tropic.fork q6 (nat_lit 7) (@Tropic.fork q6 (nat_lit 3) (@Tropic.fork q6 (nat_lit 1) (@Tropic.fork q6 (nat_lit 0) (fun (x31 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val (clip a ⊥ (Roof.fast t))) (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0)
     (@Scale.R.val G 0))) (fun h => Tropic.Step.one q6)) (Tropic.fork q6 2 (fun h => q8) fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip b ⊥ (Roof.fast t')))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.R.val
     (clip b ⊥ (Roof.fast t'))) fun h => Scale.R.val (clip b U (Roof.fast t'))) (Tropic.fork q6 6 (fun h => Scale.R.val (clip a U (Roof.fast t)) - Scale.R.val (clip a ⊥ (Roof.fast t))) fun h => Scale.R.val (clip a ⊥ (Roof.fast t)))))
     (@Tropic.fork q6 (nat_lit 11) (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Scale.R.val (clip a U (Roof.fast t))) fun h => q2) (Tropic.fork q6 10 (fun h => q3) fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U
     (Roof.fast t)))) (@Tropic.fork q6 (nat_lit 13) (Tropic.fork q6 12 (fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U (Roof.fast t)) - q3) fun h => Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val
     (clip a ⊥ (Roof.fast t))) (@Tropic.fork q6 (nat_lit 14) (fun (x31 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (@Scale.R.val G 0)) (fun h => Tropic.Step.zero q6)))))) 6
     (Scale.R.val (clip a U (Roof.fast t)) - Scale.R.val (clip a ⊥ (Roof.fast t))) 31 rfl rfl
   have q16 := Tropic.spot_intro q6 (@Tropic.Basis.mk q6 (nat_lit 31) (@Tropic.fork q6 (nat_lit 7) (@Tropic.fork q6 (nat_lit 3) (@Tropic.fork q6 (nat_lit 1) (@Tropic.fork q6 (nat_lit 0) (fun (x31 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val (clip a ⊥ (Roof.fast t))) (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0)
     (@Scale.R.val G 0))) (fun h => Tropic.Step.one q6)) (Tropic.fork q6 2 (fun h => q8) fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip b ⊥ (Roof.fast t')))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.R.val
     (clip b ⊥ (Roof.fast t'))) fun h => Scale.R.val (clip b U (Roof.fast t'))) (Tropic.fork q6 6 (fun h => Scale.R.val (clip a U (Roof.fast t)) - Scale.R.val (clip a ⊥ (Roof.fast t))) fun h => Scale.R.val (clip a ⊥ (Roof.fast t)))))
     (@Tropic.fork q6 (nat_lit 11) (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Scale.R.val (clip a U (Roof.fast t))) fun h => q2) (Tropic.fork q6 10 (fun h => q3) fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U
     (Roof.fast t)))) (@Tropic.fork q6 (nat_lit 13) (Tropic.fork q6 12 (fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U (Roof.fast t)) - q3) fun h => Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val
     (clip a ⊥ (Roof.fast t))) (@Tropic.fork q6 (nat_lit 14) (fun (x31 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (@Scale.R.val G 0)) (fun h => Tropic.Step.zero q6)))))) 7
     (Scale.R.val (clip a ⊥ (Roof.fast t))) 31 rfl rfl
   have q17 := Tropic.spot_intro q6 (@Tropic.Basis.mk q6 (nat_lit 31) (@Tropic.fork q6 (nat_lit 7) (@Tropic.fork q6 (nat_lit 3) (@Tropic.fork q6 (nat_lit 1) (@Tropic.fork q6 (nat_lit 0) (fun (x31 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val (clip a ⊥ (Roof.fast t))) (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0)
     (@Scale.R.val G 0))) (fun h => Tropic.Step.one q6)) (Tropic.fork q6 2 (fun h => q8) fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip b ⊥ (Roof.fast t')))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.R.val
     (clip b ⊥ (Roof.fast t'))) fun h => Scale.R.val (clip b U (Roof.fast t'))) (Tropic.fork q6 6 (fun h => Scale.R.val (clip a U (Roof.fast t)) - Scale.R.val (clip a ⊥ (Roof.fast t))) fun h => Scale.R.val (clip a ⊥ (Roof.fast t)))))
     (@Tropic.fork q6 (nat_lit 11) (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Scale.R.val (clip a U (Roof.fast t))) fun h => q2) (Tropic.fork q6 10 (fun h => q3) fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U
     (Roof.fast t)))) (@Tropic.fork q6 (nat_lit 13) (Tropic.fork q6 12 (fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U (Roof.fast t)) - q3) fun h => Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val
     (clip a ⊥ (Roof.fast t))) (@Tropic.fork q6 (nat_lit 14) (fun (x31 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (@Scale.R.val G 0)) (fun h => Tropic.Step.zero q6)))))) 8
     (Scale.R.val (clip a U (Roof.fast t))) 31 rfl rfl
   have q18 := Tropic.Lin.rzPlus _ _ _ q13 _ (Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ q17 q14)
   have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ q2 _ (@Tropic.spot_intro q6 _ 9 q2 31 rfl rfl) _ _ q15 _ _ q10 (@Tropic.Op.subRow q6 _ _))) _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ q8 _
     (@Tropic.spot_intro q6 _ 2 q8 31 rfl rfl) q3 _ (@Tropic.spot_intro q6 _ 10 q3 31 rfl rfl) q2 _ (@Tropic.spot_intro q6 _ 9 q2 31 rfl rfl) (@Tropic.Op.subRow q6 q2 q3)))
   have q20 := Tropic.Op.subRow q6 (Tropic.Step.zero q6) (Tropic.Step.zero q6)
   have q21 := Tropic.spot_intro q6 (@Tropic.Basis.mk q6 (nat_lit 31) (@Tropic.fork q6 (nat_lit 7) (@Tropic.fork q6 (nat_lit 3) (@Tropic.fork q6 (nat_lit 1) (@Tropic.fork q6 (nat_lit 0) (fun (x31 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val (clip a ⊥ (Roof.fast t))) (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0)
     (@Scale.R.val G 0))) (fun h => Tropic.Step.one q6)) (Tropic.fork q6 2 (fun h => q8) fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip b ⊥ (Roof.fast t')))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.R.val
     (clip b ⊥ (Roof.fast t'))) fun h => Scale.R.val (clip b U (Roof.fast t'))) (Tropic.fork q6 6 (fun h => Scale.R.val (clip a U (Roof.fast t)) - Scale.R.val (clip a ⊥ (Roof.fast t))) fun h => Scale.R.val (clip a ⊥ (Roof.fast t)))))
     (@Tropic.fork q6 (nat_lit 11) (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Scale.R.val (clip a U (Roof.fast t))) fun h => q2) (Tropic.fork q6 10 (fun h => q3) fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U
     (Roof.fast t)))) (@Tropic.fork q6 (nat_lit 13) (Tropic.fork q6 12 (fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U (Roof.fast t)) - q3) fun h => Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val
     (clip a ⊥ (Roof.fast t))) (@Tropic.fork q6 (nat_lit 14) (fun (x31 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (@Scale.R.val G 0)) (fun h => Tropic.Step.zero q6)))))) 14
     (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (@Scale.R.val G 0)) 31 rfl rfl
   have q22 := Tropic.spot_intro q6 (@Tropic.Basis.mk q6 (nat_lit 31) (@Tropic.fork q6 (nat_lit 7) (@Tropic.fork q6 (nat_lit 3) (@Tropic.fork q6 (nat_lit 1) (@Tropic.fork q6 (nat_lit 0) (fun (x31 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val (clip a ⊥ (Roof.fast t))) (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0)
     (@Scale.R.val G 0))) (fun h => Tropic.Step.one q6)) (Tropic.fork q6 2 (fun h => q8) fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip b ⊥ (Roof.fast t')))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.R.val
     (clip b ⊥ (Roof.fast t'))) fun h => Scale.R.val (clip b U (Roof.fast t'))) (Tropic.fork q6 6 (fun h => Scale.R.val (clip a U (Roof.fast t)) - Scale.R.val (clip a ⊥ (Roof.fast t))) fun h => Scale.R.val (clip a ⊥ (Roof.fast t)))))
     (@Tropic.fork q6 (nat_lit 11) (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Scale.R.val (clip a U (Roof.fast t))) fun h => q2) (Tropic.fork q6 10 (fun h => q3) fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U
     (Roof.fast t)))) (@Tropic.fork q6 (nat_lit 13) (Tropic.fork q6 12 (fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U (Roof.fast t)) - q3) fun h => Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val
     (clip a ⊥ (Roof.fast t))) (@Tropic.fork q6 (nat_lit 14) (fun (x31 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (@Scale.R.val G 0)) (fun h => Tropic.Step.zero q6)))))) 15
     (Tropic.Step.zero q6) 31 rfl rfl
   have q23 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 0 _ 31 rfl rfl) _ _ q21 _ _ (@Tropic.spot_intro q6 _ 13 _ 31 rfl rfl) (@Tropic.Op.subRow q6 _ _))
   have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q21 _ _ q22 _ _ q22 q20) _ q23
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 13 _ 31 rfl rfl) _ _ q16 _ _ q11 (@Tropic.Op.subRow q6 _ _))) _ q24
   have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 11 _ 31 rfl rfl) _ _ q17 _ _ q12 (@Tropic.Op.subRow q6 _ _)) _ (@Tropic.Lin.radd q6 _ _ _
     (@Tropic.spot_intro q6 _ 12 _ 31 rfl rfl) q3 _ (@Tropic.spot_intro q6 _ 10 q3 31 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 11 _ 31 rfl rfl) (@Tropic.Op.subRow q6 _ q3))) _ q25
   have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q18 _ q19) _ q26
   have q32 := Tropic.spot_intro q6 (@Tropic.Basis.mk q6 (nat_lit 31) (@Tropic.fork q6 (nat_lit 7) (@Tropic.fork q6 (nat_lit 3) (@Tropic.fork q6 (nat_lit 1) (@Tropic.fork q6 (nat_lit 0) (fun (x31 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val (clip a ⊥ (Roof.fast t))) (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0)
     (@Scale.R.val G 0))) (fun h => Tropic.Step.one q6)) (Tropic.fork q6 2 (fun h => q8) fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip b ⊥ (Roof.fast t')))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.R.val
     (clip b ⊥ (Roof.fast t'))) fun h => Scale.R.val (clip b U (Roof.fast t'))) (Tropic.fork q6 6 (fun h => Scale.R.val (clip a U (Roof.fast t)) - Scale.R.val (clip a ⊥ (Roof.fast t))) fun h => Scale.R.val (clip a ⊥ (Roof.fast t)))))
     (@Tropic.fork q6 (nat_lit 11) (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Scale.R.val (clip a U (Roof.fast t))) fun h => q2) (Tropic.fork q6 10 (fun h => q3) fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U
     (Roof.fast t)))) (@Tropic.fork q6 (nat_lit 13) (Tropic.fork q6 12 (fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U (Roof.fast t)) - q3) fun h => Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val
     (clip a ⊥ (Roof.fast t))) (@Tropic.fork q6 (nat_lit 14) (fun (x31 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (@Scale.R.val G 0)) (fun h => Tropic.Step.zero q6)))))) 1
     (Tropic.Step.one q6) 31 rfl rfl
   have q33 := Tropic.spot_intro q6 (@Tropic.Basis.mk q6 (nat_lit 31) (@Tropic.fork q6 (nat_lit 7) (@Tropic.fork q6 (nat_lit 3) (@Tropic.fork q6 (nat_lit 1) (@Tropic.fork q6 (nat_lit 0) (fun (x31 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val (clip a ⊥ (Roof.fast t))) (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0)
     (@Scale.R.val G 0))) (fun h => Tropic.Step.one q6)) (Tropic.fork q6 2 (fun h => q8) fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip b ⊥ (Roof.fast t')))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.R.val
     (clip b ⊥ (Roof.fast t'))) fun h => Scale.R.val (clip b U (Roof.fast t'))) (Tropic.fork q6 6 (fun h => Scale.R.val (clip a U (Roof.fast t)) - Scale.R.val (clip a ⊥ (Roof.fast t))) fun h => Scale.R.val (clip a ⊥ (Roof.fast t)))))
     (@Tropic.fork q6 (nat_lit 11) (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Scale.R.val (clip a U (Roof.fast t))) fun h => q2) (Tropic.fork q6 10 (fun h => q3) fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U
     (Roof.fast t)))) (@Tropic.fork q6 (nat_lit 13) (Tropic.fork q6 12 (fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U (Roof.fast t)) - q3) fun h => Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val
     (clip a ⊥ (Roof.fast t))) (@Tropic.fork q6 (nat_lit 14) (fun (x31 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (@Scale.R.val G 0)) (fun h =>
     Tropic.Step.zero q6)))))) 2 q8 31 rfl rfl
   have q34 := @Iff.mp _ (@Not (@Tropic.Cmp q6 (Scale.v t.r) (Tropic.Step.one q6) (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val
     (clip a ⊥ (Roof.fast t))) (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (@Scale.R.val G 0))))) (@Iff.refl _) z
   have q37 := Tropic.spot_intro q6 (@Tropic.Basis.mk q6 (nat_lit 31) (@Tropic.fork q6 (nat_lit 7) (@Tropic.fork q6 (nat_lit 3) (@Tropic.fork q6 (nat_lit 1) (@Tropic.fork q6 (nat_lit 0) (fun (x31 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val (clip a ⊥ (Roof.fast t))) (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0)
     (@Scale.R.val G 0))) (fun h => Tropic.Step.one q6)) (Tropic.fork q6 2 (fun h => q8) fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip b ⊥ (Roof.fast t')))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.R.val
     (clip b ⊥ (Roof.fast t'))) fun h => Scale.R.val (clip b U (Roof.fast t'))) (Tropic.fork q6 6 (fun h => Scale.R.val (clip a U (Roof.fast t)) - Scale.R.val (clip a ⊥ (Roof.fast t))) fun h => Scale.R.val (clip a ⊥ (Roof.fast t)))))
     (@Tropic.fork q6 (nat_lit 11) (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Scale.R.val (clip a U (Roof.fast t))) fun h => q2) (Tropic.fork q6 10 (fun h => q3) fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U
     (Roof.fast t)))) (@Tropic.fork q6 (nat_lit 13) (Tropic.fork q6 12 (fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U (Roof.fast t)) - q3) fun h => Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val
     (clip a ⊥ (Roof.fast t))) (@Tropic.fork q6 (nat_lit 14) (fun (x31 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (@Scale.R.val G 0)) (fun h => Tropic.Step.zero q6)))))) 12
     (Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U (Roof.fast t)) - q3) 31 rfl rfl
   have q38 := @clip_gap _ _ _ _ _ _ _ _ _ _ _ _ _ _ h qi1 _ qi2 qi3 u
   have q39 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v t.r) (Tropic.Step.one q6) (Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U (Roof.fast t)) - q3)) (@Iff.refl _) q38
   have q40 := Tropic.checked q6 (@Tropic.Basis.mk q6 (nat_lit 31) (@Tropic.fork q6 (nat_lit 7) (@Tropic.fork q6 (nat_lit 3) (@Tropic.fork q6 (nat_lit 1) (@Tropic.fork q6 (nat_lit 0) (fun (x31 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val (clip a ⊥ (Roof.fast t))) (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0)
     (@Scale.R.val G 0))) (fun h => Tropic.Step.one q6)) (Tropic.fork q6 2 (fun h => q8) fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip b ⊥ (Roof.fast t')))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.R.val
     (clip b ⊥ (Roof.fast t'))) fun h => Scale.R.val (clip b U (Roof.fast t'))) (Tropic.fork q6 6 (fun h => Scale.R.val (clip a U (Roof.fast t)) - Scale.R.val (clip a ⊥ (Roof.fast t))) fun h => Scale.R.val (clip a ⊥ (Roof.fast t)))))
     (@Tropic.fork q6 (nat_lit 11) (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Scale.R.val (clip a U (Roof.fast t))) fun h => q2) (Tropic.fork q6 10 (fun h => q3) fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U
     (Roof.fast t)))) (@Tropic.fork q6 (nat_lit 13) (Tropic.fork q6 12 (fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U (Roof.fast t)) - q3) fun h => Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val
     (clip a ⊥ (Roof.fast t))) (@Tropic.fork q6 (nat_lit 14) (fun (x31 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (@Scale.R.val G 0)) (fun h => Tropic.Step.zero q6))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))) 31 rfl rfl
   have q43 := Tropic.spot_intro q6 (@Tropic.Basis.mk q6 (nat_lit 31) (@Tropic.fork q6 (nat_lit 7) (@Tropic.fork q6 (nat_lit 3) (@Tropic.fork q6 (nat_lit 1) (@Tropic.fork q6 (nat_lit 0) (fun (x31 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val (clip a ⊥ (Roof.fast t))) (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0)
     (@Scale.R.val G 0))) (fun h => Tropic.Step.one q6)) (Tropic.fork q6 2 (fun h => q8) fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip b ⊥ (Roof.fast t')))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.R.val
     (clip b ⊥ (Roof.fast t'))) fun h => Scale.R.val (clip b U (Roof.fast t'))) (Tropic.fork q6 6 (fun h => Scale.R.val (clip a U (Roof.fast t)) - Scale.R.val (clip a ⊥ (Roof.fast t))) fun h => Scale.R.val (clip a ⊥ (Roof.fast t)))))
     (@Tropic.fork q6 (nat_lit 11) (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Scale.R.val (clip a U (Roof.fast t))) fun h => q2) (Tropic.fork q6 10 (fun h => q3) fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U
     (Roof.fast t)))) (@Tropic.fork q6 (nat_lit 13) (Tropic.fork q6 12 (fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U (Roof.fast t)) - q3) fun h => Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val
     (clip a ⊥ (Roof.fast t))) (@Tropic.fork q6 (nat_lit 14) (fun (x31 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (@Scale.R.val G 0)) (fun h => Tropic.Step.zero q6)))))) 0
     (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val (clip a ⊥ (Roof.fast t))) (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
     (fixed ℝ)) _ (@Scale.R.val G 0) (@Scale.R.val G 0))) 31 rfl rfl
   have q50 := Tropic.checked q6 (@Tropic.Basis.mk q6 (nat_lit 31) (@Tropic.fork q6 (nat_lit 7) (@Tropic.fork q6 (nat_lit 3) (@Tropic.fork q6 (nat_lit 1) (@Tropic.fork q6 (nat_lit 0) (fun (x31 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val (clip a ⊥ (Roof.fast t))) (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0)
     (@Scale.R.val G 0))) (fun h => Tropic.Step.one q6)) (Tropic.fork q6 2 (fun h => q8) fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip b ⊥ (Roof.fast t')))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.R.val
     (clip b ⊥ (Roof.fast t'))) fun h => Scale.R.val (clip b U (Roof.fast t'))) (Tropic.fork q6 6 (fun h => Scale.R.val (clip a U (Roof.fast t)) - Scale.R.val (clip a ⊥ (Roof.fast t))) fun h => Scale.R.val (clip a ⊥ (Roof.fast t)))))
     (@Tropic.fork q6 (nat_lit 11) (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Scale.R.val (clip a U (Roof.fast t))) fun h => q2) (Tropic.fork q6 10 (fun h => q3) fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U
     (Roof.fast t)))) (@Tropic.fork q6 (nat_lit 13) (Tropic.fork q6 12 (fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U (Roof.fast t)) - q3) fun h => Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val
     (clip a ⊥ (Roof.fast t))) (@Tropic.fork q6 (nat_lit 14) (fun (x31 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (@Scale.R.val G 0)) (fun h => Tropic.Step.zero q6))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))) 31 rfl rfl
   have q52 := fun (q1 : ¬AlmostEq (Scale.v t.r) q2 q3) => have q30 := (fun (q29 : ¬Tropic.Cmp q6 (Scale.v t.r) (Tropic.Step.one q6) q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q29) :); have q31 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q30) (@Tropic.Step.cmp_z q6 _ _ _ (@Iff.mp _ _ (@Iff.refl _) z)) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _ q32 _ _ q33 (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q34)
     (Tropic.Mag.rootMark q6 (Scale.v t.r)) :); have q42 := (fun (q28 : Tropic.Cmp q6 q7 q8 (Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U (Roof.fast t)) - q3)) => have q36 := (Tropic.Mag.plus _ _ _ _ q35 _
     (@Tropic.Mag.weak q6 _ _ q7 q8 _ q33 _ _ (@Tropic.spot_intro q6 _ 12 _ 31 rfl rfl) q28 q31 (@Tropic.Mag.twoMark q6 _)) :); have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ q37 _ _ q32 q39
     (Tropic.Step.cmp_link _ _ _ _ q28 q31) _ q36 q40 :); (Tropic.Mag.finish _ _ q41 :) :); have q47 := (fun (q4 : @Not (@Tropic.Cmp q6 q7 q8 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val
     (clip b ⊥ (Roof.fast t')) - Scale.R.val (clip a ⊥ (Roof.fast t))) (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (@Scale.R.val G 0))))) => have q44 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q37 q42) (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q43 q4) :); have q45 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ false q8 _ q27) _ q44 :); (Tropic.Lin.finish q6 (@Tropic.Basis.mk q6 (nat_lit 31) (@Tropic.fork q6 (nat_lit 7) (@Tropic.fork q6 (nat_lit 3) (@Tropic.fork q6 (nat_lit 1) (@Tropic.fork q6 (nat_lit 0) (fun
     (x31 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (clip b ⊥ (Roof.fast t')) - Scale.R.val (clip a ⊥ (Roof.fast t))) (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (@Scale.R.val G 0))) (fun h => Tropic.Step.one q6)) (Tropic.fork q6 2 (fun h => q8) fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip b ⊥ (Roof.fast t')))) (Tropic.fork q6 5
     (Tropic.fork q6 4 (fun h => Scale.R.val (clip b ⊥ (Roof.fast t'))) fun h => Scale.R.val (clip b U (Roof.fast t'))) (Tropic.fork q6 6 (fun h => Scale.R.val (clip a U (Roof.fast t)) - Scale.R.val (clip a ⊥ (Roof.fast t))) fun h =>
     Scale.R.val (clip a ⊥ (Roof.fast t))))) (@Tropic.fork q6 (nat_lit 11) (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Scale.R.val (clip a U (Roof.fast t))) fun h => q2) (Tropic.fork q6 10 (fun h => q3) fun h => Scale.R.val (clip b U
     (Roof.fast t')) - Scale.R.val (clip a U (Roof.fast t)))) (@Tropic.fork q6 (nat_lit 13) (Tropic.fork q6 12 (fun h => Scale.R.val (clip b U (Roof.fast t')) - Scale.R.val (clip a U (Roof.fast t)) - q3) fun h => Scale.R.val
     (clip b ⊥ (Roof.fast t')) - Scale.R.val (clip a ⊥ (Roof.fast t))) (@Tropic.fork q6 (nat_lit 14) (fun (x31 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (@Scale.R.val G 0))
     (fun h => Tropic.Step.zero q6)))))) false q8 true (Tropic.Pack.spot (Nat.pow 31 2)) (@Tropic.spot_intro q6 _ 2 q8 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot
     (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot
     (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 15))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))))))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.spot (Nat.pow 31 0)))) q45 0 (@Tropic.checked q6 _ _ 31 rfl rfl) q31 :) :); have q48 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q31 :);
     have q49 := (Tropic.Mag.plus _ _ _ _ q35 _ (@Tropic.Mag.weak q6 _ _ q7 q8 _ q33 _ _ q43 (Classical.byContradiction q47) q31 (@Tropic.Mag.twoMark q6 _)) :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ q43 _ _ q32 q34 q48 _ q49 q50 :);
     (Tropic.Mag.finish _ _ q51 :)
   exact Classical.byContradiction q52)

theorem volume :
    b.vol - a.vol =ₐ[t.r.v] b.mark ⊤ - a.mark ⊤ :=
  h.degree (a.mod_vol)

end Tilt

end Curve.Bundle
end OAI.NumberTheory.RankCircuits.Square
