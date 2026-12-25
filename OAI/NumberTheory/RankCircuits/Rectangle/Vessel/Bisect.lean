-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Bars
public import OAI.NumberTheory.RankCircuits.HX.BarDepth

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX DeskTheory

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}

open HX.Obj
variable {o : Obs z.G} {x y : z.Bit o}
variable {z} {X Y Z : z.Stage} {K L M N P Q : z.soil p}

namespace Model
variable (h : Model X K L) {B a : z.G.R}
include h

lemma bisect (pos : 0 < B)
    {i} (plays : z.Plays (p := p) (z.rhythm (i+i)) B)
    (half : z.Plays (p := p) (z.rhythm i) (B/2))
    (k : z.stroke (i+i) ◃ L = K)
    (len : X.dim = B * a) : X.obj.Free B a := by
  refine Sub.free_of_one len ?_ (s := B/2) (by (set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1 _
                                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                have q5 := fun (q1 : ¬0 < B / 2) => have q3 : ((B / 2) : (Scale.R z.G)) ≤ 0 := ((not_lt.mp q1) :); (lt_irrefl _ (by linear_combination q3 + (1 / 2) * pos : (0 : (Scale.R z.G)) < 0) :)
                                                exact Classical.byContradiction q5)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                          rename_i qi1 _
                                                                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                          have q5 := fun (q1 : ¬B / 2 < B) => have q3 : (B : (Scale.R z.G)) ≤ (B / 2) := ((not_lt.mp q1) :);
                                                                                            (lt_irrefl _ (by linear_combination q3 + (1 / 2) * pos : (0 : (Scale.R z.G)) < 0) :)
                                                                                          exact Classical.byContradiction q5)) ?_
  · have e := h.wind plays
    rw [← stroke,k,sup_idem] at e
    exact e.eq h.marks_bot
  change _ ≤ (X.obj.rollIm (B/2)).dim
  rw [stroke_add,Wind.mul] at k
  have hi := z.gust_le (z.rhythm i) L
  have lo := k.ge.trans (z.gust_le ..)
  have d := h.wind half
  rw [sup_of_le_right lo] at d
  have m := h.size
  rw [← z.vol_add h.link lo hi, ← k,(z.stroke i).vol] at m
  have g := h.dim d lo hi
  rw [←k,(z.stroke i).vol] at g
  have : X.dim = (X.obj.rollIm (B/2)).dim + (X.obj.rollIm (B/2)).dim := by
    rw [← div_left_inj' z.unit_pos.ne',add_div]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _
     let q2 := z.toChassis
     let q3 := q2.toParams
     let q4 := q3.toSettings
     let q5 := Chassis.unit q2
     let q6 := Stage.dim X / q5
     have q7 := Chassis.C._proof_2 q2
     have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q9 := Sub.dim (Obj.rollIm (Stage.obj X) (B / 2)) / q5
     let q10 := q9 + q9
     have q12 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q13 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q12 }
     let q14 := Tropic.Step.two q13
     let q15 := Scale.R.val q9
     let q16 := Tropic.Op.sub q13 (Scale.R.val (Stage.dim X) / Scale.R.val q5) (q15 + q15)
     let q17 := vol q3 (Wind.blow (stroke q3 i) L) L
     let q18 := Tropic.Step.one q13
     have q19 := Tropic.spot_intro q13 ({ base := 23, env := Tropic.fork q13 3 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => Scale.R.val (Sub.dim (Obj.rollIm (Stage.obj X) (B / 2)) / q5) - q17) fun h => q18) (Tropic.fork q13 2 (fun h =>
                                            q16) fun h => Scale.R.val (Sub.dim (Obj.rollIm (Stage.obj X) (B / 2))) / Scale.R.val q5)) (Tropic.fork q13 5 (Tropic.fork q13 4 (fun h => q15 + q15) fun h => Scale.R.val
       (Stage.dim X) / Scale.R.val q5) (Tropic.fork q13 6 (fun h => q17) (Tropic.fork q13 7 (fun h => q17 + q17) fun h => Scale.R.val (Stage.dim X / q5) - (q17 + q17)))) }) 3 (Scale.R.val (Sub.dim (Obj.rollIm (Stage.obj X)
       (B / 2))) / Scale.R.val q5) 23 rfl rfl
     have q20 := Tropic.spot_intro q13 ({ base := 23, env := Tropic.fork q13 3 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => Scale.R.val (Sub.dim (Obj.rollIm (Stage.obj X) (B / 2)) / q5) - q17) fun h => q18) (Tropic.fork q13 2 (fun h =>
                                            q16) fun h => Scale.R.val (Sub.dim (Obj.rollIm (Stage.obj X) (B / 2))) / Scale.R.val q5)) (Tropic.fork q13 5 (Tropic.fork q13 4 (fun h => q15 + q15) fun h => Scale.R.val
       (Stage.dim X) / Scale.R.val q5) (Tropic.fork q13 6 (fun h => q17) (Tropic.fork q13 7 (fun h => q17 + q17) fun h => Scale.R.val (Stage.dim X / q5) - (q17 + q17)))) }) 4 (q15 + q15) 23 rfl rfl
     have q21 := Tropic.Lin.radd _ _ _ _ q19 _ _ q19 _ _ q20 (@Eq.refl (Hy ℝ) (q15 + q15))
     have q22 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q13 _ q16 _ (@Tropic.spot_intro q13 _ 2 q16 23 rfl rfl) _ _ q20 _ _ (@Tropic.spot_intro q13 _ 5 _ 23 rfl rfl) (@Tropic.Op.subRow q13 _ _))
     have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q21) _ q22
     have q24 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q13 _ _ (@Tropic.Lin.radd q13 _ _ _ (@Tropic.spot_intro q13 _ 0 _ 23 rfl rfl) q17 _ (@Tropic.spot_intro q13 _ 6 q17 23 rfl rfl) _ _ q19 (@Tropic.Op.subRow q13 _ q17))) 2
     have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q13 _ _ _ (@Tropic.spot_intro q13 _ 8 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q13 _ 7 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q13 _ 5 _ 23 rfl rfl) (@Tropic.Op.subRow q13 _ _)) _ q24
     have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q13 _ q17 _ (@Tropic.spot_intro q13 _ 6 q17 23 rfl rfl) q17 _ (@Tropic.spot_intro q13 _ 6 q17 23 rfl rfl) _ _ (@Tropic.spot_intro q13 _ 7 _ 23 rfl rfl) rfl) _ q25
     have q27 := Tropic.Lin.ofZero _ _ false q16 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q26)
     let q33 := Scale.v q4.G
     let q35 := Scale.R.val q6
     let q36 := Scale.R.val q10
     have q41 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q4)))
     let q42 := q4.bar
     have q43 := @Iff.mp _ (¬Tropic.Cmp q13 (Scale.v q4.u) q42 q18) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q4)))
     have q44 := Tropic.Step.cmp_link q13 (Scale.v q4.r) q42 q18 (And.left q41) (Tropic.Step.cmp_z _ _ _ _ q43)
     have q45 := Tropic.spot_intro q13 ({ base := 23, env := Tropic.fork q13 3 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => Scale.R.val (Sub.dim (Obj.rollIm (Stage.obj X) (B / 2)) / q5) - q17) fun h => q18) (Tropic.fork q13 2 (fun h =>
                                            q16) fun h => Scale.R.val (Sub.dim (Obj.rollIm (Stage.obj X) (B / 2))) / Scale.R.val q5)) (Tropic.fork q13 5 (Tropic.fork q13 4 (fun h => q15 + q15) fun h => Scale.R.val
       (Stage.dim X) / Scale.R.val q5) (Tropic.fork q13 6 (fun h => q17) (Tropic.fork q13 7 (fun h => q17 + q17) fun h => Scale.R.val (Stage.dim X / q5) - (q17 + q17)))) }) 1 q18 23 rfl rfl
     have q46 := Tropic.spot_intro q13 ({ base := 23, env := Tropic.fork q13 3 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => Scale.R.val (Sub.dim (Obj.rollIm (Stage.obj X) (B / 2)) / q5) - q17) fun h => q18) (Tropic.fork q13 2 (fun h =>
                                            q16) fun h => Scale.R.val (Sub.dim (Obj.rollIm (Stage.obj X) (B / 2))) / Scale.R.val q5)) (Tropic.fork q13 5 (Tropic.fork q13 4 (fun h => q15 + q15) fun h => Scale.R.val
       (Stage.dim X) / Scale.R.val q5) (Tropic.fork q13 6 (fun h => q17) (Tropic.fork q13 7 (fun h => q17 + q17) fun h => Scale.R.val (Stage.dim X / q5) - (q17 + q17)))) }) 2 q16 23 rfl rfl
     have q49 := Tropic.spot_intro q13 ({ base := 23, env := Tropic.fork q13 3 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => Scale.R.val (Sub.dim (Obj.rollIm (Stage.obj X) (B / 2)) / q5) - q17) fun h => q18) (Tropic.fork q13 2 (fun h =>
                                            q16) fun h => Scale.R.val (Sub.dim (Obj.rollIm (Stage.obj X) (B / 2))) / Scale.R.val q5)) (Tropic.fork q13 5 (Tropic.fork q13 4 (fun h => q15 + q15) fun h => Scale.R.val
       (Stage.dim X) / Scale.R.val q5) (Tropic.fork q13 6 (fun h => q17) (Tropic.fork q13 7 (fun h => q17 + q17) fun h => Scale.R.val (Stage.dim X / q5) - (q17 + q17)))) }) 8 (Scale.R.val (Stage.dim X / q5) - (q17 + q17)) 23 rfl rfl
     have q50 := @Iff.mp _ (¬Tropic.Cmp q13 q33 q18 (Scale.R.val (Stage.dim X / q5) - (q17 + q17))) (@Iff.refl _) m
     have q51 := Tropic.checked q13 ({ base := 23, env := Tropic.fork q13 3 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => Scale.R.val (Sub.dim (Obj.rollIm (Stage.obj X) (B / 2)) / q5) - q17) fun h => q18) (Tropic.fork q13 2 (fun h => q16)
                                         fun h => Scale.R.val (Sub.dim (Obj.rollIm (Stage.obj X) (B / 2))) / Scale.R.val q5)) (Tropic.fork q13 5 (Tropic.fork q13 4 (fun h => q15 + q15) fun h => Scale.R.val (Stage.dim X) / Scale.R.val q5)
       (Tropic.fork q13 6 (fun h => q17) (Tropic.fork q13 7 (fun h => q17 + q17) fun h => Scale.R.val (Stage.dim X / q5) - (q17 + q17)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 2)))))) 23 rfl rfl
     have q54 := Tropic.spot_intro q13 ({ base := 23, env := Tropic.fork q13 3 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => Scale.R.val (Sub.dim (Obj.rollIm (Stage.obj X) (B / 2)) / q5) - q17) fun h => q18) (Tropic.fork q13 2 (fun h =>
                                            q16) fun h => Scale.R.val (Sub.dim (Obj.rollIm (Stage.obj X) (B / 2))) / Scale.R.val q5)) (Tropic.fork q13 5 (Tropic.fork q13 4 (fun h => q15 + q15) fun h => Scale.R.val
       (Stage.dim X) / Scale.R.val q5) (Tropic.fork q13 6 (fun h => q17) (Tropic.fork q13 7 (fun h => q17 + q17) fun h => Scale.R.val (Stage.dim X / q5) - (q17 + q17)))) }) 0 (Scale.R.val (Sub.dim (Obj.rollIm (Stage.obj X)
       (B / 2)) / q5) - q17) 23 rfl rfl
     have q60 := @Iff.mp _ (¬Tropic.Cmp q13 q33 q18 (Scale.R.val (Sub.dim (Obj.rollIm (Stage.obj X) (B / 2)) / q5) - q17)) (@Iff.refl _) g
     have q62 := Tropic.checked q13 ({ base := 23, env := Tropic.fork q13 3 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => Scale.R.val (Sub.dim (Obj.rollIm (Stage.obj X) (B / 2)) / q5) - q17) fun h => q18) (Tropic.fork q13 2 (fun h => q16)
                                         fun h => Scale.R.val (Sub.dim (Obj.rollIm (Stage.obj X) (B / 2))) / Scale.R.val q5)) (Tropic.fork q13 5 (Tropic.fork q13 4 (fun h => q15 + q15) fun h => Scale.R.val (Stage.dim X) / Scale.R.val q5)
       (Tropic.fork q13 6 (fun h => q17) (Tropic.fork q13 7 (fun h => q17 + q17) fun h => Scale.R.val (Stage.dim X / q5) - (q17 + q17)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 2)))))) 23 rfl rfl
     have q64 := fun (q1 : ¬q6 = q10) => have q31 := (fun (q29 : Tropic.Good q13 false false q16) => q1 (@Iff.mpr _ _ (@RTrop.eq _ q6 q10) (@Iff.mpr _ _ (@Tropic.Op.eqSub q13 _ _) q29)) :); have q37 := (fun (q34 : q35 = q36) => q1
       (@Iff.mpr _ _ (@RTrop.eq _ q6 q10) q34) :); have q38 := (Tropic.Op.impApp _ _ (@Scale.R.gap _ q6 q10) (Iff.mpr (@Iff.refl _) q37) :); have q40 := (fun (q32 : ¬Tropic.Cmp q13 q33 q18 q16) => @Iff.mp _ (¬¬Grow q33 1 (q35 - q36))
       (@Iff.refl _) q38 (@Iff.mpr _ _ (@Iff.refl _) q32) :); have q47 := (Tropic.Mag.weak _ _ _ _ _ _ q45 _ _ q46 (Classical.byContradiction q40) q44 (Tropic.Mag.rootMark q13 q33) :); have q53 := (fun (q28 : Tropic.Cmp q13 q14 q16
       (Scale.R.val (Stage.dim X / q5) - (q17 + q17))) => have q48 := (Tropic.Mag.plus _ _ _ _ q47 _ (@Tropic.Mag.weak q13 _ q33 q14 q16 _ q46 _ _ (@Tropic.spot_intro q13 _ 8 _ 23 rfl rfl) q28 q31 (@Tropic.Mag.twoMark q13 q33)) :);
       have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ q49 _ _ q45 q50 (Tropic.Step.cmp_link _ _ _ _ q28 q31) _ q48 q51 :); (Tropic.Mag.finish _ _ q52 :) :); have q58 := (fun (q11 : ¬Tropic.Cmp q13 q14 q16 (Scale.R.val (Sub.dim (Obj.rollIm
       (Stage.obj X) (B / 2)) / q5) - q17)) => have q55 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q54 q11) 2 :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q49 q53) _ q55 :); (Tropic.Lin.finish q13
       ({ base := 23, env := Tropic.fork q13 3 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => Scale.R.val (Sub.dim (Obj.rollIm (Stage.obj X) (B / 2)) / q5) - q17) fun h => q18) (Tropic.fork q13 2 (fun h => q16) fun h => Scale.R.val
            (Sub.dim (Obj.rollIm (Stage.obj X) (B / 2))) / Scale.R.val q5)) (Tropic.fork q13 5 (Tropic.fork q13 4 (fun h => q15 + q15) fun h => Scale.R.val (Stage.dim X) / Scale.R.val q5) (Tropic.fork q13 6 (fun h => q17) (Tropic.fork q13 7
       (fun h => q17 + q17) fun h => Scale.R.val (Stage.dim X / q5) - (q17 + q17)))) }) false q16 true (Tropic.Pack.spot (Nat.pow 23 2)) (@Tropic.spot_intro q13 _ 2 q16 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot
       (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 5)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))))) 2))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 0)) 2))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q56) 0 (@Tropic.checked q13 _ _ 23 rfl rfl) q31 :) :);
       have q59 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q58) q31 :); have q61 := (Tropic.Mag.plus _ _ _ _ q47 _ (@Tropic.Mag.weak q13 _ q33 q14 q16 _ q46 _ _ q54 (Classical.byContradiction q58) q31
       (@Tropic.Mag.twoMark q13 q33)) :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ q45 q60 q59 _ q61 q62 :); (Tropic.Mag.finish _ _ q63 :)
     exact Classical.byContradiction q64)
  linarith

lemma free_four (k : z.stroke 4 ◃ L = K) (len : X.dim = z.B * a) : X.obj.Free z.B a :=
  h.bisect (by (set_option backward.isDefEq.respectTransparency false in
                rename_i qi1 _
                let q2 := z.toSettings
                let q3 := q2.G
                let q4 := Params.B z.toParams
                have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                let q8 := Scale.v q3
                let q9 := q2.bar
                let q10 := Tropic.Step.one q7
                have q11 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q9 q10) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                have q12 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q9 q10 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q11)
                let q13 := q9 - Scale.R.val (Scale.res q3 q9)
                let q14 := Scale.R.val q4
                let q15 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q3 0) q14
                let q16 : (Tropic.Basis q7) := { base := 11, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q13) fun h => q10) (Tropic.fork q7 2 (fun h => q9) (Tropic.fork q7 3 (fun h => Scale.v q2.h) fun h =>
                                                   Tropic.Step.cost q7 (Scale.v q2.h)))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q8) fun h => Tropic.Step.cost q7 q8) (Tropic.fork q7 7 (fun h => q15) (Tropic.fork q7 8 (fun h => q14)
                  fun h => Tropic.Step.zero q7))) }
                have q17 := Tropic.spot_intro q7 q16 4 (Tropic.Step.cost q7 (Scale.v q2.h)) 11 rfl rfl
                have q18 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v q2.r) (Scale.v q2.h)) q8)
                have q19 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q18)
                have q20 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.r) (Scale.v q2.h) q10) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
                let q21 := Tropic.Step.two q7
                have q22 := Tropic.spot_intro q7 q16 3 (Scale.v q2.h) 11 rfl rfl
                have q23 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v q2.r) (Scale.v q2.h)) q8)
                have q24 := Tropic.Mag.weak _ _ _ q21 _ _ q22 _ _ q17 (Tropic.Step.cost_lb q7 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q20) q23
                have q25 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q17 q19) _ q24
                have q26 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 1 q10 11 rfl rfl))) _ q25
                have q27 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 1 q10 11 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 3 _ 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))) q12 _ q26
                  (@Tropic.checked q7 q16 _ 11 rfl rfl)
                have q28 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.h) q8 q10) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                have q29 := Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q7 q16 5 q8 11 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 6 _ 11 rfl rfl) (Tropic.Step.cost_lb q7 q8) (Tropic.Step.cmp_z _ _ _ _ q28) q23
                have q30 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q16 _ q8 _ (@Tropic.spot_intro q7 q16 6 _ 11 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q8 q18)) _ q29
                have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q16 _ _ (@Tropic.Mag.ofOne q7 q16 _ (Tropic.spot_intro q7 q16 1 q10 11 rfl rfl))) _ q30
                have q32 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q16 1 q10 11 rfl rfl) _ _ (Tropic.spot_intro q7 q16 5 q8 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))) q12 _ q31
                  (@Tropic.checked q7 q16 _ 11 rfl rfl)
                have q35 := fun (q5 : ¬Tropic.Cmp q7 q8 q9 q10) => have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q16 1 q10 11 rfl rfl) _ _ (Tropic.spot_intro q7 q16 2 q9 11 rfl rfl) q5 q12 _
                  (@Tropic.Mag.weak q7 q16 _ _ q9 _ (Tropic.spot_intro q7 q16 2 q9 11 rfl rfl) q10 _ (Tropic.spot_intro q7 q16 1 q10 11 rfl rfl) (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q11)
                  (@Tropic.Mag.leftMark q7 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q18))) (@Tropic.checked q7 q16 _ 11 rfl rfl) :); have q34 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q27 q32) q33 :);
                  (Tropic.Mag.finish _ _ q34 :)
                have q36 := Tropic.Op.impApp _ _ (@Scale.res_approx q3 _) (Classical.byContradiction q35)
                have q37 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q10 q13) (@Iff.refl _) q36
                have q39 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q16 0 q13 11 rfl rfl) _ _ (Tropic.spot_intro q7 q16 8 q14 11 rfl rfl) _ _ (Tropic.spot_intro q7 q16 2 q9 11 rfl rfl) (Tropic.Op.subRow q7 q9 q14)
                have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q16 _ (@Tropic.Lin.radd q7 q16 q15 _ (@Tropic.spot_intro q7 q16 7 q15 11 rfl rfl) q14 _ (@Tropic.spot_intro q7 q16 8 q14 11 rfl rfl) _ _
                  (@Tropic.spot_intro q7 q16 9 _ 11 rfl rfl) (@Tropic.Op.subRow q7 _ q14))) _ q39
                have q41 := Tropic.spot_intro q7 q16 9 (Tropic.Step.zero q7) 11 rfl rfl
                have q42 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q7))
                have q43 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q40) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q41 q42)
                have q46 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q7))
                have q60 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                have q61 := @Iff.mp (0 < q9) (¬Tropic.Good q7 true true q9) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q9) q60
                have q67 := fun (q1 : ¬0 < q4) => have q49 := (fun (q47 : ¬Tropic.Good q7 true true q14) => q1 (@Iff.mpr _ _ (@RTrop.lt q3 _ q4) (@Iff.mpr _ _ (@Tropic.Op.ltNot q7 _ q14) q47)) :);
                  have q50 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q7 q16 8 q14 11 rfl rfl) (Classical.byContradiction q49) :); have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 9))
                  (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q41 q46) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) q50 :); have q52 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q16 _ q15 _ (@Tropic.Lin.radd q7 q16 q15 _
                  (Tropic.spot_intro q7 q16 7 q15 11 rfl rfl) q14 _ (Tropic.spot_intro q7 q16 8 q14 11 rfl rfl) _ _ q41 (@Tropic.Op.subRow q7 _ q14))) _ q51 :); have q54 := (fun (q45 : ¬Tropic.Good q7 true false q15) =>
                  Tropic.Lin.finish q7 q16 true q15 false (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.spot_intro q7 q16 7 q15 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7))
                  (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) q52 0
                  (@Tropic.checked q7 q16 _ 11 rfl rfl) q45 :); have q56 := (fun (q44 : Tropic.Promo q7 false q9 q15) => Tropic.Step.promo_sign _ _ _ _ q44 (Classical.byContradiction q54) :); have q57 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                  (Tropic.spot_intro q7 q16 7 q15 11 rfl rfl) q56 :); have q63 := (fun (q38 : ¬Tropic.Promo q7 true q9 q13) => have q58 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q16 0 q13 11 rfl rfl) q38 :);
                  have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 7)) q57 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q58 :); (Tropic.Lin.finish q7 q16 true q9 true (Tropic.Pack.spot (Nat.pow 11 2))
                  (Tropic.spot_intro q7 q16 2 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 8)))
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q59) 0
                  (@Tropic.checked q7 q16 _ 11 rfl rfl) q61 :) :); have q64 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q63) :); have q65 := (Tropic.Step.cmp_link _ q21 _ _ q64 (Tropic.Step.cmp_z _ _ _ _ q11) :);
                  have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q37 q65 _ (@Tropic.Mag.plus q7 q16 q8 _ (@Tropic.Mag.strong q7 q16 q8 _ q10 _
                  (Tropic.spot_intro q7 q16 1 q10 11 rfl rfl) q9 _ (Tropic.spot_intro q7 q16 2 q9 11 rfl rfl) q11 q12) _ (@Tropic.Mag.weak q7 q16 q8 q21 q9 _ (Tropic.spot_intro q7 q16 2 q9 11 rfl rfl) q13 _
                  (Tropic.spot_intro q7 q16 0 q13 11 rfl rfl) q64 (Tropic.Step.cmp_z _ _ _ _ q11) (@Tropic.Mag.twoMark q7 q8))) (@Tropic.checked q7 q16 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q66 :)
                exact Classical.byContradiction q67))
    (by norm_num; exact z.plays_bar p)
    (z.plays_film p) (by norm_num; exact k) len

lemma free_eight (k : z.stroke 8 ◃ L = K)
    (len : X.dim = (2*z.B) * a) : X.obj.Free (2*z.B) a :=
  h.bisect (i := 4) (by (set_option backward.isDefEq.respectTransparency false in
                         rename_i qi1 _
                         let q2 := z.toSettings
                         let q3 := q2.G
                         have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                         let q5 := Params.B z.toParams
                         let q6 := 2 * q5
                         have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                         let q10 := Scale.v q3
                         let q11 := q2.bar
                         let q12 := Tropic.Step.one q9
                         have q13 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q2.u) q11 q12) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                         have q14 := Tropic.Step.cmp_link q9 (Scale.v q2.r) q11 q12 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q13)
                         let q15 := q11 - Scale.R.val (Scale.res q3 q11)
                         let q16 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q3 0) (Scale.R.val q6)
                         let q17 := @Tropic.Basis.mk q9 (nat_lit 19) (@Tropic.fork q9 (nat_lit 4) (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q15) fun h => q12) (Tropic.fork q9 2 (fun h => q11) (Tropic.fork q9 3 (fun h => Scale.v q2.h)
                           fun h => Tropic.Step.cost q9 (Scale.v q2.h)))) (@Tropic.fork q9 (nat_lit 7) (@Tropic.fork q9 (nat_lit 5) (fun h => q10) (@Tropic.fork q9 (nat_lit 6) (fun h => Tropic.Step.cost q9 q10) (fun (x26 : ℕ) => @HMul.hMul
                           (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q3 2) (Scale.R.val q5)))) (Tropic.fork q9 8 (fun h => Scale.R.val q5) (Tropic.fork q9 9 (fun h => q16) fun h =>
                           Tropic.Step.zero q9))))
                         have q18 := Tropic.spot_intro q9 q17 4 (Tropic.Step.cost q9 (Scale.v q2.h)) 19 rfl rfl
                         have q19 := Tropic.Mag.rootMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Scale.v q2.r) (Scale.v q2.h)) q10)
                         have q20 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q19)
                         have q21 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q2.r) (Scale.v q2.h) q12) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
                         let q22 := Tropic.Step.two q9
                         have q23 := Tropic.spot_intro q9 q17 3 (Scale.v q2.h) 19 rfl rfl
                         have q24 := Tropic.Mag.twoMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Scale.v q2.r) (Scale.v q2.h)) q10)
                         have q25 := Tropic.Mag.weak _ _ _ q22 _ _ q23 _ _ q18 (Tropic.Step.cost_lb q9 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q21) q24
                         have q26 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q18 q20) _ q25
                         have q27 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ _ _ (@Tropic.Mag.ofOne q9 _ _ (@Tropic.spot_intro q9 _ 1 q12 19 rfl rfl))) _ q26
                         have q28 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 1 q12 19 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 3 _ 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))) q14 _ q27
                           (@Tropic.checked q9 q17 _ 19 rfl rfl)
                         have q29 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q2.h) q10 q12) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                         have q30 := Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q9 q17 5 q10 19 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 6 _ 19 rfl rfl) (Tropic.Step.cost_lb q9 q10) (Tropic.Step.cmp_z _ _ _ _ q29) q24
                         have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 q17 _ q10 _ (@Tropic.spot_intro q9 q17 6 _ 19 rfl rfl) (@Tropic.Mag.rightMark q9 _ _ q10 q19)) _ q30
                         have q32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q17 _ _ (@Tropic.Mag.ofOne q9 q17 _ (Tropic.spot_intro q9 q17 1 q12 19 rfl rfl))) _ q31
                         have q33 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q17 1 q12 19 rfl rfl) _ _ (Tropic.spot_intro q9 q17 5 q10 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))) q14 _ q32
                           (@Tropic.checked q9 q17 _ 19 rfl rfl)
                         have q36 := fun (q7 : ¬Tropic.Cmp q9 q10 q11 q12) => have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q17 1 q12 19 rfl rfl) _ _ (Tropic.spot_intro q9 q17 2 q11 19 rfl rfl) q7 q14 _
                           (@Tropic.Mag.weak q9 q17 _ _ q11 _ (Tropic.spot_intro q9 q17 2 q11 19 rfl rfl) q12 _ (Tropic.spot_intro q9 q17 1 q12 19 rfl rfl) (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q13)
                           (@Tropic.Mag.leftMark q9 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q19))) (@Tropic.checked q9 q17 _ 19 rfl rfl) :); have q35 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q28 q33) q34 :);
                           (Tropic.Mag.finish _ _ q35 :)
                         have q37 := Tropic.Op.impApp _ _ (@Scale.res_approx q3 _) (Classical.byContradiction q36)
                         have q38 := @Iff.mp _ (¬Tropic.Cmp q9 q10 q12 q15) (@Iff.refl _) q37
                         have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q17 _ (@Tropic.Lin.radd q9 q17 q16 _ (@Tropic.spot_intro q9 q17 9 q16 19 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 7 _ 19 rfl rfl) _ _
                           (@Tropic.spot_intro q9 q17 10 _ 19 rfl rfl) (@Tropic.Op.subRow q9 _ _))) _ (@Tropic.Lin.rzTimes q9 q17 _ (@Tropic.Lin.radd q9 q17 q15 _ (@Tropic.spot_intro q9 q17 0 q15 19 rfl rfl) _ _
                           (@Tropic.spot_intro q9 q17 8 _ 19 rfl rfl) q11 _ (Tropic.spot_intro q9 q17 2 q11 19 rfl rfl) (@Tropic.Op.subRow q9 q11 _)) 2)
                         have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q9 q17 _ _ (@Tropic.spot_intro q9 q17 7 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 8 _ 19 rfl rfl) 1 2 (@Tropic.Op.scaleMul q9 _ _ _ 1 2 rfl
                           (@Tropic.Op.castRow q9 2))) _ q40
                         have q42 := Tropic.spot_intro q9 q17 10 (Tropic.Step.zero q9) 19 rfl rfl
                         have q43 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q9))
                         have q44 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q41) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q42 q43)
                         have q47 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q9))
                         have q62 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                         have q63 := @Iff.mp (0 < q11) (¬Tropic.Good q9 true true q11) (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) q11) q62
                         have q69 := fun (q1 : ¬0 < q6) => have q50 := (fun (q48 : @Not (@Tropic.Good q9 true true (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q3 2) (Scale.R.val q5)))) =>
                           q1 (@Iff.mpr _ _ (@RTrop.lt q3 _ q6) (@Iff.mpr _ _ (@Tropic.Op.ltNot q9 _ _) q48)) :); have q51 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q9 q17 7 _ 19 rfl rfl) (Classical.byContradiction q50) :);
                           have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q42 q47) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q51 :);
                           have q53 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q17 _ q16 _ (@Tropic.Lin.radd q9 q17 q16 _ (Tropic.spot_intro q9 q17 9 q16 19 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 7 _ 19 rfl rfl) _ _ q42
                           (@Tropic.Op.subRow q9 _ _))) _ q52 :); have q55 := (fun (q46 : ¬Tropic.Good q9 true false q16) => Tropic.Lin.finish q9 q17 true q16 false (Tropic.Pack.spot (Nat.pow 19 9))
                           (Tropic.spot_intro q9 q17 9 q16 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 19 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) q53 0 (@Tropic.checked q9 q17 _ 19 rfl rfl) q46 :); have q57 := (fun
                           (q45 : Tropic.Promo q9 false q11 q16) => Tropic.Step.promo_sign _ _ _ _ q45 (Classical.byContradiction q55) :); have q58 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q17 9 q16 19 rfl rfl) q57 :);
                           have q65 := (fun (q39 : ¬Tropic.Promo q9 true q11 q15) => have q59 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q17 0 q15 19 rfl rfl) q39 :); have q60 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 19 0))) q59 2 :); have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 9)) q58 _ q60 :); (Tropic.Lin.finish q9 q17 true q11 true (Tropic.Pack.spot (Nat.pow 19 2))
                           (Tropic.spot_intro q9 q17 2 q11 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                           (Tropic.Pack.spot (Nat.pow 19 8)) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 19 10))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 19 2)))) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) 2)))
                           (Tropic.Lin.plus _ _ _ _ _ q44 _ q61) 1 (@Tropic.checked q9 q17 _ 19 rfl rfl) q63 :) :); have q66 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q65) :);
                           have q67 := (Tropic.Step.cmp_link _ q22 _ _ q66 (Tropic.Step.cmp_z _ _ _ _ q13) :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _
                           (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) q38 q67 _ (@Tropic.Mag.plus q9 q17 q10 _ (@Tropic.Mag.strong q9 q17 q10 _ q12 _ (Tropic.spot_intro q9 q17 1 q12 19 rfl rfl) q11 _
                           (Tropic.spot_intro q9 q17 2 q11 19 rfl rfl) q13 q14) _ (@Tropic.Mag.weak q9 q17 q10 q22 q11 _ (Tropic.spot_intro q9 q17 2 q11 19 rfl rfl) q15 _ (Tropic.spot_intro q9 q17 0 q15 19 rfl rfl) q66
                           (Tropic.Step.cmp_z _ _ _ _ q13) (@Tropic.Mag.twoMark q9 q10))) (@Tropic.checked q9 q17 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q68 :)
                         exact Classical.byContradiction q69))
    (by norm_num; exact z.plays_full p)
    (by rw [show 2*z.B/2 = z.B by ring]; exact z.plays_bar p)
    (by norm_num; exact k) len

end Model

end Boat
end OAI.NumberTheory.RankCircuits.Square
