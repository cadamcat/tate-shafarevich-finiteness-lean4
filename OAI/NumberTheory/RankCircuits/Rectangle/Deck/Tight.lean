-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Engine.MarksRoll
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Ink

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

lemma Model.tighten (h : Model X K L) (m : z.sea ≤ M) (sum : K ⊔ M = L)
    (cov : M ≤ (K ⊓ M) ⊔ z.earth) (num : X.num ≤ z.hot M) : Model X (K ⊓ M) M := by
  have f : Fits X (K ⊓ M) M :=
    { hp := h.hp
      low := le_inf h.low m
      le := inf_le_right
      cover := cov
      num := num
      den := by rw [z.hot_inf h.hp h.low m, inf_comm (z.hot K),← inf_assoc,
        inf_of_le_left num,h.den] }
  apply f.model
  rw [z.vol_inf,← z.vol_sup,sum]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := z.toChassis
   let q3 := q2.toSettings
   let q4 := Scale.v q3.G
   let q5 := vol q2.toParams K L
   let q6 := Scale.R.val (Stage.dim X / Chassis.unit q2)
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   let q10 := Tropic.Step.two q9
   let q11 := q5 - q6
   let q12 := max q11 0
   let q13 := Tropic.Step.one q9
   let q14 := Tropic.Op.sub q9 q12 q11
   let q15 : (Tropic.Basis q9) := { base := 13, env := Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q6 - q5) fun h => q13) (Tropic.fork q9 2 (fun h => q12) fun h => q11)) (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h =>
     Scale.R.val (Stage.dim X) / Scale.R.val (Chassis.unit q2)) fun h => q5) (Tropic.fork q9 6 (fun h => q14) (Tropic.fork q9 7 (fun h => Tropic.Op.sub q9 q12 (Tropic.Step.zero q9)) fun h => Tropic.Step.zero q9))) }
   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q15 6 q14 13 rfl rfl) _ _ (Tropic.spot_intro q9 q15 3 q11 13 rfl rfl) _ _ (Tropic.spot_intro q9 q15 2 q12 13 rfl rfl) (Tropic.Op.subRow q9 q12 q11)
   have q17 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q9 q15 _ _ (@Tropic.spot_intro q9 q15 0 _ 13 rfl rfl) q5 _ (@Tropic.spot_intro q9 q15 5 q5 13 rfl rfl) _ _ (@Tropic.spot_intro q9 q15 4 _ 13 rfl rfl) (@Tropic.Op.subRow q9 _ q5))
   have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 _ _ (@Tropic.Lin.radd q9 _ q11 _ (@Tropic.spot_intro q9 _ 3 q11 13 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 4 _ 13 rfl rfl) q5 _ (@Tropic.spot_intro q9 _ 5 q5 13 rfl rfl)
     (@Tropic.Op.subRow q9 q5 _))) _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
   have q22 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
   let q23 := q3.bar
   have q24 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q3.u) q23 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
   have q25 := Tropic.Step.cmp_link q9 (Scale.v q3.r) q23 q13 (And.left q22) (Tropic.Step.cmp_z _ _ _ _ q24)
   have q28 := Tropic.spot_intro q9 q15 8 (Tropic.Step.zero q9) 13 rfl rfl
   have q44 := @Iff.mp _ (¬Tropic.Cmp q9 q4 q13 (q6 - q5)) (@Iff.refl _) (@size qi1 _ qi2 _ _ _ _ h)
   have q47 := Tropic.checked q9 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
   have q49 := fun (q1 : ¬AlmostLE q4 q5 q6) => have q21 := (fun (q20 : ¬Tropic.Cmp q9 q4 q13 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q20) :); have q26 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) q25 :); have q34 := (fun
     (q27 : ¬Tropic.Good q9 false false q14) => have q29 := (Tropic.Op.maxComp q9 q11 (Tropic.Step.zero q9) q27 :); have q30 := (Tropic.Lin.ofGood _ _ false q12 true _ _ (@Tropic.spot_intro q9 q15 7 _ 13 rfl rfl) q29 :);
     have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Lin.ofGood _ _ false q12 true _ _ q28 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))) q30 :);
     have q32 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q15 _ q12 _ (@Tropic.Lin.radd q9 q15 _ _ (@Tropic.spot_intro q9 q15 7 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q9 q15 8 _ 13 rfl rfl) q12 _
     (Tropic.spot_intro q9 q15 2 q12 13 rfl rfl) (@Tropic.Op.subRow q9 q12 _))) _ q31 :); (Tropic.Lin.finish q9 q15 false q12 true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q9 q15 2 q12 13 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))) q32 0 (@Tropic.checked q9 q15 _ 13 rfl rfl) q26 :) :); have q36 := (fun (q19 : Tropic.Cmp q9 q10 q12 q14) => Tropic.Step.cmp_link _ _ _ _ q19 q26
     (Classical.byContradiction q34) :); have q37 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q15 6 q14 13 rfl rfl) q36 :); have q42 := (fun (q7 : ¬Tropic.Cmp q9 q10 q12 (q6 - q5)) =>
     have q38 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q9 q15 0 _ 13 rfl rfl) q7 :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) q37 (Tropic.Pack.spot
     (Nat.pow 13 0)) q38 :); have q40 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q12 _ q18) _ q39 :); (Tropic.Lin.finish q9 q15 false q12 true (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q9 _ 2 q12 13 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.spot (Nat.pow 13 0)))) q40 0
     (@Tropic.checked q9 q15 _ 13 rfl rfl) q26 :) :); have q43 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q42) q26 :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q15 1 q13 13 rfl rfl) _ _
     (Tropic.spot_intro q9 q15 2 q12 13 rfl rfl) (Classical.byContradiction q21) q25 (Tropic.Mag.rootMark q9 q4) :); have q46 := (Tropic.Mag.plus _ _ _ _ q45 _ (@Tropic.Mag.weak q9 q15 q4 q10 q12 _
     (Tropic.spot_intro q9 q15 2 q12 13 rfl rfl) _ _ (Tropic.spot_intro q9 q15 0 (q6 - q5) 13 rfl rfl) (Classical.byContradiction q42) q26 (@Tropic.Mag.twoMark q9 q4)) :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q15 0 (q6 - q5) 13 rfl rfl) _ _ (Tropic.spot_intro q9 q15 1 q13 13 rfl rfl) q44 q43 _ q46 q47 :); (Tropic.Mag.finish _ _ q48 :)
   exact Classical.byContradiction q49)

/-- Bootstrap tighter roll markers in a possibly non-full model. -/
lemma Fits.roll_mark (h : Fits X K L) {d : z.Pulse p} {t}
    (e : z.Plays d t) (k : K ≤ N) (s : (z.time d).Sends L N)
    (wide : Marks X (X.obj.rollIm t) M) (l : N ≤ M) :
    Marks X (X.obj.rollIm t) N := by
  have m := h.marks k
  rw [le_antisymm (h.rollIm_le e m (h.low.trans k) s) (m.le wide l)]
  exact m

end Boat
end OAI.NumberTheory.RankCircuits.Square
