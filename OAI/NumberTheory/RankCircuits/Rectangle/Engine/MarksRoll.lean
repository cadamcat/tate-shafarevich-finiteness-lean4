-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.HX.RollOps
public import OAI.NumberTheory.RankCircuits.Rectangle.Engine.Marks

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

/-- Transfer image using leak. -/
lemma Model.mark_image (h : Model X K L) (g : Model Y P Q)
    {U : X.Sub} (m : Marks X U N) (l : K ≤ N) (u : N ≤ L)
    {V : Y.Sub} {r : z.Pen p} (low : r.Sends K P) (high : r.Sends N Q)
    (adj : ∀ W M, Marks Y W M → P ≤ M →
      ∃ B, Marks X B (r.pull M) ∧ V.leak W = U.leak B) :
    Marks Y V (P ⊔ r.send N) := by
  have law W M (mw : Marks Y W M) (a : P ≤ M) : ((V.leak W) / z.unit).val =ₐ[z.G.v] z.vol M (r.send N) := by
    obtain ⟨B,b,e⟩ := adj W M mw a
    rw [e, ← r.vol]
    exact h.leak m l u b ((low.to a).pull)
  refine g.mark_if le_sup_left (sup_le g.le high.send) ?_ ?_
  · have t := law _ (P ⊔ r.send N) (g.marks le_sup_left) le_sup_left
    rw [z.vol_zero le_sup_right] at t
    rw [← Sub.leak_eq_zero]; apply (div_eq_zero_iff.mp (show _ / z.unit = 0 by (set_option backward.isDefEq.respectTransparency false in
                                                                                rename_i qi1 _
                                                                                let q2 := z.toChassis
                                                                                let q3 := Sub.leak V (tile Y (P ⊔ Rod.send r N)) / Chassis.unit q2
                                                                                have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                                let q7 := Scale.R.val (Sub.leak V (tile Y (P ⊔ Rod.send r N))) / Scale.R.val (Chassis.unit q2)
                                                                                have q9 := Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) (Scale.R.val q3) (@Scale.R.val q2.G 0)))
                                                                                have q12 := fun (q1 : ¬q3 = 0) => have q8 := (fun (q4 : Tropic.Good q6 false false q7) => q1 (@Iff.mpr _ _ (@RTrop.eq _ q3 _) q4) :); have q10 := (@Iff.mpr _
                                                                                  (¬Tropic.Good q6 false false q7) q9 q8 :); (@Iff.mp _ (@Not (@Not (@Grow (NSA.Obj.El (fixed ℝ)) _ _ (Scale.v q2.G) 1 (@HSub.hSub (NSA.Obj.El (fixed ℝ))
                                                                                                                                (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val q3) (@Scale.R.val q2.G 0))))) (@Iff.refl _)
                                                                                                                                (Tropic.Op.impApp _ _ (@Scale.R.gap _ q3 _) q10) (@Iff.mpr _ _ (@Iff.refl _) (@Iff.mp _ _ (@Iff.refl _) t)) :)
                                                                                exact Classical.byContradiction q12))).resolve_right z.unit_pos.ne'
  · have t := law _ _ g.marks_bot le_rfl
    rw [Sub.leak_bot] at t
    rw [z.vol_sup]; (set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1 _
                     let q2 := z.toChassis
                     let q3 := q2.toSettings
                     let q4 := Scale.v q3.G
                     let q5 := vol q2.toParams P (Rod.send r N)
                     let q6 := Scale.R.val (Sub.dim V / Chassis.unit q2)
                     have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                     let q10 := Tropic.Step.two q9
                     let q11 := q5 - q6
                     let q12 := max q11 0
                     let q13 := Tropic.Step.one q9
                     let q14 := Tropic.Op.sub q9 q12 q11
                     let q15 : (Tropic.Basis q9) := { base := 13, env := Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q6 - q5) fun h => q13) (Tropic.fork q9 2 (fun h => q12) fun h => q11)) (Tropic.fork q9 5
                       (Tropic.fork q9 4 (fun h => Scale.R.val (Sub.dim V) / Scale.R.val (Chassis.unit q2)) fun h => q5) (Tropic.fork q9 6 (fun h => q14) (Tropic.fork q9 7 (fun h => Tropic.Op.sub q9 q12 (Tropic.Step.zero q9)) fun h =>
                       Tropic.Step.zero q9))) }
                     have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q15 6 q14 13 rfl rfl) _ _ (Tropic.spot_intro q9 q15 3 q11 13 rfl rfl) _ _ (Tropic.spot_intro q9 q15 2 q12 13 rfl rfl) (Tropic.Op.subRow q9 q12 q11)
                     have q17 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q9 q15 _ _ (@Tropic.spot_intro q9 q15 0 _ 13 rfl rfl) q5 _ (@Tropic.spot_intro q9 q15 5 q5 13 rfl rfl) _ _ (@Tropic.spot_intro q9 q15 4 _ 13 rfl rfl)
                       (@Tropic.Op.subRow q9 _ q5))
                     have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 _ _ (@Tropic.Lin.radd q9 _ q11 _ (@Tropic.spot_intro q9 _ 3 q11 13 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 4 _ 13 rfl rfl) q5 _
                       (@Tropic.spot_intro q9 _ 5 q5 13 rfl rfl) (@Tropic.Op.subRow q9 q5 _))) _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
                     have q22 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                     let q23 := q3.bar
                     have q24 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q3.u) q23 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                     have q25 := Tropic.Step.cmp_link q9 (Scale.v q3.r) q23 q13 (And.left q22) (Tropic.Step.cmp_z _ _ _ _ q24)
                     have q28 := Tropic.spot_intro q9 q15 8 (Tropic.Step.zero q9) 13 rfl rfl
                     have q44 := @Iff.mp _ (¬Tropic.Cmp q9 q4 q13 (q6 - q5)) (@Iff.refl _) t
                     have q47 := Tropic.checked q9 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
                     have q49 := fun (q1 : ¬AlmostLE q4 q5 q6) => have q21 := (fun (q20 : ¬Tropic.Cmp q9 q4 q13 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q20) :); have q26 := (Tropic.Step.cmp_link _ _ _ _
                       (Classical.byContradiction q21) q25 :); have q34 := (fun (q27 : ¬Tropic.Good q9 false false q14) => have q29 := (Tropic.Op.maxComp q9 q11 (Tropic.Step.zero q9) q27 :);
                       have q30 := (Tropic.Lin.ofGood _ _ false q12 true _ _ (@Tropic.spot_intro q9 q15 7 _ 13 rfl rfl) q29 :); have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8)))
                       (Tropic.Lin.ofGood _ _ false q12 true _ _ q28 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))) q30 :); have q32 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q15 _ q12 _ (@Tropic.Lin.radd q9 q15 _ _
                       (@Tropic.spot_intro q9 q15 7 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q9 q15 8 _ 13 rfl rfl) q12 _ (Tropic.spot_intro q9 q15 2 q12 13 rfl rfl) (@Tropic.Op.subRow q9 q12 _))) _ q31 :);
                       (Tropic.Lin.finish q9 q15 false q12 true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q9 q15 2 q12 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7))
                       (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 13 7))))) q32 0 (@Tropic.checked q9 q15 _ 13 rfl rfl) q26 :) :); have q36 := (fun (q19 : Tropic.Cmp q9 q10 q12 q14) => Tropic.Step.cmp_link _ _ _ _ q19 q26 (Classical.byContradiction q34) :);
                       have q37 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q15 6 q14 13 rfl rfl) q36 :); have q42 := (fun (q7 : ¬Tropic.Cmp q9 q10 q12 (q6 - q5)) =>
                       have q38 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q9 q15 0 _ 13 rfl rfl) q7 :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) q37 (Tropic.Pack.spot
                       (Nat.pow 13 0)) q38 :); have q40 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q12 _ q18) _ q39 :); (Tropic.Lin.finish q9 q15 false q12 true (Tropic.Pack.spot (Nat.pow 13 2))
                       (@Tropic.spot_intro q9 _ 2 q12 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 4)))
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 13 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))))) (Tropic.Pack.plus
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.spot (Nat.pow 13 0)))) q40 0 (@Tropic.checked q9 q15 _ 13 rfl rfl) q26 :) :); have q43 := (Tropic.Step.cmp_link _ _ _ _
                       (Classical.byContradiction q42) q26 :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q15 1 q13 13 rfl rfl) _ _ (Tropic.spot_intro q9 q15 2 q12 13 rfl rfl) (Classical.byContradiction q21) q25
                       (Tropic.Mag.rootMark q9 q4) :); have q46 := (Tropic.Mag.plus _ _ _ _ q45 _ (@Tropic.Mag.weak q9 q15 q4 q10 q12 _ (Tropic.spot_intro q9 q15 2 q12 13 rfl rfl) _ _ (Tropic.spot_intro q9 q15 0 (q6 - q5) 13 rfl rfl)
                       (Classical.byContradiction q42) q26 (@Tropic.Mag.twoMark q9 q4)) :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q15 0 (q6 - q5) 13 rfl rfl) _ _
                       (Tropic.spot_intro q9 q15 1 q13 13 rfl rfl) q44 q43 _ q46 q47 :); (Tropic.Mag.finish _ _ q48 :)
                     exact Classical.byContradiction q49)

variable {d : z.Pulse p} {t : z.G.R} {U V : X.Sub}

lemma Fits.back (h : Fits X K L) (e : z.Plays d t)
    (m : Marks X U N) (l : z.sea ≤ N) :
    Marks X (U.back t) ((z.time d).pull N) := by
  intro o x hx
  rw [Sub.mem_back,El.view_roll,m _, ← z.dyeHot_truth h.hp l
    (Zone.roll_mem _ t (h.master hx)), z.hot_roll h.hp e l (h.master hx),
    z.dyeHot_truth h.hp (l.trans (z.time_sends d N).pull) (h.master hx)]

lemma Model.roll (h : Model X K L) (e : z.Plays d t)
    (m : Marks X U N) (l : K ≤ N) (r : N ≤ L) :
    Marks X (U.roll t) (K ⊔ (z.time d).send N) :=
  h.mark_image h m l r (z.time_sends d K) ((z.time_sends d N).to r)
    (fun W _ w a => ⟨_, h.back e w (h.low.trans a), U.leak_roll W t⟩)

lemma Model.rollIm (h : Model X K L) (e : z.Plays d t) :
    Marks X (X.obj.rollIm t) (K ⊔ (z.time d).send L) :=
  h.roll e h.marks_top h.le le_rfl

lemma Fits.rollIm_le (h : Fits X K L) (e : z.Plays d t)
    (m : Marks X U N) (l : z.sea ≤ N) (s : (z.time d).Sends L N) :
    X.obj.rollIm t ≤ U := by
  rw [← Sub.leak_eq_zero,HX.Obj.rollIm,Sub.leak_roll,Sub.leak_eq_zero]
  exact h.marks_top.le (h.back e m l) s.pull

end Boat
end OAI.NumberTheory.RankCircuits.Square
