-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Initial.World
public import OAI.NumberTheory.ShaFiniteness.Initial.ProdFits
public import OAI.NumberTheory.ShaFiniteness.Initial.Cart.Bench
public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Pi

/-!
# Realifying the branch-column budget
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Growth HX Filter OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096
open Play (lip)

open SaleRow

namespace Port

variable {u : Port}
  {X Y : u.z.C.Obj} {X' Y' : HPrime → u.z.H.Obj}
  {a : u.z.curve.Bundle X X'} {b : u.z.curve.Bundle Y Y'}

private theorem rack_fits (h : RC.Fits a) (n) : RC.Fits (a.rack n) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact h.prod ih

private theorem rack_column (a : u.z.curve.Bundle X X') {n}
    (f : Fin (n+1) → X ⟶ₕ Y) (i : Fin (n+1)) :
    ∃ e, (stripe f).comp e = f i ∧ ∃ e', a.Arrow (a.rack n) e e' := by
  induction n with
  | zero =>
    rw [show i = 0 by omega]
    exact ⟨_, (f 0).comp_id, _, a.arrow_id⟩
  | succ n ih =>
    change ∃ e, ((f 0).copair (stripe (fun j => f j.succ))).comp e = f i ∧
      ∃ e', a.Arrow (a.prod (a.rack n)) e e'
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨_,by ext; simp,_,a.arrow_inl (a.rack n)⟩
    · obtain ⟨e,h,e',k⟩ := ih (fun j => f j.succ) j
      refine ⟨_,?_,_, (a.arrow_inr _).comp k⟩
      rw [← h]
      ext; simp

theorem fee_blocks {ι : Type} [Fintype ι] {n} {A B : u.W.Bundle}
    (l : u.rc.Link a A) (m : u.rc.Link b B)
    (f : Fin (n+1) → X ⟶ₕ Y) {c : ℝ}
    (h : (a.rack n).pole b (stripe f) ≤ₐ[2] u.z.G.ofReal c)
    (col : ι → (A.obj ⟶ₒ B.obj))
    (lift : ∀ i, ∃ j, col i = l.cold.map m.cold (f j)) :
    (WC.Bundle.pi fun _ : ι => A).Fee B (∑ i, (col i).comp (Stage.Obj.eval (fun _ => A.obj) i)) c := by
  obtain ⟨T,⟨k⟩⟩ := u.rc.has _ (rack_fits l.fits n)
  let g := k.cold.map m.cold (stripe f)
  have cols (i : ι) : ∃ d, col i = g.comp d ∧ A.Integral T d := by
    obtain ⟨j,hj⟩ := lift i
    obtain ⟨e,he,_,ha⟩ := rack_column a f j
    refine ⟨_,?_,l.integral k e (by (set_option backward.isDefEq.respectTransparency false in
                                     rename_i qi1
                                     let q2 := (Dock.station u.dock).toSettings
                                     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                     let q4 := Curve.Bundle.pole a (Curve.Bundle.rack a n) e
                                     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                     let q7 := Scale.v (Settings.roof (Play.z u.toPlay).toSettings).h
                                     let q8 := Tropic.Step.one q6
                                     let q9 := Scale.R.val q4
                                     let q10 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q9 (@Scale.R.val q2.G 0)
                                     have q11 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q8 q10) (@Iff.refl _) (@Curve.Bundle.Arrow.pole _ _ _ _ _ _ _ X _ X' _ a _ (@Play.instCompactCZ _) (@Curve.instGradedModified _ _ _ _ _ _ _ _
                                       (@Yard.Back.instGradedYard _) (@Yard.Back.instIsFreeYard _)) e qi1 ha _)
                                     let q13 := Tropic.Step.two q6
                                     let q14 := Tropic.Step.cost q6 2
                                     let q15 := q4 - 0
                                     let q16 := @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val q15) (@Scale.R.val q2.G 0)
                                     let q17 := Tropic.Op.sub q6 q16 q10
                                     let q18 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q14) fun h => q8) (Tropic.fork q6 2 (fun h => 2) fun h => q10)) (Tropic.fork q6 5
                                       (Tropic.fork q6 4 (fun h => q16) fun h => q9) (Tropic.fork q6 6 (fun h => Tropic.Step.zero q6) (Tropic.fork q6 7 (fun h => q17) fun h => Tropic.Op.sub q6 q16 (Tropic.Step.zero q6)))) }
                                     have q19 := Tropic.spot_intro q6 q18 6 (Tropic.Step.zero q6) 11 rfl rfl
                                     have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q18 3 q10 11 rfl rfl) _ _ q19 _ _ (Tropic.spot_intro q6 q18 5 q9 11 rfl rfl) (Tropic.Op.subRow q6 q9 (Tropic.Step.zero q6))
                                     have q21 := Tropic.Lin.ofZero _ _ false q9 _ (Tropic.Lin.rzNeg _ _ _ q20)
                                     have q25 := Tropic.Lin.ofZero _ _ false q16 _ (@Tropic.Lin.rzPlus q6 q18 _ (Tropic.Lin.rzNeg _ _ _ q20) _ (@Tropic.Lin.radd q6 q18 q17 _ (@Tropic.spot_intro q6 q18 7 q17 11 rfl rfl) q10 _
                                       (Tropic.spot_intro q6 q18 3 q10 11 rfl rfl) q16 _ (Tropic.spot_intro q6 q18 4 q16 11 rfl rfl) (@Tropic.Op.subRow q6 q16 q10)))
                                     have q26 := Tropic.Lin.ofGood _ _ false q16 false _ _ q19 rfl
                                     have q27 := Tropic.Lin.plus _ _ _ _ _ q25 (Tropic.Pack.spot (Nat.pow 11 6)) q26
                                     have q33 := ScaleSeq.Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 54 rfl)
                                     have q34 := @Iff.mp _ (¬Tropic.Cmp q6 (ScaleSeq.Ej 0) (ScaleSeq.Ej 54) q8) (@Iff.refl _) q33
                                     have q35 := Tropic.Step.cmp_link q6 (Scale.v q2.sharp) (ScaleSeq.Ej 54) q8 (@And.right _ _ (@ScaleSeq.EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q34)
                                     have q37 := Tropic.Lin.ofZero _ _ false q16 _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 8 _ 11 rfl rfl) _ _ q19 q16 _ (Tropic.spot_intro q6 q18 4 q16 11 rfl rfl)
                                       (@Tropic.Op.subRow q6 q16 _)))
                                     have q53 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q18 1 q8 11 rfl rfl)
                                     have q54 := Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.negUnit _ _ _ q53)
                                     have q58 := fun (q56 : Tropic.Good q6 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q56)
                                     have q67 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q18 2 2 11 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 q8 11 rfl rfl) _ _ (Tropic.Op.castRow q6 2)
                                     have q68 := Tropic.Lin.ofZero q6 q18 true 2 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                       (Nat.pow 11 1)) 2)))) (Tropic.Lin.rzNeg _ _ _ q67)
                                     have q71 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q6 2)
                                     have q73 := fun (q66 : ¬Tropic.Cmp q6 q13 2 q8) => have q69 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q18 1 q8 11 rfl rfl) q66 :); have q70 := (Tropic.Lin.times _ _ _ _
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q69 2 :); (Tropic.Lin.finish _ _ _ _ true _ (Tropic.spot_intro q6 q18 2 2 11 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q68 _ q70) 0
                                                                                                         (@Tropic.checked q6 q18 _ 11 rfl rfl) q71 :)
                                     have q76 := fun (q74 : Tropic.Good q6 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q6 2) (Tropic.Step.of_zero _ _ true q74)
                                     have q77 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 2 2 11 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 q8 11 rfl rfl) (Classical.byContradiction q73) q76 (Tropic.Mag.twoMark q6 q7)
                                     have q83 := fun (q1 : ¬AlmostLE 2 q4 0) => have q31 := (fun (q30 : ¬Grow 2 1 (max q15 0)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q30) :); have q32 := (@Iff.mp _ (Tropic.Cmp q6 2 q8 q16) (@RTrop.grow _ _ _ _)
                                       (Classical.byContradiction q31) :); have q42 := (fun (q36 : ¬Tropic.Good q6 false false q17) => have q38 := (Tropic.Op.maxComp q6 q10 (Tropic.Step.zero q6) q36 :);
                                       have q39 := (Tropic.Lin.ofGood _ _ false q16 false _ _ (@Tropic.spot_intro q6 q18 8 _ 11 rfl rfl) q38 :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 6)) q26 (Tropic.Pack.spot
                                       (Nat.pow 11 8)) q39 :); (Tropic.Lin.finish q6 q18 false q16 false (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q6 q18 4 q16 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6))
                                       (Tropic.Pack.spot (Nat.pow 11 8)))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q40) 0 (@Tropic.checked q6 q18 _ 11 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ q32 q35) :) :); have q44 := (fun
                                       (q29 : Tropic.Cmp q6 q13 q16 q17) => Tropic.Step.cmp_link _ _ _ _ q29 (Tropic.Step.cmp_link _ _ _ _ q32 q35) (Classical.byContradiction q42) :); have q45 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                       (Tropic.spot_intro q6 q18 7 q17 11 rfl rfl) q44 :); have q48 := (fun (q24 : ¬Tropic.Cmp q6 q13 q16 q9) => have q28 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                       (Tropic.spot_intro q6 q18 5 q9 11 rfl rfl) q24 :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q28 (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 11 7))) q45 :); (Tropic.Lin.finish q6 q18 false q16 true (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q6 q18 4 q16 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.plus
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q46) 0 (@Tropic.checked q6 q18 _ 11 rfl rfl)
                                       (Tropic.Step.cmp_link _ _ _ _ q32 q35) :) :); have q49 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q48) (Tropic.Step.cmp_link _ _ _ _ q32 q35) :); have q51 := (fun
                                       (q12 : ¬Tropic.Cmp q6 q13 q9 q10) => have q22 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q18 3 q10 11 rfl rfl) q12 :); have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                       (Nat.pow 11 6)) (Tropic.Lin.ofGood _ _ false q9 false _ _ q19 rfl) (Tropic.Pack.spot (Nat.pow 11 3)) q22 :); (Tropic.Lin.finish q6 q18 false q9 false (Tropic.Pack.spot (Nat.pow 11 5))
                                       (@Tropic.spot_intro q6 _ 5 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q23) 0
                                       (@Tropic.checked q6 q18 _ 11 rfl rfl) q49 :) :); have q52 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q51) q49 :); have q64 := (fun (q55 : Tropic.Cmp q6 q13 q14 q8) =>
                                       have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q14 11 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 q8 11 rfl rfl) q55 q58 (Tropic.Mag.twoMark q6 q7) :);
                                       have q60 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q14 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q54 _ q59) (@Tropic.checked q6 q18 _ 11 rfl rfl) :);
                                       have q61 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 1 q8 11 rfl rfl) _ _ (Tropic.spot_intro q6 q18 4 q16 11 rfl rfl) q32 q35 q60 :); have q62 := (Tropic.Mag.plus _ _ _ _ q61 _
                                       (@Tropic.Mag.plus q6 q18 q7 _ (@Tropic.Mag.weak q6 q18 q7 q13 q16 _ (Tropic.spot_intro q6 q18 4 q16 11 rfl rfl) q9 _ (Tropic.spot_intro q6 q18 5 q9 11 rfl rfl) (Classical.byContradiction q48)
                                       (Tropic.Step.cmp_link _ _ _ _ q32 q35) (Tropic.Mag.twoMark q6 q7)) _ (@Tropic.Mag.weak q6 q18 q7 q13 q9 _ (Tropic.spot_intro q6 q18 5 q9 11 rfl rfl) q10 _ (Tropic.spot_intro q6 q18 3 q10 11 rfl rfl)
                                       (Classical.byContradiction q51) q49 (Tropic.Mag.twoMark q6 q7))) :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 3 q10 11 rfl rfl) _ _
                                       (Tropic.spot_intro q6 q18 1 q8 11 rfl rfl) q11 q52 _ q62 (@Tropic.checked q6 q18 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q63 :) :); have q65 := (Tropic.Mag.weak _ _ _ q13 _ _
                                       (Tropic.spot_intro q6 q18 0 q14 11 rfl rfl) _ _ (Tropic.spot_intro q6 q18 2 2 11 rfl rfl) (Tropic.Step.cost_ub _ _ q64) q58 (Tropic.Mag.twoMark q6 q7) :); have q78 := (Tropic.Mag.plus _ _ _ _ q54 _
                                       (Tropic.Mag.plus _ _ _ _ q65 _ q77) :); have q79 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q14 11 rfl rfl) _ q78 (@Tropic.checked q6 q18 _ 11 rfl rfl) :);
                                       have q80 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 1 q8 11 rfl rfl) _ _ (Tropic.spot_intro q6 q18 4 q16 11 rfl rfl) q32 q35 q79 :); have q81 := (Tropic.Mag.plus _ _ _ _ q80 _
                                       (@Tropic.Mag.plus q6 q18 q7 _ (@Tropic.Mag.weak q6 q18 q7 q13 q16 _ (Tropic.spot_intro q6 q18 4 q16 11 rfl rfl) q9 _ (Tropic.spot_intro q6 q18 5 q9 11 rfl rfl) (Classical.byContradiction q48)
                                       (Tropic.Step.cmp_link _ _ _ _ q32 q35) (Tropic.Mag.twoMark q6 q7)) _ (@Tropic.Mag.weak q6 q18 q7 q13 q9 _ (Tropic.spot_intro q6 q18 5 q9 11 rfl rfl) q10 _ (Tropic.spot_intro q6 q18 3 q10 11 rfl rfl)
                                       (Classical.byContradiction q51) q49 (Tropic.Mag.twoMark q6 q7))) :); have q82 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) _ _
                                       (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q11 q52 _ q81 (@Tropic.checked q6 q18 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q82 :)
                                     exact Classical.byContradiction q83))⟩
    rw [hj, ← he]
    exact l.cold.map_comp k.cold m.cold _ _
  choose d hd hI using cols
  have e : (∑ i, (col i).comp (Stage.Obj.eval (fun _ => A.obj) i)) =
      g.comp (∑ i, (d i).comp (Stage.Obj.eval _ i)) := by
    ext
    simp [hd]
  refine Eq.mpr (congrArg (fun f => (WC.Bundle.pi fun _ : ι => A).Fee B f c) e) ?_
  exact (k.fee m _ h).comp_integral
    (WC.Bundle.Integral.sum fun i _ => (hI i).comp (WC.Bundle.integral_eval (fun _ => A) i))

end OAI.NumberTheory.ShaFiniteness.Init.Port
