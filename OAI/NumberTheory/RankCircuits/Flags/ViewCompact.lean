-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.View
public import OAI.NumberTheory.RankCircuits.Flags.Extract
public import OAI.NumberTheory.RankCircuits.Flags.Prox
public import OAI.NumberTheory.RankCircuits.Flags.Mesh
public import OAI.NumberTheory.RankCircuits.Rich.Stock
public import OAI.NumberTheory.RankCircuits.Rich.Round

/-!
# Projection in boxes at reduced precision
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena
open NSA Growth HX
set_option synthInstance.maxSize 4096
variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ}

namespace Obj

variable {s : Grain G} {d : ℝˢ} (V : (C.views g).Obj)

/-- Rounding at mesh tiny for the view is invisible. -/
theorem project_round {X : V.carrier.Flag} (w : X.Within s.lo s.hi)
    (u : s.Pick) (hd : g.Tiny d) (f : s.Fine d)
    {hx : X.Fits g} {hy : (X.round u).Fits g} :
    V.project (X.round u) hy = V.project X hx := by
  have m : g.Mod d := by (set_option backward.isDefEq.respectTransparency false in
                          have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          have q3 := @Iff.mp _ (¬Tropic.Cmp { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } (Scale.v g)
                            (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) d) (Iff.refl (¬Grow (Scale.v g) 1 d)) hd
                          have q4 := Tropic.spot_intro ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 })
                            ({ base := 5, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } 0 (fun h =>
                                 Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) fun h => d }) 0
                            (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) 5 rfl rfl
                          have q5 := Tropic.spot_intro ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 })
                            ({ base := 5, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } 0 (fun h =>
                                 Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) fun h => d }) 1 d 5 rfl rfl
                          have q8 := Tropic.checked ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 })
                            ({ base := 5, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } 0 (fun h =>
                                 Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) fun h => d }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
                          have q10 := fun (q1 : ¬Scale.Mod g d) => have q6 := (Tropic.Step.cmp_z ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) (Scale.v g) d
                            (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) q1 :); have q7 := (Tropic.Mag.strong _ _ (Scale.v g) _ _ _ q5 _ _ q4 q3 q6 :);
                            have q9 := (Tropic.Mag.forceOut _ _ _ _ _ _ q4 _ _ q5 q1 (Tropic.Step.cmp_z _ _ _ _ q3) _ q7 q8 :); (Tropic.Mag.finish _ _ q9 :)
                          exact Classical.byContradiction q10)
  obtain ⟨l,r⟩ := w.round_bounds u f (V.up m)
  have l' := V.project_mono (hx := hx.shift m.neg) (hy := hy) l
  have r' := V.project_mono (hx := hy) (hy := hx.shift m) r
  rw [V.project_shift hx m.neg,show g.res (-d) = 0 by (set_option backward.isDefEq.respectTransparency false in
                                                       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                       let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                       let q5 := Tropic.Step.one q4
                                                       let q7 := Tropic.Step.two q4
                                                       let q8 := Scale.R.val (Scale.res g (-d))
                                                       let q9 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q8 (@Scale.R.val g 0)
                                                       let q10 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => -d - q8) (Tropic.fork q4 1 (fun h => q5) fun h => q9)) (Tropic.fork q4 4
                                                         (Tropic.fork q4 3 (fun h => q8) fun h => -d) (Tropic.fork q4 5 (fun h => d) fun h => Tropic.Step.zero q4)) }
                                                       have q11 := Tropic.spot_intro q4 q10 6 (Tropic.Step.zero q4) 11 rfl rfl
                                                       have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q10 4 (-d) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 5 d 11 rfl rfl) _ _ q11 (Tropic.Op.negRow q4 d)
                                                       have q13 := Tropic.Lin.ofZero _ _ false (-d) _ (Tropic.Lin.rzNeg _ _ _ q12)
                                                       have q14 := Tropic.Lin.ofGood _ _ false (-d) true _ _ q11 rfl
                                                       have q20 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v g) q5 d) (Iff.refl (¬Grow (Scale.v g) 1 d)) hd
                                                       have q24 := fun (q2 : ¬Tropic.Cmp q4 (Scale.v g) (-d) q5) => have q18 := (fun (q6 : ¬Tropic.Cmp q4 q7 (-d) d) => have q15 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                         (Tropic.spot_intro q4 q10 5 d 11 rfl rfl) q6 :); have q16 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) q14 (Tropic.Pack.spot
                                                         (Nat.pow 11 5)) q15 :); (Tropic.Lin.finish q4 q10 false (-d) true (Tropic.Pack.spot (Nat.pow 11 4)) (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Pack.plus
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q16) 0 (@Tropic.checked q4 q10 _ 11 rfl rfl)
                                                         (Tropic.Step.cmp_z _ _ _ _ q2) :) :); have q19 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q18) (Tropic.Step.cmp_z _ _ _ _ q2) :); have q21 := (Tropic.Mag.strong _ _
                                                         (Scale.v g) _ _ _ (Tropic.spot_intro q4 q10 1 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 4 (-d) 11 rfl rfl) q2 (Tropic.Step.cmp_z _ _ _ _ q20) :);
                                                         have q22 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q10 4 (-d) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 5 d 11 rfl rfl) (Classical.byContradiction q18)
                                                         (Tropic.Step.cmp_z _ _ _ _ q2) (Tropic.Mag.twoMark q4 (Scale.v g)) :); have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 5 d 11 rfl rfl) _ _
                                                         (@Tropic.spot_intro q4 _ 1 q5 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) hd) q19 _ (Tropic.Mag.plus _ _ _ _ q21 _ q22) (@Tropic.checked q4 q10 _ 11 rfl rfl) :);
                                                         (Tropic.Mag.finish _ _ q23 :)
                                                       have q25 := Tropic.Op.impApp _ _ (@Scale.res_approx g (-d)) (Classical.byContradiction q24)
                                                       have q26 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v g) q5 (-d - q8)) (@Iff.refl _) q25
                                                       have q28 := Tropic.Lin.ofZero _ _ false q8 _ (@Tropic.Lin.rzPlus q4 q10 _ q12 _ (@Tropic.Lin.radd q4 q10 _ _ (@Tropic.spot_intro q4 q10 0 _ 11 rfl rfl) q8 _
                                                         (Tropic.spot_intro q4 q10 3 q8 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 4 (-d) 11 rfl rfl) (@Tropic.Op.subRow q4 _ q8)))
                                                       have q29 := Tropic.Lin.plus _ _ _ _ _ q28 (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Lin.ofGood _ _ false q8 false _ _ q11 rfl)
                                                       have q44 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzNeg q4 q10 _ (@Tropic.Lin.radd q4 q10 q9 _ (Tropic.spot_intro q4 q10 2 q9 11 rfl rfl) _ _ q11 q8 _
                                                         (Tropic.spot_intro q4 q10 3 q8 11 rfl rfl) (@Tropic.Op.subRow q4 q8 _)))
                                                       have q59 := fun (q1 : ¬Scale.res g (-d) = 0) => have q33 := (fun (q32 : Tropic.Good q4 false false q8) => q1 (@Iff.mpr _ _ (@RTrop.eq g _ _) q32) :); have q36 := (fun
                                                         (q34 : ¬Tropic.Cmp q4 (Scale.v g) q5 q9) => @Iff.mp _ (¬¬Grow (Scale.v g) 1 q9) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.R.gap g _ _) (@Iff.mpr _ _ (@Iff.refl _) q33))
                                                         (@Iff.mpr _ _ (@Iff.refl _) q34) :); have q37 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q10 1 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 2 q9 11 rfl rfl)
                                                         (Classical.byContradiction q36) (Tropic.Step.cmp_z _ _ _ _ q20) (Tropic.Mag.rootMark q4 (Scale.v g)) :); have q38 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36)
                                                         (Tropic.Step.cmp_z _ _ _ _ q20) :); have q48 := (fun (q43 : ¬Tropic.Cmp q4 q7 q9 q8) => have q45 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                         (Tropic.spot_intro q4 q10 3 q8 11 rfl rfl) q43 :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Lin.ofGood _ _ false q9 false _ _ q11 rfl)
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q45 :); (Tropic.Lin.finish q4 q10 false q9 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q4 q10 2 q9 11 rfl rfl)
                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 11 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Lin.plus _ _ _ _ _ q44 _ q46) 0
                                                         (@Tropic.checked q4 q10 _ 11 rfl rfl) q38 :) :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q10 2 q9 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 3 q8 11 rfl rfl)
                                                         (Classical.byContradiction q48) q38 (Tropic.Mag.rootMark q4 q7) :); have q51 := (fun (q30 : Tropic.Cmp q4 q7 q8 d) => have q41 := (fun (q31 : Tropic.Cmp q4 q7 q9 d) =>
                                                         have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q10 2 q9 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 5 d 11 rfl rfl) q31 q38 (Tropic.Mag.twoMark q4 (Scale.v g)) :);
                                                         have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q10 5 d 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 1 q5 11 rfl rfl) q20 (Tropic.Step.cmp_link _ _ _ _ q30 q33) _
                                                         (Tropic.Mag.plus _ _ _ _ q37 _ q39) (@Tropic.checked q4 q10 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q40 :) :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _
                                                         (Tropic.spot_intro q4 q10 3 q8 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 5 d 11 rfl rfl) q30 q33 (Tropic.Mag.rootMark q4 q7) :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                         (Tropic.spot_intro q4 q10 5 d 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 2 q9 11 rfl rfl) q41 (Tropic.Step.cmp_link _ _ _ _ q30 q33) _ (Tropic.Mag.plus _ _ _ _ q42 _ q49)
                                                         (@Tropic.checked q4 q10 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q50 :) :); have q52 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q10 5 d 11 rfl rfl) q51 :);
                                                         have q56 := (fun (q27 : ¬Tropic.Cmp q4 q7 q8 (-d - q8)) => have q53 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q10 0 (-d - q8) 11 rfl rfl) q27 :);
                                                         have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q52 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q53 :);
                                                         (Tropic.Lin.finish q4 q10 false q8 false (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q4 q10 3 q8 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.spot (Nat.pow 11 6)))
                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q54) 0
                                                         (@Tropic.checked q4 q10 _ 11 rfl rfl) q33 :) :); have q57 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q56) q33 :); have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                         (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q26 q57 _ (@Tropic.Mag.plus q4 q10 _ _ q37 _ (@Tropic.Mag.plus q4 q10 _ _
                                                         (@Tropic.Mag.weak q4 q10 _ q7 q8 _ (Tropic.spot_intro q4 q10 3 q8 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 0 (-d - q8) 11 rfl rfl) (Classical.byContradiction q56) q33
                                                         (Tropic.Mag.twoMark q4 (Scale.v g))) _ (@Tropic.Mag.weak q4 q10 _ q7 q9 _ (Tropic.spot_intro q4 q10 2 q9 11 rfl rfl) q8 _ (Tropic.spot_intro q4 q10 3 q8 11 rfl rfl)
                                                         (Classical.byContradiction q48) q38 (Tropic.Mag.twoMark q4 (Scale.v g))))) (@Tropic.checked q4 q10 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q58 :)
                                                       exact Classical.byContradiction q59), Pt.shift_zero] at l'
  rw [V.project_shift hx m,show g.res d = 0 by (set_option backward.isDefEq.respectTransparency false in
                                                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                let q5 := Tropic.Step.two q4
                                                let q6 := Scale.R.val (Scale.res g d)
                                                let q7 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q6 (@Scale.R.val g 0)
                                                have q8 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => d) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q7)) (Tropic.fork q4 3 (fun h =>
                                                  Tropic.Step.zero q4) (Tropic.fork q4 4 (fun h => q6) fun h => d - q6)) }) 2 q7 11 rfl rfl
                                                have q9 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => d) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q7)) (Tropic.fork q4 3 (fun h =>
                                                  Tropic.Step.zero q4) (Tropic.fork q4 4 (fun h => q6) fun h => d - q6)) }) 3 (Tropic.Step.zero q4) 11 rfl rfl
                                                have q10 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => d) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q7)) (Tropic.fork q4 3 (fun h =>
                                                  Tropic.Step.zero q4) (Tropic.fork q4 4 (fun h => q6) fun h => d - q6)) }) 4 q6 11 rfl rfl
                                                have q11 := Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 (Tropic.Op.subRow q4 q6 (Tropic.Step.zero q4))
                                                have q12 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl) q6 _ q10 d _ (@Tropic.spot_intro q4 _ 0 d 11 rfl rfl) (@Tropic.Op.subRow q4 d q6))
                                                have q13 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q11) _ q12
                                                have q14 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q7 _ q13) (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Lin.ofGood _ _ false q7 false _ _ q9 rfl)
                                                have q17 := Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) q6 (@Scale.R.val g 0)))
                                                have q24 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v g) (Tropic.Step.one q4) (d - q6)) (@Iff.refl _) (Tropic.Op.impApp _ _ (@Scale.res_approx g d) m)
                                                have q26 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => d) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q7)) (Tropic.fork q4 3 (fun h =>
                                                  Tropic.Step.zero q4) (Tropic.fork q4 4 (fun h => q6) fun h => d - q6)) }) 5 (d - q6) 11 rfl rfl
                                                have q27 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => d) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q7)) (Tropic.fork q4 3 (fun h =>
                                                  Tropic.Step.zero q4) (Tropic.fork q4 4 (fun h => q6) fun h => d - q6)) }) 1 (Tropic.Step.one q4) 11 rfl rfl
                                                have q29 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => d) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q7)) (Tropic.fork q4 3 (fun h =>
                                                  Tropic.Step.zero q4) (Tropic.fork q4 4 (fun h => q6) fun h => d - q6)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                  (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) 11 rfl rfl
                                                have q32 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => d) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q7)) (Tropic.fork q4 3 (fun h =>
                                                  Tropic.Step.zero q4) (Tropic.fork q4 4 (fun h => q6) fun h => d - q6)) }) 0 d 11 rfl rfl
                                                have q37 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v g) (Tropic.Step.one q4) d) (Iff.refl (¬Grow (Scale.v g) 1 d)) hd
                                                have q39 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => d) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q7)) (Tropic.fork q4 3 (fun h =>
                                                  Tropic.Step.zero q4) (Tropic.fork q4 4 (fun h => q6) fun h => d - q6)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                  (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) 11 rfl rfl
                                                have q41 := fun (q1 : ¬Scale.res g d = 0) => have q19 := (fun (q18 : Tropic.Good q4 false false q6) => q1 (@Iff.mpr _ _ (@RTrop.eq g _ _) q18) :); have q20 := (@Iff.mpr _
                                                  (¬Tropic.Good q4 false false q6) q17 q19 :); have q21 := (Tropic.Op.impApp _ _ (@Scale.R.gap g (Scale.res g d) 0) q20 :); have q23 := (fun (q16 : ¬Tropic.Cmp q4 (Scale.v g)
                                                  (Tropic.Step.one q4) q7) => @Iff.mp _ (¬¬Grow (Scale.v g) 1 q7) (@Iff.refl _) q21 (@Iff.mpr _ _ (@Iff.refl _) q16) :); have q25 := (Tropic.Step.cmp_link _ _ _ _
                                                  (Classical.byContradiction q23) (Tropic.Step.cmp_z _ _ _ _ q24) :); have q31 := (fun (q15 : Tropic.Cmp q4 q5 q7 (d - q6)) => have q28 := (Tropic.Mag.plus _ _ _ _
                                                  (@Tropic.Mag.weak q4 _ _ _ _ _ q27 q7 _ q8 (Classical.byContradiction q23) (Tropic.Step.cmp_z _ _ _ _ q24) (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 _ _ q5 q7 _ q8 _ _ q26 q15 q25
                                                  (@Tropic.Mag.twoMark q4 _)) :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ q26 _ _ q27 q24 (Tropic.Step.cmp_link _ _ _ _ q15 q25) _ q28 q29 :); (Tropic.Mag.finish _ _ q30 :) :);
                                                  have q35 := (fun (q2 : ¬Tropic.Cmp q4 q5 q7 d) => have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q32 q2)
                                                  (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q26 q31) :); (Tropic.Lin.finish q4
                                                  ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => d) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q7)) (Tropic.fork q4 3 (fun h => Tropic.Step.zero q4)
                                                  (Tropic.fork q4 4 (fun h => q6) fun h => d - q6)) }) false q7 true (Tropic.Pack.spot (Nat.pow 11 2)) (@Tropic.spot_intro q4 _ 2 q7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 11 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 11 0)))))) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.spot (Nat.pow 11 5))))
                                                  (Tropic.Lin.plus _ _ _ _ _ q14 _ q33) 0 (@Tropic.checked q4 _ _ 11 rfl rfl) q25 :) :); have q36 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q25 :);
                                                  have q38 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ _ _ _ _ q27 q7 _ q8 (Classical.byContradiction q23) (Tropic.Step.cmp_z _ _ _ _ q24) (@Tropic.Mag.rootMark q4 _)) _
                                                  (@Tropic.Mag.weak q4 _ _ q5 q7 _ q8 d _ q32 (Classical.byContradiction q35) q25 (@Tropic.Mag.twoMark q4 _)) :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ q32 _ _ q27 q37 q36 _ q38 q39 :);
                                                  (Tropic.Mag.finish _ _ q40 :)
                                                exact Classical.byContradiction q41), Pt.shift_zero] at r'
  exact le_antisymm r' l'

theorem exists_project_on {b} (lo : s.lo = -b) (hi : s.hi = b)
    (m : g.Mod b) (hd : g.Tiny d) (f : s.Fine d) {p : V.Pt} (hp : p.box (g.res b)) :
    ∃ X hx, X.On s ∧ V.project X hx = p := by
  obtain ⟨X,hx,w,rfl⟩ := V.exists_project_box m (by (set_option backward.isDefEq.respectTransparency false in
                                                     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                     have q4 := Tropic.spot_intro q3 ({ base := 19, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Grain.lo s) (Grain.hi s)) fun h => Grain.hi s)
                                                                                          (Tropic.fork q3 2 (fun h => Grain.lo s) fun h => -b)) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => b) fun h => Tropic.Step.zero q3) (Tropic.fork q3 6
                                                       (fun h => Tropic.Op.sub q3 (Grain.lo s) (-b)) fun h => Tropic.Op.sub q3 (Grain.hi s) b)) }) 6 (Tropic.Op.sub q3 (Grain.lo s) (-b)) 19 rfl rfl
                                                     have q5 := Tropic.spot_intro q3 ({ base := 19, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Grain.lo s) (Grain.hi s)) fun h => Grain.hi s)
                                                                                          (Tropic.fork q3 2 (fun h => Grain.lo s) fun h => -b)) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => b) fun h => Tropic.Step.zero q3) (Tropic.fork q3 6
                                                       (fun h => Tropic.Op.sub q3 (Grain.lo s) (-b)) fun h => Tropic.Op.sub q3 (Grain.hi s) b)) }) 3 (-b) 19 rfl rfl
                                                     have q6 := Tropic.spot_intro q3 ({ base := 19, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Grain.lo s) (Grain.hi s)) fun h => Grain.hi s)
                                                                                          (Tropic.fork q3 2 (fun h => Grain.lo s) fun h => -b)) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => b) fun h => Tropic.Step.zero q3) (Tropic.fork q3 6
                                                       (fun h => Tropic.Op.sub q3 (Grain.lo s) (-b)) fun h => Tropic.Op.sub q3 (Grain.hi s) b)) }) 2 (Grain.lo s) 19 rfl rfl
                                                     have q7 := Tropic.Lin.radd _ _ _ _ q4 _ _ q5 _ _ q6 (Tropic.Op.subRow q3 (Grain.lo s) (-b))
                                                     have q8 := Tropic.spot_intro q3 ({ base := 19, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Grain.lo s) (Grain.hi s)) fun h => Grain.hi s)
                                                                                          (Tropic.fork q3 2 (fun h => Grain.lo s) fun h => -b)) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => b) fun h => Tropic.Step.zero q3) (Tropic.fork q3 6
                                                       (fun h => Tropic.Op.sub q3 (Grain.lo s) (-b)) fun h => Tropic.Op.sub q3 (Grain.hi s) b)) }) 7 (Tropic.Op.sub q3 (Grain.hi s) b) 19 rfl rfl
                                                     have q9 := Tropic.spot_intro q3 ({ base := 19, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Grain.lo s) (Grain.hi s)) fun h => Grain.hi s)
                                                                                          (Tropic.fork q3 2 (fun h => Grain.lo s) fun h => -b)) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => b) fun h => Tropic.Step.zero q3) (Tropic.fork q3 6
                                                       (fun h => Tropic.Op.sub q3 (Grain.lo s) (-b)) fun h => Tropic.Op.sub q3 (Grain.hi s) b)) }) 4 b 19 rfl rfl
                                                     have q10 := Tropic.spot_intro q3 ({ base := 19, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Grain.lo s) (Grain.hi s)) fun h => Grain.hi s)
                                                                                           (Tropic.fork q3 2 (fun h => Grain.lo s) fun h => -b)) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => b) fun h => Tropic.Step.zero q3)
                                                       (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 (Grain.lo s) (-b)) fun h => Tropic.Op.sub q3 (Grain.hi s) b)) }) 1 (Grain.hi s) 19 rfl rfl
                                                     have q11 := Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 (Tropic.Op.subRow q3 (Grain.hi s) b)
                                                     have q12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q7) _ q11
                                                     have q13 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 0 _ 19 rfl rfl) _ _ q10 _ _ q6 (@Tropic.Op.subRow q3 _ _)) _
                                                       (@Tropic.Lin.radd q3 _ _ _ q5 b _ q9 _ _ (@Tropic.spot_intro q3 _ 5 _ 19 rfl rfl) (@Tropic.Op.negRow q3 b))
                                                     have q14 := Tropic.Lin.ofZero _ _ true b _ (Tropic.Lin.rzPlus _ _ _ q13 _ q12)
                                                     have q15 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                                                     have q16 := Tropic.spot_intro q3 ({ base := 19, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Grain.lo s) (Grain.hi s)) fun h => Grain.hi s)
                                                                                           (Tropic.fork q3 2 (fun h => Grain.lo s) fun h => -b)) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => b) fun h => Tropic.Step.zero q3)
                                                       (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 (Grain.lo s) (-b)) fun h => Tropic.Op.sub q3 (Grain.hi s) b)) }) 5 (Tropic.Step.zero q3) 19 rfl rfl
                                                     have q17 := Tropic.Lin.ofGood _ _ _ b _ _ _ q16 (Tropic.Step.of_zero _ _ false q15)
                                                     have q18 := Tropic.Lin.plus _ _ _ _ _ q14 (Tropic.Pack.spot (Nat.pow 19 5)) q17
                                                     have q19 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q3 _ _) lo)
                                                     have q20 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q3 _ b) hi)
                                                     have q21 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Lin.ofGood _ _ _ b _ _ _ q4 q19) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))
                                                       (Tropic.Lin.ofGood _ _ _ b _ _ _ q8 q20)
                                                     have q22 := Tropic.spot_intro q3 ({ base := 19, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Grain.lo s) (Grain.hi s)) fun h => Grain.hi s)
                                                                                           (Tropic.fork q3 2 (fun h => Grain.lo s) fun h => -b)) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => b) fun h => Tropic.Step.zero q3)
                                                       (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 (Grain.lo s) (-b)) fun h => Tropic.Op.sub q3 (Grain.hi s) b)) }) 0 (Tropic.Op.sub q3 (Grain.lo s) (Grain.hi s)) 19 rfl rfl
                                                     have q23 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (Grain.lo s) (Grain.hi s))) (Tropic.Op.leSub q3 (Grain.lo s) (Grain.hi s)) (@Grain.lo_le_hi G s)
                                                     have q24 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Lin.ofGood _ _ _ b _ _ _ q22 q23) _ q21
                                                     have q25 := Tropic.checked q3 ({ base := 19, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Grain.lo s) (Grain.hi s)) fun h => Grain.hi s)
                                                                                        (Tropic.fork q3 2 (fun h => Grain.lo s) fun h => -b)) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => b) fun h => Tropic.Step.zero q3) (Tropic.fork q3 6
                                                       (fun h => Tropic.Op.sub q3 (Grain.lo s) (-b)) fun h => Tropic.Op.sub q3 (Grain.hi s) b)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) (Tropic.Pack.spot (Nat.pow 19 5)))
                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))))
                                                       (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 4)) 2))) 19 rfl rfl
                                                     have q27 := fun (q1 : ¬0 ≤ b) => Tropic.Lin.finish q3 ({ base := 19, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Grain.lo s) (Grain.hi s))
                                                                                                                fun h => Grain.hi s) (Tropic.fork q3 2 (fun h => Grain.lo s) fun h => -b)) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => b)
                                                       fun h => Tropic.Step.zero q3) (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 (Grain.lo s) (-b)) fun h => Tropic.Op.sub q3 (Grain.hi s) b)) }) true b false (Tropic.Pack.spot
                                                       (Nat.pow 19 4)) q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot
                                                       (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4)))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot
                                                       (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 4)))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q24) 1 q25 q1
                                                     exact Classical.byContradiction q27)) hp
  have u := X.round_on s.ends
  have r := u.within.fits (g := g) (by (set_option backward.isDefEq.respectTransparency false in
                                        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                        let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                        have q4 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v g) (Tropic.Step.one q3) d) (Iff.refl (¬Grow (Scale.v g) 1 d)) hd
                                        have q6 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) (Tropic.fork q3 1 (fun h => Grain.lo s) fun h => b)) (Tropic.fork q3 3 (fun h =>
                                          -b) (Tropic.fork q3 4 (fun h => Tropic.Step.zero q3) fun h => Tropic.Op.sub q3 (Grain.lo s) (-b))) }) 3 (-b) 11 rfl rfl
                                        have q7 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) (Tropic.fork q3 1 (fun h => Grain.lo s) fun h => b)) (Tropic.fork q3 3 (fun h =>
                                          -b) (Tropic.fork q3 4 (fun h => Tropic.Step.zero q3) fun h => Tropic.Op.sub q3 (Grain.lo s) (-b))) }) 2 b 11 rfl rfl
                                        have q8 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) (Tropic.fork q3 1 (fun h => Grain.lo s) fun h => b)) (Tropic.fork q3 3 (fun h =>
                                          -b) (Tropic.fork q3 4 (fun h => Tropic.Step.zero q3) fun h => Tropic.Op.sub q3 (Grain.lo s) (-b))) }) 4 (Tropic.Step.zero q3) 11 rfl rfl
                                        have q9 := Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 (Tropic.Op.negRow q3 b)
                                        have q10 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 5 _ 11 rfl rfl) _ _ q6 _ _ (@Tropic.spot_intro q3 _ 1 _ 11 rfl rfl) (@Tropic.Op.subRow q3 _ _))
                                        have q11 := Tropic.Lin.ofZero _ _ false (Grain.lo s) _ (Tropic.Lin.rzPlus _ _ _ q9 _ q10)
                                        have q12 := Tropic.Lin.ofGood _ _ false (Grain.lo s) false _ _ q8 rfl
                                        have q13 := Tropic.Lin.plus _ _ _ _ _ q11 (Tropic.Pack.spot (Nat.pow 11 4)) q12
                                        have q14 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) (Tropic.fork q3 1 (fun h => Grain.lo s) fun h => b)) (Tropic.fork q3 3 (fun h =>
                                          -b) (Tropic.fork q3 4 (fun h => Tropic.Step.zero q3) fun h => Tropic.Op.sub q3 (Grain.lo s) (-b))) }) 5 (Tropic.Op.sub q3 (Grain.lo s) (-b)) 11 rfl rfl
                                        have q15 := @Iff.mp _ (Tropic.Good q3 false false (Tropic.Op.sub q3 (Grain.lo s) (-b))) (Tropic.Op.eqSub q3 (Grain.lo s) (-b)) lo
                                        have q16 := Tropic.Lin.ofGood _ _ _ (Grain.lo s) _ _ _ q14 q15
                                        have q22 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) (Tropic.fork q3 1 (fun h => Grain.lo s) fun h => b)) (Tropic.fork q3 3 (fun h =>
                                          -b) (Tropic.fork q3 4 (fun h => Tropic.Step.zero q3) fun h => Tropic.Op.sub q3 (Grain.lo s) (-b))) }) 0 (Tropic.Step.one q3) 11 rfl rfl
                                        have q25 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) (Tropic.fork q3 1 (fun h => Grain.lo s) fun h => b)) (Tropic.fork q3 3 (fun h =>
                                          -b) (Tropic.fork q3 4 (fun h => Tropic.Step.zero q3) fun h => Tropic.Op.sub q3 (Grain.lo s) (-b))) }) 1 (Grain.lo s) 11 rfl rfl
                                        have q26 := Tropic.checked q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) (Tropic.fork q3 1 (fun h => Grain.lo s) fun h => b)) (Tropic.fork q3 3 (fun h =>
                                          -b) (Tropic.fork q3 4 (fun h => Tropic.Step.zero q3) fun h => Tropic.Op.sub q3 (Grain.lo s) (-b))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
                                          (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                          (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
                                        have q28 := fun (q1 : ¬Scale.Mod g (Grain.lo s)) => have q18 := (Tropic.Step.cmp_z q3 (Scale.v g) (Grain.lo s) (Tropic.Step.one q3) q1 :); have q20 := (fun (q5 : ¬Tropic.Cmp q3 (Tropic.Step.two q3)
                                          (Grain.lo s) b) => have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q7 q5) (Tropic.Pack.spot (Nat.pow 11 5)) q16 :);
                                          (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) (Tropic.fork q3 1 (fun h => Grain.lo s) fun h => b)) (Tropic.fork q3 3 (fun h => -b)
                                          (Tropic.fork q3 4 (fun h => Tropic.Step.zero q3) fun h => Tropic.Op.sub q3 (Grain.lo s) (-b))) }) false (Grain.lo s) false (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q3 _ 1 _ 11 rfl rfl)
                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 11 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))
                                          (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q17) 0
                                          (@Tropic.checked q3 _ _ 11 rfl rfl) q18 :) :); have q21 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) q18 :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q7 _ _ q22 m q21
                                          (Tropic.Mag.rootMark q3 (Scale.v g)) :); have q24 := (Tropic.Mag.plus _ _ _ _ q23 _ (@Tropic.Mag.weak q3 _ _ _ _ _ (@Tropic.spot_intro q3 _ 1 _ 11 rfl rfl) b _ q7 (Classical.byContradiction q20) q18
                                          (@Tropic.Mag.twoMark q3 _)) :); have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q25 q1 (Tropic.Step.cmp_z _ _ _ _ q4) _ q24 q26 :); (Tropic.Mag.finish _ _ q27 :)
                                        exact Classical.byContradiction q28)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                   let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                                   have q4 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v g) (Tropic.Step.one q3) d) (Iff.refl (¬Grow (Scale.v g) 1 d)) hd
                                                                                   have q6 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => Grain.hi s) (Tropic.fork q3 2
                                                                                     (fun h => b) fun h => Tropic.Op.sub q3 (Grain.hi s) b) }) 3 (Tropic.Op.sub q3 (Grain.hi s) b) 7 rfl rfl
                                                                                   have q7 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => Grain.hi s) (Tropic.fork q3 2
                                                                                     (fun h => b) fun h => Tropic.Op.sub q3 (Grain.hi s) b) }) 2 b 7 rfl rfl
                                                                                   have q8 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => Grain.hi s) (Tropic.fork q3 2
                                                                                     (fun h => b) fun h => Tropic.Op.sub q3 (Grain.hi s) b) }) 1 (Grain.hi s) 7 rfl rfl
                                                                                   have q9 := Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 (Tropic.Op.subRow q3 (Grain.hi s) b)
                                                                                   have q10 := Tropic.Lin.ofZero _ _ false (Grain.hi s) _ (Tropic.Lin.rzNeg _ _ _ q9)
                                                                                   have q11 := @Iff.mp _ (Tropic.Good q3 false false (Tropic.Op.sub q3 (Grain.hi s) b)) (Tropic.Op.eqSub q3 (Grain.hi s) b) hi
                                                                                   have q12 := Tropic.Lin.ofGood _ _ _ (Grain.hi s) _ _ _ q6 q11
                                                                                   have q18 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => Grain.hi s) (Tropic.fork q3 2
                                                                                     (fun h => b) fun h => Tropic.Op.sub q3 (Grain.hi s) b) }) 0 (Tropic.Step.one q3) 7 rfl rfl
                                                                                   have q21 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => Grain.hi s) (Tropic.fork q3 2
                                                                                     (fun h => b) fun h => Tropic.Op.sub q3 (Grain.hi s) b) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap
                                                                                     (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                     (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                                                   have q23 := fun (q1 : ¬Scale.Mod g (Grain.hi s)) => have q14 := (Tropic.Step.cmp_z q3 (Scale.v g) (Grain.hi s) (Tropic.Step.one q3) q1 :); have q16 := (fun
                                                                                     (q5 : ¬Tropic.Cmp q3 (Tropic.Step.two q3) (Grain.hi s) b) => have q13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 2))
                                                                                     (Tropic.Lin.ofSmall _ _ false _ false _ _ q7 q5) (Tropic.Pack.spot (Nat.pow 7 3)) q12 :); (Tropic.Lin.finish _ _ _ _ false _
                                                                                     (@Tropic.spot_intro q3 _ 1 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q10 _ q13) 0 (@Tropic.checked q3 _ _ 7 rfl rfl) q14 :) :);
                                                                                     have q17 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q16) q14 :); have q19 := (Tropic.Mag.weak _ _ _ _ _ _ q7 _ _ q18 m q17
                                                                                     (Tropic.Mag.rootMark q3 (Scale.v g)) :); have q20 := (Tropic.Mag.plus _ _ _ _ q19 _ (@Tropic.Mag.weak q3 _ _ _ _ _ q8 b _ q7
                                                                                     (Classical.byContradiction q16) q14 (@Tropic.Mag.twoMark q3 _)) :); have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ q8 q1
                                                                                     (Tropic.Step.cmp_z _ _ _ _ q4) _ q20 q21 :); (Tropic.Mag.finish _ _ q22 :)
                                                                                   exact Classical.byContradiction q23))
  exact ⟨_,r,u,V.project_round (by rw [lo,hi]; exact w) _ hd f⟩

end Obj

end OAI.NumberTheory.RankCircuits.Arena

namespace OAI.NumberTheory.RankCircuits.HX
open Arena NSA Growth
set_option synthInstance.maxSize 4096

variable {G g : Scale} {κ : HX.Sig G}

/-- Mint boxes in any separated view. -/
theorem view_stock (C : HX G κ) [C.FullStock] (sep : g < G) :
    BoxStock (C.views g) := by
  constructor
  intro P v a lv p
  obtain ⟨b,m,n,e⟩ : ∃ b, g.Mod b ∧ 0 ≤ b ∧ g.res b = a :=
    ⟨max a.val 0, by (set_option backward.isDefEq.respectTransparency false in
                      let q2 := max (Scale.R.val a) 0
                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                      let q6 := Tropic.Step.one q5
                      have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                      let q10 := Tropic.Step.two q5
                      let q11 := Tropic.Step.zero q5
                      let q12 := Tropic.Op.sub q5 q2 q11
                      let q13 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Scale.R.val a)) (Tropic.fork q5 3 (fun h => q12) (Tropic.fork q5 4 (fun h =>
                        Tropic.Op.sub q5 q2 (Scale.R.val a)) fun h => q11)) }
                      have q14 := Tropic.spot_intro q5 q13 4 (Tropic.Op.sub q5 q2 (Scale.R.val a)) 11 rfl rfl
                      have q15 := Tropic.spot_intro q5 q13 2 (Scale.R.val a) 11 rfl rfl
                      have q16 := Tropic.Lin.radd _ _ _ _ q14 _ _ q15 _ _ (Tropic.spot_intro q5 q13 1 q2 11 rfl rfl) (Tropic.Op.subRow q5 q2 (Scale.R.val a))
                      have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 3 q12 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 5 q11 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q2 11 rfl rfl) (Tropic.Op.subRow q5 q2 q11)
                      have q18 := Tropic.Lin.rzPlus _ _ _ q16 _ (Tropic.Lin.rzNeg _ _ _ q17)
                      have q19 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q11)
                      have q20 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q5 q13 5 q11 11 rfl rfl) q19
                      have q21 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q18) (Tropic.Pack.spot (Nat.pow 11 5)) q20
                      have q24 := Tropic.Lin.ofGood _ _ false q2 false _ _ (Tropic.spot_intro q5 q13 5 q11 11 rfl rfl) rfl
                      have q28 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 1))) 11 rfl rfl
                      have q45 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus
                        (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
                      have q47 := fun (q1 : ¬Scale.Mod g q2) => have q30 := (fun (q23 : ¬Tropic.Cmp q5 q10 q2 q12) => have q25 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q13 3 q12 11 rfl rfl) q23 :);
                        have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 5)) q24 (Tropic.Pack.spot (Nat.pow 11 3)) q25 :); have q27 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q13 _ q2 _
                        (Tropic.Lin.rzNeg _ _ _ q17)) _ q26 :); (Tropic.Lin.finish q5 q13 false q2 false (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q13 1 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot
                        (Nat.pow 11 3)))) q27 0 q28 (Tropic.Step.cmp_z q5 (Scale.v g) q2 q6 q1) :) :); have q32 := (fun (q22 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q2 (Scale.R.val a))) => Tropic.Step.cmp_link _ _ _ _
                        (Classical.byContradiction q30) (Tropic.Step.cmp_z q5 (Scale.v g) q2 q6 q1) (Tropic.Op.maxComp q5 (Scale.R.val a) q11 q22) :); have q33 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q32) :);
                        have q38 := (fun (q35 : Tropic.Good q5 true true q12) => have q36 := (Tropic.Step.sign_zero _ q12 (Tropic.Op.maxY q5 (Scale.R.val a) q11) q35 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30)
                        (Tropic.Step.cmp_z q5 (Scale.v g) q2 q6 q1) q36 :) :); have q40 := (fun (q9 : ¬Tropic.Cmp q5 q10 q12 (Scale.R.val a)) => have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                        (Tropic.Lin.ofSmall _ _ true _ true _ _ q15 q9) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q14 q33) :); (Tropic.Lin.finish q5 q13 true q12 true (Tropic.Pack.spot
                        (Nat.pow 11 3)) (@Tropic.spot_intro q5 _ 3 q12 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot
                        (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 11 1)))))) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))
                        (Tropic.Lin.plus _ _ _ _ _ q21 _ q34) 0 (@Tropic.checked q5 q13 _ 11 rfl rfl) q38 :) :); have q41 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) (Tropic.Step.cmp_z q5 (Scale.v g) q2 q6 q1) :);
                        have q42 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q41 :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) (@Scale.R.mod g a) q42
                        (Tropic.Mag.rootMark q5 (Scale.v g)) :); have q44 := (Tropic.Mag.plus _ _ _ _ q43 _ (@Tropic.Mag.plus q5 q13 _ _ (@Tropic.Mag.weak q5 q13 _ q10 q2 _ (Tropic.spot_intro q5 q13 1 q2 11 rfl rfl) q12 _
                        (Tropic.spot_intro q5 q13 3 q12 11 rfl rfl) (Classical.byContradiction q30) (Tropic.Step.cmp_z q5 (Scale.v g) q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q13 _ q10 q12 _
                        (Tropic.spot_intro q5 q13 3 q12 11 rfl rfl) _ _ q15 (Classical.byContradiction q40) q41 (@Tropic.Mag.twoMark q5 _))) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) _ _
                        (Tropic.spot_intro q5 q13 1 q2 11 rfl rfl) q1 q8 _ q44 q45 :); (Tropic.Mag.finish _ _ q46 :)
                      exact Classical.byContradiction q47), by (set_option backward.isDefEq.respectTransparency false in
                                                                have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                have q3 := Tropic.Op.subRow ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) (max (Scale.R.val a) 0)
                                                                  (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 })
                                                                have q4 := Tropic.spot_intro ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 })
                                                                  ({ base := 7, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } 0 (fun h =>
                                                                       Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } (max (Scale.R.val a) 0)
                                                                       (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }))
                                                                       (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } 1 (fun h =>
                                                                  Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) fun h => max (Scale.R.val a) 0) }) 0
                                                                  (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } (max (Scale.R.val a) 0)
                                                                  (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 })) 7 rfl rfl
                                                                have q5 := Tropic.spot_intro ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 })
                                                                  ({ base := 7, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } 0 (fun h =>
                                                                       Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } (max (Scale.R.val a) 0)
                                                                       (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }))
                                                                       (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } 1 (fun h =>
                                                                  Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) fun h => max (Scale.R.val a) 0) }) 1
                                                                  (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) 7 rfl rfl
                                                                have q6 := Tropic.spot_intro ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 })
                                                                  ({ base := 7, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } 0 (fun h =>
                                                                       Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } (max (Scale.R.val a) 0)
                                                                       (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }))
                                                                       (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } 1 (fun h =>
                                                                  Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) fun h => max (Scale.R.val a) 0) }) 2 (max
                                                                  (Scale.R.val a) 0) 7 rfl rfl
                                                                have q7 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q4 _ _ q5 _ _ q6 q3)
                                                                have q8 := Tropic.Lin.ofZero ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 })
                                                                  ({ base := 7, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } 0 (fun h =>
                                                                       Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } (max (Scale.R.val a) 0)
                                                                       (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }))
                                                                       (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } 1 (fun h =>
                                                                  Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) fun h => max (Scale.R.val a) 0) }) true (max
                                                                  (Scale.R.val a) 0) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 7 2))))) q7
                                                                have q9 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 })
                                                                have q10 := Tropic.Lin.ofGood ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 })
                                                                  ({ base := 7, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } 0 (fun h =>
                                                                       Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } (max (Scale.R.val a) 0)
                                                                       (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }))
                                                                       (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } 1 (fun h =>
                                                                  Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) fun h => max (Scale.R.val a) 0) }) true (max
                                                                  (Scale.R.val a) 0) false (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) (Tropic.Pack.spot (Nat.pow 7 1)) q5
                                                                  (Tropic.Step.of_zero _ _ false q9)
                                                                have q11 := Tropic.Op.maxY ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) (Scale.R.val a)
                                                                  (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 })
                                                                have q12 := Tropic.Lin.ofGood ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 })
                                                                  ({ base := 7, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } 0 (fun h =>
                                                                       Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } (max (Scale.R.val a) 0)
                                                                       (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }))
                                                                       (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } 1 (fun h =>
                                                                  Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) fun h => max (Scale.R.val a) 0) }) true (max
                                                                  (Scale.R.val a) 0) false (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } (max (Scale.R.val a) 0)
                                                                  (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 })) (Tropic.Pack.spot (Nat.pow 7 0)) q4 q11
                                                                have q13 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 1)) q10 (Tropic.Pack.spot (Nat.pow 7 0)) q12
                                                                have q15 := fun (q1 : ¬0 ≤ max (Scale.R.val a) 0) => Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q8 _ q13) 0
                                                                  (@Tropic.checked _ _ _ 7 rfl rfl) q1
                                                                exact Classical.byContradiction q15), by 
                                                               (set_option backward.isDefEq.respectTransparency false in
                                                                let q2 := max (Scale.R.val a) 0
                                                                let q3 := Scale.res g q2
                                                                have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                let q6 := Tropic.Op.sub q5 q2 (Scale.R.val a)
                                                                let q7 := Scale.R.val q3
                                                                let q8 := q2 - q7
                                                                let q9 := Tropic.Step.one q5
                                                                let q10 := Tropic.Op.sub q5 q7 (Scale.R.val a)
                                                                let q11 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Scale.R.val a) (Tropic.fork q5 2 (fun h => q2)
                                                                                                   fun h => q8)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q9) fun h => q10) (Tropic.fork q5 6 (fun h => q7) (Tropic.fork q5 7 (fun h =>
                                                                  Tropic.Op.sub q5 q2 (Tropic.Step.zero q5)) fun h => Tropic.Step.zero q5))) }
                                                                have q12 := Tropic.spot_intro q5 q11 1 (Scale.R.val a) 13 rfl rfl
                                                                have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 0 q6 13 rfl rfl) _ _ q12 _ _ (Tropic.spot_intro q5 q11 2 q2 13 rfl rfl) (Tropic.Op.subRow q5 q2 (Scale.R.val a))
                                                                have q14 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzNeg _ _ _ q13)
                                                                have q15 := @Iff.mp _ (Tropic.Good q5 true false (Scale.R.val a)) (@RTrop.le g 0 a) p
                                                                have q16 := Tropic.Op.maxX q5 (Scale.R.val a) (Tropic.Step.zero q5)
                                                                have q17 := Tropic.Lin.ofGood _ _ true q2 false _ _ (Tropic.spot_intro q5 q11 0 q6 13 rfl rfl) q16
                                                                have q18 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q12 q15) (Tropic.Pack.spot (Nat.pow 13 0)) q17
                                                                let q23 := Tropic.Step.two q5
                                                                have q24 := Tropic.Lin.rzPlus _ _ _ q13 _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 q8 _ (Tropic.spot_intro q5 q11 3 q8 13 rfl rfl) q7 _
                                                                  (@Tropic.spot_intro q5 q11 6 q7 13 rfl rfl) q2 _ (Tropic.spot_intro q5 q11 2 q2 13 rfl rfl) (@Tropic.Op.subRow q5 q2 q7)))
                                                                have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 q10 _ (Tropic.spot_intro q5 q11 5 q10 13 rfl rfl) _ _ q12 q7 _
                                                                  (@Tropic.spot_intro q5 q11 6 q7 13 rfl rfl) (@Tropic.Op.subRow q5 q7 _))) _ q24
                                                                have q27 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q5 q11 _ (Tropic.Lin.rzNeg _ _ _ q13) _ (@Tropic.Lin.radd q5 q11 _ _
                                                                  (@Tropic.spot_intro q5 q11 7 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 8 _ 13 rfl rfl) q2 _ (Tropic.spot_intro q5 q11 2 q2 13 rfl rfl) (@Tropic.Op.subRow q5 q2 _)))
                                                                have q28 := Tropic.spot_intro q5 q11 8 (Tropic.Step.zero q5) 13 rfl rfl
                                                                have q29 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
                                                                have q30 := Tropic.Lin.plus _ _ _ _ _ q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q28 q29)
                                                                have q31 := Tropic.spot_intro q5 q11 7 (Tropic.Op.sub q5 q2 (Tropic.Step.zero q5)) 13 rfl rfl
                                                                have q38 := fun (q26 : ¬Tropic.Good q5 false false q6) => have q32 := (Tropic.Op.maxComp q5 (Scale.R.val a) (Tropic.Step.zero q5) q26 :); have q33 := (Tropic.Step.of_zero _
                                                                  (Tropic.Op.sub q5 q2 (Tropic.Step.zero q5)) true q32 :); have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q12 q15)
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q31 q33) :); have q36 := (fun (q35 : Tropic.Good q5 true true q6) => q26
                                                                  (Tropic.Step.sign_zero _ q6 q16 q35) :); (Tropic.Lin.finish q5 q11 true q6 true (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.spot_intro q5 q11 0 q6 13 rfl rfl) (Tropic.Pack.plus
                                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
                                                                                                              (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                              (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))
                                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap
                                                                                                              (Tropic.Pack.spot (Nat.pow 13 7))))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q34) 0 (@Tropic.checked q5 q11 _ 13 rfl rfl) q36 :)
                                                                have q39 := Tropic.Lin.ofGood _ _ false q10 true _ _ (Tropic.spot_intro q5 q11 0 q6 13 rfl rfl) (Classical.byContradiction q38)
                                                                have q57 := fun (q55 : Tropic.Good q5 false false q9) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q55)
                                                                have q73 := Tropic.Lin.ofZero _ _ true (Scale.R.val a) _ (@Tropic.Lin.rzPlus q5 q11 _ (Tropic.Lin.rzNeg _ _ _ q13) _ (@Tropic.Lin.radd q5 q11 _ _ q31 _ _ q28 q2 _
                                                                  (Tropic.spot_intro q5 q11 2 q2 13 rfl rfl) (@Tropic.Op.subRow q5 q2 _)))
                                                                have q74 := Tropic.Lin.ofGood _ _ _ (Scale.R.val a) _ _ _ q28 q29
                                                                have q75 := Tropic.Lin.plus _ _ _ _ _ q73 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) q74
                                                                have q76 := Tropic.Lin.ofGood _ _ true (Scale.R.val a) false _ _ (Tropic.spot_intro q5 q11 0 q6 13 rfl rfl) q16
                                                                have q111 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q38)
                                                                have q112 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q11 0 q6 13 rfl rfl) q111
                                                                have q119 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot
                                                                  (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.spot (Nat.pow 13 0))))
                                                                  (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 2)) 1))) 13 rfl rfl
                                                                have q121 := fun (q1 : ¬q3 = a) => have q45 := (fun (q43 : Tropic.Good q5 false false q10) => q1 (@Iff.mpr _ _ (@RTrop.eq g q3 a) (@Iff.mpr _ _
                                                                  (@Tropic.Op.eqSub q5 q7 _) q43)) :); have q47 := (fun (q22 : ¬Tropic.Cmp q5 q23 q10 q8) => have q40 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                  (Tropic.spot_intro q5 q11 3 q8 13 rfl rfl) q22 :); have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q39 (Tropic.Pack.spot
                                                                  (Nat.pow 13 3)) q40 :); have q42 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q10 _ q25) _ q41 :); (Tropic.Lin.finish q5 q11 false q10 true (Tropic.Pack.spot
                                                                  (Nat.pow 13 5)) (Tropic.spot_intro q5 q11 5 q10 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                  (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) (Tropic.Pack.plus
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.spot (Nat.pow 13 3)))) q42 0 (@Tropic.checked q5 q11 _ 13 rfl rfl) q45 :) :);
                                                                  have q48 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q45 :); have q51 := (fun (q50 : q7 = Scale.R.val a) => q1 (@Iff.mpr _ _ (@RTrop.eq g q3 a) q50) :);
                                                                  have q52 := (Tropic.Op.impApp _ _ (@Scale.R.gap g q3 a) (Iff.mpr (@Iff.refl _) q51) :); have q54 := (fun (q49 : ¬Tropic.Cmp q5 (Scale.v g) q9 q10) => @Iff.mp _ (¬¬Grow
                                                                  (Scale.v g) 1 (q7 - Scale.R.val a)) (@Iff.refl _) q52 (@Iff.mpr _ _ (@Iff.refl _) q49) :); have q58 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                  (Tropic.spot_intro q5 q11 4 q9 13 rfl rfl) _ _ (Tropic.spot_intro q5 q11 5 q10 13 rfl rfl) (Classical.byContradiction q54) q57 (Tropic.Mag.rootMark q5 (Scale.v g)) :);
                                                                  have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 5 q10 13 rfl rfl) _ _ (Tropic.spot_intro q5 q11 3 q8 13 rfl rfl) (Classical.byContradiction q47) q45
                                                                  (Tropic.Mag.twoMark q5 (Scale.v g)) :); have q61 := (fun (q21 : ¬Tropic.Cmp q5 (Scale.v g) q9 q8) => have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                  (Tropic.spot_intro q5 q11 3 q8 13 rfl rfl) _ _ (Tropic.spot_intro q5 q11 4 q9 13 rfl rfl) q21 q48 _ (Tropic.Mag.plus _ _ _ _ q58 _ q59)
                                                                  (@Tropic.checked q5 q11 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q60 :) :); have q63 := (fun (q20 : Tropic.Cmp q5 (Scale.v g) q2 q9) => @Iff.mp _ (¬Tropic.Cmp q5
                                                                  (Scale.v g) q9 q8) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx g q2) q20) (Classical.byContradiction q61) :); have q108 := (fun (q66 : ¬Tropic.Good q5 false false
                                                                  (Scale.R.val a)) => have q82 := (fun (q81 : Tropic.Good q5 true true (Scale.R.val a)) => q66 (Tropic.Step.sign_zero _ _ q15 q81) :); have q84 := (fun
                                                                  (q72 : ¬Tropic.Good q5 false false q6) => have q77 := (Tropic.Op.maxComp q5 (Scale.R.val a) (Tropic.Step.zero q5) q72 :); have q78 := (Tropic.Step.of_zero _
                                                                  (Tropic.Op.sub q5 q2 (Tropic.Step.zero q5)) true q77 :); have q79 := (Tropic.Lin.ofGood _ _ _ (Scale.R.val a) _ _ _ q31 q78 :); have q80 := (Tropic.Lin.plus _ _ _ _
                                                                  (Tropic.Pack.spot (Nat.pow 13 0)) q76 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))) q79 :); (Tropic.Lin.finish q5 q11 true (Scale.R.val a) true (Tropic.Pack.spot
                                                                  (Nat.pow 13 1)) q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
                                                                  (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7))
                                                                  (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8)))) (Tropic.Pack.plus
                                                                  (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))) (Tropic.Lin.plus _ _ _ _ _ q75 _ q80) 0
                                                                  (@Tropic.checked q5 q11 _ 13 rfl rfl) q82 :) :); have q85 := (Tropic.Lin.ofGood _ _ false q10 true _ _ (Tropic.spot_intro q5 q11 0 q6 13 rfl rfl)
                                                                  (Classical.byContradiction q84) :); have q90 := (fun (q71 : ¬Tropic.Cmp q5 q23 q10 q8) => have q86 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                  (Tropic.spot_intro q5 q11 3 q8 13 rfl rfl) q71 :); have q87 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q85 (Tropic.Pack.spot
                                                                  (Nat.pow 13 3)) q86 :); have q88 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q10 _ q25) _ q87 :); (Tropic.Lin.finish q5 q11 false q10 true (Tropic.Pack.spot
                                                                  (Nat.pow 13 5)) (Tropic.spot_intro q5 q11 5 q10 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                  (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) (Tropic.Pack.plus
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.spot (Nat.pow 13 3)))) q88 0 (@Tropic.checked q5 q11 _ 13 rfl rfl) q45 :) :);
                                                                  have q91 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q90) q45 :); have q93 := (fun (q70 : ¬Tropic.Cmp q5 (Scale.v g) q9 q8) =>
                                                                  have q92 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 3 q8 13 rfl rfl) _ _ (Tropic.spot_intro q5 q11 4 q9 13 rfl rfl) q70 q91 _
                                                                  (@Tropic.Mag.plus q5 q11 _ _ q58 _ (@Tropic.Mag.weak q5 q11 _ q23 q10 _ (Tropic.spot_intro q5 q11 5 q10 13 rfl rfl) q8 _ (Tropic.spot_intro q5 q11 3 q8 13 rfl rfl)
                                                                  (Classical.byContradiction q90) q45 (Tropic.Mag.twoMark q5 (Scale.v g)))) (@Tropic.checked q5 q11 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q92 :) :); have q95 := (fun
                                                                  (q69 : Tropic.Cmp q5 (Scale.v g) q2 q9) => @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v g) q9 q8) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx g q2) q69)
                                                                  (Classical.byContradiction q93) :); have q97 := (fun (q68 : Tropic.Cmp q5 q23 q2 (Scale.R.val a)) => have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                  (Tropic.spot_intro q5 q11 4 q9 13 rfl rfl) _ _ (Tropic.spot_intro q5 q11 2 q2 13 rfl rfl) q95 q57 _ (@Tropic.Mag.plus q5 q11 _ _ (@Tropic.Mag.weak q5 q11 _ _ _ _ q12 q9 _
                                                                  (Tropic.spot_intro q5 q11 4 q9 13 rfl rfl) (@Scale.R.mod g a) q66 (Tropic.Mag.rootMark q5 (Scale.v g))) _ (@Tropic.Mag.weak q5 q11 _ q23 q2 _
                                                                  (Tropic.spot_intro q5 q11 2 q2 13 rfl rfl) _ _ q12 q68 (@Tropic.Step.cmp_z q5 _ q2 q9 q95) (Tropic.Mag.twoMark q5 (Scale.v g)))) (@Tropic.checked q5 q11 _ 13 rfl rfl) :);
                                                                  (Tropic.Mag.finish _ _ q96 :) :); have q98 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q84) :); have q99 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _
                                                                  (Tropic.spot_intro q5 q11 0 q6 13 rfl rfl) q98 :); have q100 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))
                                                                  (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q97) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q99 :); have q101 := (Tropic.Lin.plus _ _ _ _ _
                                                                  (@Tropic.Lin.ofZero q5 q11 _ q2 _ q13) _ q100 :); have q103 := (fun (q67 : ¬Tropic.Good q5 true true q2) => Tropic.Lin.finish q5 q11 true q2 true (Tropic.Pack.spot
                                                                  (Nat.pow 13 2)) (Tropic.spot_intro q5 q11 2 q2 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot
                                                                  (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 13 0))))) q101 0 (@Tropic.checked q5 q11 _ 13 rfl rfl) q67 :); have q104 := (Tropic.Lin.ofGood _ _ _ (Scale.R.val a) _ _ _
                                                                  (Tropic.spot_intro q5 q11 2 q2 13 rfl rfl) (Classical.byContradiction q103) :); have q105 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                  (Nat.pow 13 2))) q104 (Tropic.Pack.spot (Nat.pow 13 0)) q76 :); have q106 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q11 _ _ _
                                                                  (Tropic.Lin.rzNeg _ _ _ q13)) _ q105 :); (Tropic.Lin.finish q5 q11 true (Scale.R.val a) true (Tropic.Pack.spot (Nat.pow 13 1)) q12 (Tropic.Pack.plus (Tropic.Pack.swap
                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))
                                                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.spot (Nat.pow 13 0)))) q106 0 (@Tropic.checked q5 q11 _ 13 rfl rfl) q82 :) :);
                                                                  have q110 := (fun (q65 : Tropic.Cmp q5 q23 q2 (Scale.R.val a)) => Tropic.Step.cmp_link _ _ _ _ q65 (Tropic.Step.cmp_z _ _ _ _ q63) (Classical.byContradiction q108) :);
                                                                  have q113 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q110) (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 13 0))) q112 :); have q114 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q11 _ q2 _ q13) _ q113 :); have q116 := (fun
                                                                  (q64 : ¬Tropic.Good q5 true true q2) => Tropic.Lin.finish q5 q11 true q2 true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q5 q11 2 q2 13 rfl rfl) (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))
                                                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) q114 0
                                                                  (@Tropic.checked q5 q11 _ 13 rfl rfl) q64 :); have q118 := (fun (q19 : Tropic.Good q5 true false q2) => have q117 := (Tropic.Step.sign_zero _ _ q19
                                                                  (Classical.byContradiction q116) :); (Tropic.Step.cmp_z _ _ _ _ q63 q117 :) :);
                                                                  (Tropic.Lin.finish q5 q11 true q2 false (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q5 q11 2 q2 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus
                                                                     (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Lin.plus _ _ _ _ _ q14 _ q18) 0 q119 q118 :)
                                                                exact Classical.byContradiction q121)⟩
  subst a
  have mb : G.Mod b := by (set_option backward.isDefEq.respectTransparency false in
                           have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                           let q4 := Tropic.Step.one q3
                           have q6 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => b) (Tropic.fork q3 2 (fun h => Scale.v G) fun h => Tropic.Step.cost q3 (Scale.v G)) }) 0 q4 7 rfl rfl
                           have q7 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => b) (Tropic.fork q3 2 (fun h => Scale.v G) fun h => Tropic.Step.cost q3 (Scale.v G)) }) 1 b 7 rfl rfl
                           have q8 := Tropic.Mag.rootMark q3 (Tropic.Mag.join q3 (Scale.v G) (Scale.v g))
                           have q10 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => b) (Tropic.fork q3 2 (fun h => Scale.v G) fun h => Tropic.Step.cost q3 (Scale.v G)) }) (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 7 1))))) 7 rfl rfl
                           have q12 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v g) (Scale.v G) q4) (Iff.refl (¬Grow (Scale.v g) (Scale.v G) 1)) sep
                           have q13 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => b) (Tropic.fork q3 2 (fun h => Scale.v G) fun h => Tropic.Step.cost q3 (Scale.v G)) }) 2
                             (Scale.v G) 7 rfl rfl
                           have q14 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => b) (Tropic.fork q3 2 (fun h => Scale.v G) fun h => Tropic.Step.cost q3 (Scale.v G)) }) 3
                             (Tropic.Step.cost q3 (Scale.v G)) 7 rfl rfl
                           have q15 := Tropic.Mag.twoMark q3 (Tropic.Mag.join q3 (Scale.v G) (Scale.v g))
                           have q16 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q3) _ _ q13 _ _ q14 (Tropic.Step.cost_lb q3 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q12) q15
                           have q17 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q3 _ _ _ _ (@Tropic.spot_intro q3 _ 3 _ 7 rfl rfl) (@Tropic.Mag.leftMark q3 _ _ _ q8)) _ q16
                           have q18 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _ q6)) _ q17
                           have q21 := fun (q1 : ¬Scale.Mod G b) => have q5 := (Tropic.Step.cmp_link q3 (Scale.v g) b q4 m (Tropic.Step.cmp_z q3 (Scale.v G) b q4 q1) :); have q9 := (Tropic.Mag.weak _ _ _ _ _ _ q7 _ _ q6 m
                             (Tropic.Step.cmp_z q3 (Scale.v G) b q4 q1) (Tropic.Mag.rightMark _ _ _ _ q8) :); have q11 := (Tropic.Mag.forceOut _ _ _ _ _ _ q6 _ _ q7 q1 q5 _ q9 q10 :); have q19 := (Tropic.Mag.forceOut _ _ _ _ _ _ q6 _ _
                             (@Tropic.spot_intro q3 _ 2 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) sep) q5 _ q18 (@Tropic.checked q3 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q11 q19) :)
                           exact Classical.byContradiction q21)
  obtain ⟨s,lo,hi,f⟩ := Grain.exists_fine (ma := by (set_option backward.isDefEq.respectTransparency false in
                                          have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                          have q4 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => -b) (Tropic.fork q3 1 (fun h => b) fun h => Tropic.Step.zero q3)) (Tropic.fork q3 3 (fun h =>
                                            Tropic.Step.one q3) (Tropic.fork q3 4 (fun h => Scale.v G) fun h => Tropic.Step.cost q3 (Scale.v G))) }) 0 (-b) 7 rfl rfl
                                          have q5 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => -b) (Tropic.fork q3 1 (fun h => b) fun h => Tropic.Step.zero q3)) (Tropic.fork q3 3 (fun h =>
                                            Tropic.Step.one q3) (Tropic.fork q3 4 (fun h => Scale.v G) fun h => Tropic.Step.cost q3 (Scale.v G))) }) 1 b 7 rfl rfl
                                          have q6 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => -b) (Tropic.fork q3 1 (fun h => b) fun h => Tropic.Step.zero q3)) (Tropic.fork q3 3 (fun h =>
                                            Tropic.Step.one q3) (Tropic.fork q3 4 (fun h => Scale.v G) fun h => Tropic.Step.cost q3 (Scale.v G))) }) 2 (Tropic.Step.zero q3) 7 rfl rfl
                                          have q7 := Tropic.Lin.radd _ _ _ _ q4 _ _ q5 _ _ q6 (Tropic.Op.negRow q3 b)
                                          have q8 := Tropic.Lin.ofZero _ _ false (-b) _ (Tropic.Lin.rzNeg _ _ _ q7)
                                          let q10 := Tropic.Step.two q3
                                          have q11 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v g) (Tropic.Step.one q3) (b - Scale.R.val (Scale.res g b))) (@Iff.refl _) (Tropic.Op.impApp _ _ (@Scale.res_approx g b) m)
                                          have q13 := Tropic.Mag.rootMark q3 (Tropic.Mag.join q3 (Scale.v G) (Scale.v g))
                                          have q15 := Tropic.Mag.twoMark q3 (Tropic.Mag.join q3 (Scale.v G) (Scale.v g))
                                          have q18 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v g) (Scale.v G) (Tropic.Step.one q3)) (Iff.refl (¬Grow (Scale.v g) (Scale.v G) 1)) sep
                                          have q19 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => -b) (Tropic.fork q3 1 (fun h => b) fun h => Tropic.Step.zero q3)) (Tropic.fork q3 3 (fun h =>
                                            Tropic.Step.one q3) (Tropic.fork q3 4 (fun h => Scale.v G) fun h => Tropic.Step.cost q3 (Scale.v G))) }) 4 (Scale.v G) 7 rfl rfl
                                          have q20 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => -b) (Tropic.fork q3 1 (fun h => b) fun h => Tropic.Step.zero q3)) (Tropic.fork q3 3 (fun h =>
                                            Tropic.Step.one q3) (Tropic.fork q3 4 (fun h => Scale.v G) fun h => Tropic.Step.cost q3 (Scale.v G))) }) 5 (Tropic.Step.cost q3 (Scale.v G)) 7 rfl rfl
                                          have q21 := Tropic.Mag.weak _ _ _ q10 _ _ q19 _ _ q20 (Tropic.Step.cost_lb q3 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q18) q15
                                          have q22 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q3 _ _ _ _ (@Tropic.spot_intro q3 _ 5 _ 7 rfl rfl) (@Tropic.Mag.leftMark q3 _ _ _ q13)) _ q21
                                          have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _ (@Tropic.spot_intro q3 _ 3 _ 7 rfl rfl))) _ q22
                                          have q24 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => -b) (Tropic.fork q3 1 (fun h => b) fun h => Tropic.Step.zero q3)) (Tropic.fork q3 3 (fun h =>
                                            Tropic.Step.one q3) (Tropic.fork q3 4 (fun h => Scale.v G) fun h => Tropic.Step.cost q3 (Scale.v G))) }) 3 (Tropic.Step.one q3) 7 rfl rfl
                                          have q25 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => -b) (Tropic.fork q3 1 (fun h => b) fun h => Tropic.Step.zero q3)) (Tropic.fork q3 3 (fun h =>
                                            Tropic.Step.one q3) (Tropic.fork q3 4 (fun h => Scale.v G) fun h => Tropic.Step.cost q3 (Scale.v G))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 5))) (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 7 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))))))) 7 rfl rfl
                                          have q26 := Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q19 q18 (Tropic.Step.cmp_z _ _ _ _ q11) _ q23 q25
                                          have q31 := fun (q1 : ¬Scale.Mod G (-b)) => have q12 := (Tropic.Step.cmp_z q3 (Scale.v G) (-b) (Tropic.Step.one q3) q1 :); have q28 := (fun (q9 : Tropic.Cmp q3 q10 (-b) b) =>
                                            have q14 := (Tropic.Mag.weak _ _ _ _ _ _ q5 _ _ (@Tropic.spot_intro q3 _ 3 _ 7 rfl rfl) m (Tropic.Step.cmp_link _ _ _ _ q9 q12) (Tropic.Mag.rightMark _ _ _ _ q13) :);
                                            have q16 := (Tropic.Mag.plus _ _ _ _ q14 _ (Tropic.Mag.weak _ _ _ _ _ _ q4 _ _ q5 q9 q12 q15) :); have q17 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 3 _ 7 rfl rfl) _ _ q4 q1
                                            (Tropic.Step.cmp_z _ _ _ _ q11) _ q16 (@Tropic.checked q3 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q17 q26) :) :); have q29 := (Tropic.Lin.plus q3
                                            ({ base := 7, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => -b) (Tropic.fork q3 1 (fun h => b) fun h => Tropic.Step.zero q3)) (Tropic.fork q3 3 (fun h => Tropic.Step.one q3)
                                            (Tropic.fork q3 4 (fun h => Scale.v G) fun h => Tropic.Step.cost q3 (Scale.v G))) }) false (-b) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofGood _ _ false
                                            (-b) true _ _ q6 rfl) (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q5 q28) :);
                                            (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q8 _ q29) 0 (@Tropic.checked q3 _ _ 7 rfl rfl) q12 :)
                                          exact Classical.byContradiction q31)) (mb := by (set_option backward.isDefEq.respectTransparency false in
                                          exact mb)) (md := by (set_option backward.isDefEq.respectTransparency false in
                                          have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                          let q5 := Tropic.Step.one q4
                                          have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                          have q8 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => (Scale.v G)⁻¹⁻¹) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Scale.v G))
                                            (Tropic.fork q4 3 (fun h => Scale.v G) fun h => (Scale.v G)⁻¹)) }) 0 q5 11 rfl rfl
                                          have q9 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.ofOne _ _ _ q8)
                                          have q10 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => (Scale.v G)⁻¹⁻¹) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Scale.v G))
                                            (Tropic.fork q4 3 (fun h => Scale.v G) fun h => (Scale.v G)⁻¹)) }) 2 (Tropic.Step.cost q4 (Scale.v G)) 11 rfl rfl
                                          have q11 := Tropic.Mag.marked _ _ _ _ _ q10 (Tropic.Mag.rootMark q4 (Scale.v G))
                                          have q13 := Tropic.Step.inv_good q4 ((Scale.v G)⁻¹) ((Scale.v G)⁻¹⁻¹) rfl false false
                                          have q21 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => (Scale.v G)⁻¹⁻¹) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Scale.v G))
                                            (Tropic.fork q4 3 (fun h => Scale.v G) fun h => (Scale.v G)⁻¹)) }) 4 ((Scale.v G)⁻¹) 11 rfl rfl
                                          have q22 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => (Scale.v G)⁻¹⁻¹) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Scale.v G))
                                            (Tropic.fork q4 3 (fun h => Scale.v G) fun h => (Scale.v G)⁻¹)) }) 1 ((Scale.v G)⁻¹⁻¹) 11 rfl rfl
                                          have q28 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => (Scale.v G)⁻¹⁻¹) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Scale.v G))
                                            (Tropic.fork q4 3 (fun h => Scale.v G) fun h => (Scale.v G)⁻¹)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 1)))))))) 11 rfl rfl
                                          have q30 := fun (q1 : ¬Scale.Mod G (Scale.v G)⁻¹⁻¹) => have q16 := (fun (q12 : Tropic.Good q4 false false (Scale.v G)) => have q14 := (Iff.mpr q13 (@Iff.mpr _ _
                                            (@Tropic.Step.inv_good q4 _ _ rfl _ _) q12) :); (Tropic.Step.cmp_z q4 (Scale.v G) ((Scale.v G)⁻¹⁻¹) q5 q1 q14 :) :); have q17 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _
                                            (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl) _ _ q10 (Tropic.Step.cost_lb q4 (Scale.v G)) q16 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q20 := (fun (q18 : Tropic.Good q4 false false
                                            (Scale.v G)⁻¹) => Tropic.Step.cmp_z q4 (Scale.v G) ((Scale.v G)⁻¹⁻¹) q5 q1 (@Iff.mpr _ _ q13 q18) :); have q23 := (Tropic.Mag.ofInv _ _ _ _ q21 _ _ q22 (@Eq.refl (Hy ℝ) ((Scale.v G)⁻¹⁻¹)) q20 :);
                                            have q24 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q23) :); have q25 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.ofInv q4 _ _ _
                                            (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl) _ _ q21 rfl q16) :); have q26 := (Tropic.Mag.plus _ _ _ _ q17 _ (Tropic.Mag.plus _ _ _ _ q25 _ q24) :); have q27 := (Tropic.Mag.plus _ _ _ _
                                            (Tropic.Mag.plus _ _ _ _ q9 _ q11) _ q26 :); have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ q22 q1 q7 _ q27 q28 :); (Tropic.Mag.finish _ _ q29 :)
                                          exact Classical.byContradiction q30)) G (-b) b G.v⁻¹ (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                    have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                    let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                                                    let q4 := Tropic.Op.sub q3 (-b) b
                                                                                                    have q5 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => -b) fun h => b) (Tropic.fork q3 2
                                                                                                      (fun h => Tropic.Step.zero q3) fun h => q4) }) 0 (-b) 11 rfl rfl
                                                                                                    have q6 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => -b) fun h => b) (Tropic.fork q3 2
                                                                                                      (fun h => Tropic.Step.zero q3) fun h => q4) }) 1 b 11 rfl rfl
                                                                                                    have q7 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => -b) fun h => b) (Tropic.fork q3 2
                                                                                                      (fun h => Tropic.Step.zero q3) fun h => q4) }) 2 (Tropic.Step.zero q3) 11 rfl rfl
                                                                                                    have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.negRow q3 b)
                                                                                                    have q9 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ q4 _ (@Tropic.spot_intro q3 _ 3 q4 11 rfl rfl) b _ q6 _ _ q5
                                                                                                      (@Tropic.Op.subRow q3 _ b))
                                                                                                    have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ q9
                                                                                                    have q11 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                                                                                                    have q12 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ q7 (Tropic.Step.of_zero _ _ true q11)
                                                                                                    have q13 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Lin.ofGood _ _ true q4 false _ _ q6 n) 2
                                                                                                    have q14 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q12 _ q13
                                                                                                    have q15 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q10) _ q14
                                                                                                    have q19 := fun (q1 : ¬-b ≤ b) => have q17 := (fun (q16 : Tropic.Good q3 true true q4) => q1 (@Iff.mpr _ _
                                                                                                      (@Tropic.Op.leSub q3 _ b) q16) :);
                                                                                                      (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => -b) fun h => b) (Tropic.fork q3 2 (fun h =>
                                                                                                         Tropic.Step.zero q3) fun h => q4) }) true q4 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl)
                                                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                                                                                         (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                         (Nat.pow 11 0)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                         (Nat.pow 11 1)) 2))) q15 0 (@Tropic.checked q3 _ _ 11 rfl rfl) q17 :)
                                                                                                    exact Classical.byContradiction q19)) (by 
                                                                       (set_option backward.isDefEq.respectTransparency false in
                                                                        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                        let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                        let q4 := Tropic.Step.one q3
                                                                        have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                        have q6 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2
                                                                          (Scale.v G)) fun h => Scale.v G) }) 0 2 11 rfl rfl
                                                                        have q7 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2
                                                                          (Scale.v G)) fun h => Scale.v G) }) 1 q4 11 rfl rfl
                                                                        have q8 := Tropic.Lin.rscale _ _ _ _ q6 _ _ q7 _ _ (Tropic.Op.castRow q3 2)
                                                                        have q9 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 2 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) _ _ q6 (Tropic.Op.subRow q3 2 (Scale.v G))
                                                                        have q10 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q8 _ q9)
                                                                        have q11 := Tropic.Step.inv_good q3 (Scale.v G) ((Scale.v G)⁻¹) rfl true true
                                                                        have q14 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2
                                                                          (Scale.v G)) fun h => Scale.v G) }) 3 (Scale.v G) 11 rfl rfl
                                                                        have q16 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2
                                                                          (Scale.v G)) fun h => Scale.v G) }) 2 (Tropic.Op.sub q3 2 (Scale.v G)) 11 rfl rfl
                                                                        have q17 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 2 (Scale.v G))) (Tropic.Op.leSub q3 2 (Scale.v G)) (Scale.two_le G)
                                                                        have q20 := fun (q1 : ¬0 < (Scale.v G)⁻¹) => have q13 := (fun (q12 : ¬Tropic.Good q3 true true (Scale.v G)⁻¹) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q3 _ _) q12) :);
                                                                          have q15 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q14 (Iff.mp q11 (Classical.byContradiction q13)) :); have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                          (Tropic.Pack.spot (Nat.pow 11 3))) q15 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q16 q17) :);
                                                                          (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 (Scale.v G))
                                                                             fun h => Scale.v G) }) true q4 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus
                                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Pack.plus
                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Lin.plus _ _ _ _ _ q10 _ q18) 1
                                                                             (@Tropic.checked q3 _ _ 11 rfl rfl) (Tropic.Step.pos_one q3) :)
                                                                        exact Classical.byContradiction q20))
  have t : g.Tiny G.v⁻¹ := by (set_option backward.isDefEq.respectTransparency false in
                               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                               let q5 := Tropic.Step.one q4
                               have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                               have q8 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => Scale.v G) fun h => (Scale.v G)⁻¹) }) 0 q5 9 rfl rfl
                               have q9 := Tropic.Mag.ofUnit _ _ (Scale.v g) _ (Tropic.Mag.ofOne _ _ _ q8)
                               have q10 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v g) (Scale.v G) q5) (Iff.refl (¬Grow (Scale.v g) (Scale.v G) 1)) sep
                               have q11 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => Scale.v G) fun h => (Scale.v G)⁻¹) }) 1 (Scale.v G) 9 rfl rfl
                               have q12 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => Scale.v G) fun h => (Scale.v G)⁻¹) }) 2 ((Scale.v G)⁻¹) 9 rfl rfl
                               have q13 := Tropic.Mag.ofInv _ _ _ _ q11 _ _ q12 (@Eq.refl (NSA.Obj.El (fixed ℝ)) ((Scale.v G)⁻¹)) (Tropic.Step.cmp_z _ _ _ _ q10)
                               have q14 := Tropic.Mag.ofUnit _ _ (Scale.v g) _ (Tropic.Mag.negUnit _ _ _ q13)
                               have q19 := Tropic.checked q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => Scale.v G) fun h => (Scale.v G)⁻¹) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                 (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 0)) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))))) 9 rfl rfl
                               have q21 := fun (q1 : ¬Scale.Tiny g (Scale.v G)⁻¹) => have q16 := (fun (q15 : ¬Tropic.Cmp q4 (Scale.v g) q5 (Scale.v G)⁻¹) => q1 (@Iff.mpr _ _ (@Iff.refl _) q15) :);
                                 have q17 := (Tropic.Mag.weak _ _ _ _ _ _ q8 _ _ q12 (Classical.byContradiction q16) q7 (Tropic.Mag.rootMark q4 (Scale.v g)) :); have q18 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q9 2) _
                                 (Tropic.Mag.plus _ _ _ _ q14 _ q17) :); have q20 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ q11 q10 q7 _ q18 q19 :); (Tropic.Mag.finish _ _ q20 :)
                               exact Classical.byContradiction q21)
  have w (i : P) (X : (v i).carrier.Flag) (h : X.On s) : X.box b := by
    simpa only [lo,hi] using h.within
  refine (Obj.Flag.minted_on (hv := by exact fun I => plot_fun fun J r x a => Plot.app (Chart.legal_carrier J) (Plot.app (lv J) ‹Plot x›)) (hs := by exact fun I => plot_fun fun J r x a => legal_auto s J) (fun i => (v i).carrier) (fun _ =>
    s)).image
    (fun i X => ⟨(v i).project X.1 ((w i _ X.2).fits m), (v i).box_project m (w _ _ X.2)⟩)
    (by (set_option backward.isDefEq.respectTransparency false in
         rename_i qi1
         exact fun (q1 : NSA.Obj) (q2 : NSA.Obj.El q1 → NSA.Obj.El P.obj) (q3 : IsInternal q2) (q4 : (j : NSA.Obj.El q1) → { X : Obj.Flag (v (q2 j)).carrier // Obj.Flag.On X s }) (q5 : Richly q4) => have q8 := (fun (q6 : NSA.Obj.El q1) =>
           have q7 := (@Subtype.property (Obj.Flag (v (q2 q6)).carrier) (fun X => Obj.Flag.On X s) (q4 q6) :); (Obj.Flag.box.fits (w _ _ q7) m :) :); have q13 := (fun (q9 : NSA.Obj.El q1) (q10 : NSA.Obj.El q1) (q11 : q2 q9 ≍ q2 q10) =>
           @Eq.ndrec (NSA.Obj.El P.obj) (q2 q9) (fun a' => v (q2 q9) ≍ v a') (@HEq.refl ((views C g).Obj) (v (q2 q9))) (q2 q10) (eq_of_heq q11) :); have q15 := (@Boxed.petit _ _ (fun (q14 : NSA.Obj.El q1) => Probe.test P) _
           (IsInternal.boxed q3) (@Knotted.const q1 NSA.Obj P.obj) :); have q16 := (RichMeta.Knot.plug (OnKernel.all q13) (Petit.knotted q15) :); have q25 := (fun (q17 : Probe) => have q23 := (fun (q18 : Probe) (q19 : NSA.Obj.El
           (Arr q18.obj q17.obj)) (q20 : NSA.Obj.El q18.obj → NSA.Obj.El q1) (q21 : Plot q20) => Plot.app (lv q18) (Plot.app (IsInternal.legal q3 q18) q21) :); (@plot_fun q17 (fun i => NSA.Obj.El q1) (fun i x => (views C g).Obj)
           (internalSpace Dyn) ((views C g).objSpace) (fun i => instLawElInternalSpaceDyn q1) (fun i x => (views C g).lawObj) (fun i i_1 => v (q2 i_1)) q23 :) :); have q26 := (@Obj.rich_project _ _ _ _ _ _
           (@FullStock.toWealth _ _ _ qi1) _ q8 (Petit.of_knotted q16 q25) (Richly.subtype_val q5) :); have q30 := (fun (q27 : NSA.Obj.El q1) => have q28 := (@Subtype.property (Obj.Flag (v (q2 q27)).carrier) (fun X => Obj.Flag.On X s)
           (q4 q27) :); (@Obj.box_project _ _ _ _ _ _ (Obj.Flag.box.fits (w _ _ q28) m) _ m (w _ _ q28) :) :); (@Richly.subtype _ _ _ _ _ _ (fun i X => Pt.box X (Scale.res g b)) _ q26 q30 :))) ?_ ?_
  · rintro i ⟨Y,h⟩
    obtain ⟨X,_,r,e⟩ := (v i).exists_project_on lo hi m t f h
    exact ⟨⟨X,r⟩,Subtype.ext e⟩
  · intro J r hr y hy
    obtain ⟨x,hx,h,e⟩ := Arena.Obj.rich_projects hy.subtype_val
    refine ⟨fun j => ⟨_, ((x j).clip b mb).round_on s.ends⟩, by (set_option backward.isDefEq.respectTransparency false in
                                                                 rename_i qi1
                                                                 have q8 := fun (q1 : Probe) => have q6 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El J) (q5 : Plot q4) => @legal_auto _ _ _
                                                                   (@Grain.instAllLegal G) s q2 :); (@plot_fun q1 (fun i => NSA.Obj.El J) (fun i x => Grain G) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn J)
                                                                                                       (fun i x => Grain.instLawInternalSpaceDyn) (fun i i_1 => s) q6 :)
                                                                 have q9 := Petit.of_knotted (@Knotted.const J (Grain G) s) q8
                                                                 have q19 := fun (q11 : Probe) => have q17 := (fun (q12 : Probe) (q13 : NSA.Obj.El (Arr q12.obj q11.obj)) (q14 : NSA.Obj.El q12.obj → NSA.Obj.El J) (q15 : Plot q14) =>
                                                                   @legal_auto _ _ _ (instAllLegalEl (fixed ℝ)) b q12 :); (@plot_fun q11 (fun i => NSA.Obj.El J) (fun i x => NSA.Obj.El (fixed ℝ)) (internalSpace Dyn) (internalSpace Dyn)
                                                                                                                             (fun i => instLawElInternalSpaceDyn J) (fun i x => instLawElInternalSpaceDyn (fixed ℝ)) (fun i i_1 => b) q17 :)
                                                                 have q20 := Petit.of_knotted (@Knotted.const J (NSA.Obj.El (fixed ℝ)) b) q19
                                                                 have q21 := @Obj.Flag.rich_clip _ _ _ (@FullStock.toWealth _ _ _ qi1) _ _ _ _ (fun (q10 : NSA.Obj.El J) => mb) hx q20
                                                                 have q30 := fun (q22 : Probe) => have q28 := (fun (q23 : Probe) (q24 : NSA.Obj.El (Arr q23.obj q22.obj)) (q25 : NSA.Obj.El q23.obj → NSA.Obj.El J) (q26 : Plot q25) =>
                                                                   @legal_auto _ _ _ (@Grain.Pick.instAllLegal G s) (Grain.ends s) q23 :);
                                                                   (@plot_fun q22 (fun i => NSA.Obj.El J) (fun i x => Grain.Pick s) (internalSpace Dyn) (Space.hom (internalSpace Dyn) (internalSpace Dyn)) (fun i =>
                                                                      instLawElInternalSpaceDyn J) (fun i x => Grain.Pick.instLawHomInternalSpaceDyn) (fun i i_1 => Grain.ends s) q28 :)
                                                                 have q31 := Petit.of_knotted (@Knotted.const J (Grain.Pick s) (Grain.ends s)) q30
                                                                 have q32 := @Obj.Flag.rich_round _ _ _ (@FullStock.toWealth _ _ _ qi1) _ _ _ _ _ q9 q21 q31
                                                                 have q35 := fun (q33 : NSA.Obj.El J) => @Obj.Flag.round_on G κ C ((v (r q33)).carrier) s (Obj.Flag.clip (x q33) b mb) (Grain.ends s)
                                                                 exact @Richly.subtype _ _ _ _ _ _ (fun i X => Obj.Flag.On X s) _ q32 q35),
      funext fun j => Subtype.ext ?_⟩
    symm
    refine ((v _).project_round (by rw [lo,hi]; exact Obj.Flag.clip_box n) _ t f
      (hx := Obj.Flag.fits_clip m n)).trans ?_
    rw [(v _).project_clip (h j) m n,←congrFun e j]
    exact (y j).2.clip

end OAI.NumberTheory.RankCircuits.HX
