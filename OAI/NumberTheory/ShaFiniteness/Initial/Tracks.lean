-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Initial.Strip
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Transport

/-!
# Tracking a section shift

Canonical identification between any two strips with the same standard
width. Indeed a narrow-to-wide prefix is an injection (use evaluations)
of equal-volume semistables. This allows us to realize a shift under
standard cost hypotheses by first working on an infinitesimally wider strip.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Growth HX Filter OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096
open Play (lip)


variable {u : Cutting} {x y : ℝˢ}

namespace Strip
variable (X : Strip u x) (Y : Strip u y) {T : u.d.R}

structure Align extends iso : X.B.obj ≅ₒ Y.B.obj where
  integral : X.B.Integral Y.B iso.hom
  eval (s a) : Y.ev s (iso.hom a) = X.ev s a

structure Track (T : u.d.R) (f : X.B.obj ⟶ₒ Y.B.obj) : Prop where
  integral : X.B.Integral Y.B f
  eval (s) : (Y.ev s).comp f = ((u.plate s).vert T).comp (X.ev s)

def vx (A : u.z.mat) :=
  X.link.cold.map Y.link.cold (u.z.vx x y A)

def vy (A : u.z.mat) (v : FinPlace u.d.K) :=
  (X.link.hot v).map (Y.link.hot v) (u.z.vy (std v.1) x y A)

theorem exact_sync {A} (h : u.z.Pass x y A) (v) :
    X.B.Sync Y.B (X.vx Y A) v (X.vy Y A v) :=
  X.link.sync Y.link v ((u.z.sec_arrow h).spec (u.has v.1))

set_option maxHeartbeats 4000000 in
theorem exact_track {A} (h : u.z.Pass x y A) (e : u.send T = A) :
    X.Track Y T (X.vx Y A) where
  integral := X.link.integral Y.link _ (by (set_option backward.isDefEq.respectTransparency false in
                                            let q2 := (Dock.station u.dock).toSettings
                                            have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                            let q4 := Play.z u.toPlay
                                            let q5 := q4.toPlates
                                            let q6 := Curve.Bundle.pole (Station.sec q4 x) (Station.sec q4 y) (Plates.vx q5 x y A)
                                            have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                            let q9 := Scale.v (Settings.roof q5.toSettings).h
                                            let q10 := Tropic.Step.one q8
                                            let q11 := Scale.R.val q6
                                            let q12 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q11 (@Scale.R.val q2.G 0)
                                            have q13 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q10 q12) (@Iff.refl _) (@Curve.Bundle.Arrow.pole _ _ _ _ _ _ _ _ _ _ _ _ _ (@Play.instCompactCZ _) (@Curve.instGradedModified _ _ _ _ _ _ _ _
                                              (@Yard.Back.instGradedYard q4) (@Yard.Back.instIsFreeYard q4)) _ _ (@Station.sec_arrow q4 x y A h) _)
                                            let q15 := Tropic.Step.two q8
                                            let q16 := Tropic.Step.cost q8 2
                                            let q17 := q6 - 0
                                            let q18 := @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val q17) (@Scale.R.val q2.G 0)
                                            let q19 := Tropic.Op.sub q8 q18 q12
                                            let q20 : (Tropic.Basis q8) := { base := 11, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q16) fun h => q10) (Tropic.fork q8 2 (fun h => 2) fun h => q12))
                                                                               (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q18) fun h => q11) (Tropic.fork q8 6 (fun h => Tropic.Step.zero q8) (Tropic.fork q8 7 (fun h => q19) fun h =>
                                              Tropic.Op.sub q8 q18 (Tropic.Step.zero q8)))) }
                                            have q21 := Tropic.spot_intro q8 q20 6 (Tropic.Step.zero q8) 11 rfl rfl
                                            have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q20 3 q12 11 rfl rfl) _ _ q21 _ _ (Tropic.spot_intro q8 q20 5 q11 11 rfl rfl) (Tropic.Op.subRow q8 q11 (Tropic.Step.zero q8))
                                            have q23 := Tropic.Lin.ofZero _ _ false q11 _ (Tropic.Lin.rzNeg _ _ _ q22)
                                            have q24 := Tropic.Lin.ofGood _ _ false q11 false _ _ q21 rfl
                                            have q28 := Tropic.Lin.ofZero _ _ false q18 _ (@Tropic.Lin.rzPlus q8 q20 _ (Tropic.Lin.rzNeg _ _ _ q22) _ (@Tropic.Lin.radd q8 q20 q19 _ (@Tropic.spot_intro q8 q20 7 q19 11 rfl rfl) q12 _
                                              (Tropic.spot_intro q8 q20 3 q12 11 rfl rfl) q18 _ (Tropic.spot_intro q8 q20 4 q18 11 rfl rfl) (@Tropic.Op.subRow q8 q18 q12)))
                                            have q29 := Tropic.Lin.ofGood _ _ false q18 false _ _ q21 rfl
                                            have q30 := Tropic.Lin.plus _ _ _ _ _ q28 (Tropic.Pack.spot (Nat.pow 11 6)) q29
                                            have q36 := ScaleSeq.Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 54 rfl)
                                            have q37 := @Iff.mp _ (¬Tropic.Cmp q8 (ScaleSeq.Ej 0) (ScaleSeq.Ej 54) q10) (@Iff.refl _) q36
                                            have q38 := Tropic.Step.cmp_link q8 (Scale.v q2.sharp) (ScaleSeq.Ej 54) q10 (@And.right _ _ (@ScaleSeq.EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q37)
                                            have q40 := Tropic.Lin.ofZero _ _ false q18 _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 _ _ (@Tropic.spot_intro q8 q20 8 _ 11 rfl rfl) _ _ q21 q18 _
                                              (Tropic.spot_intro q8 q20 4 q18 11 rfl rfl) (@Tropic.Op.subRow q8 q18 _)))
                                            have q56 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q20 1 q10 11 rfl rfl)
                                            have q57 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q56)
                                            have q61 := fun (q59 : Tropic.Good q8 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q59)
                                            have q70 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q20 2 2 11 rfl rfl) _ _ (Tropic.spot_intro q8 q20 1 q10 11 rfl rfl) _ _ (Tropic.Op.castRow q8 2)
                                            have q71 := Tropic.Lin.ofZero q8 q20 true 2 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                              (Nat.pow 11 1)) 2)))) (Tropic.Lin.rzNeg _ _ _ q70)
                                            have q74 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q8 2)
                                            have q76 := fun (q69 : ¬Tropic.Cmp q8 q15 2 q10) => have q72 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q20 1 q10 11 rfl rfl) q69 :); have q73 := (Tropic.Lin.times _ _ _ _
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q72 2 :); (Tropic.Lin.finish _ _ _ _ true _ (Tropic.spot_intro q8 q20 2 2 11 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q71 _ q73) 0
                                                                                                                (@Tropic.checked q8 q20 _ 11 rfl rfl) q74 :)
                                            have q79 := fun (q77 : Tropic.Good q8 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q8 2) (Tropic.Step.of_zero _ _ true q77)
                                            have q80 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q20 2 2 11 rfl rfl) _ _ (Tropic.spot_intro q8 q20 1 q10 11 rfl rfl) (Classical.byContradiction q76) q79 (Tropic.Mag.twoMark q8 q9)
                                            have q86 := fun (q1 : ¬AlmostLE 2 q6 0) => have q34 := (fun (q33 : ¬Grow 2 1 (max q17 0)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q33) :); have q35 := (@Iff.mp _ (Tropic.Cmp q8 2 q10 q18)
                                              (@RTrop.grow _ _ _ _) (Classical.byContradiction q34) :); have q45 := (fun (q39 : ¬Tropic.Good q8 false false q19) => have q41 := (Tropic.Op.maxComp q8 q12 (Tropic.Step.zero q8) q39 :);
                                              have q42 := (Tropic.Lin.ofGood _ _ false q18 false _ _ (@Tropic.spot_intro q8 q20 8 _ 11 rfl rfl) q41 :); have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 6)) q29
                                              (Tropic.Pack.spot (Nat.pow 11 8)) q42 :); (Tropic.Lin.finish q8 q20 false q18 false (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q8 q20 4 q18 11 rfl rfl) (Tropic.Pack.plus
                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 8)))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q43) 0 (@Tropic.checked q8 q20 _ 11 rfl rfl)
                                              (Tropic.Step.cmp_link _ _ _ _ q35 q38) :) :); have q47 := (fun (q32 : Tropic.Cmp q8 q15 q18 q19) => Tropic.Step.cmp_link _ _ _ _ q32 (Tropic.Step.cmp_link _ _ _ _ q35 q38)
                                              (Classical.byContradiction q45) :); have q48 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q20 7 q19 11 rfl rfl) q47 :); have q51 := (fun
                                              (q27 : ¬Tropic.Cmp q8 q15 q18 q11) => have q31 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q20 5 q11 11 rfl rfl) q27 :); have q49 := (Tropic.Lin.plus _ _ _ _
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q31 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) q48 :); (Tropic.Lin.finish q8 q20 false q18 true (Tropic.Pack.spot (Nat.pow 11 4))
                                              (Tropic.spot_intro q8 q20 4 q18 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
                                              (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 3)))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q49) 0 (@Tropic.checked q8 q20 _ 11 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ q35 q38) :) :);
                                              have q52 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q51) (Tropic.Step.cmp_link _ _ _ _ q35 q38) :); have q54 := (fun (q14 : ¬Tropic.Cmp q8 q15 q11 q12) =>
                                              have q25 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q20 3 q12 11 rfl rfl) q14 :); have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 6)) q24
                                              (Tropic.Pack.spot (Nat.pow 11 3)) q25 :); (Tropic.Lin.finish q8 q20 false q11 false (Tropic.Pack.spot (Nat.pow 11 5)) (@Tropic.spot_intro q8 _ 5 q11 11 rfl rfl) (Tropic.Pack.plus
                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))))
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q26) 0 (@Tropic.checked q8 q20 _ 11 rfl rfl) q52 :) :);
                                              have q55 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q54) q52 :); have q67 := (fun (q58 : Tropic.Cmp q8 q15 q16 q10) => have q62 := (Tropic.Mag.weak _ _ _ _ _ _
                                              (Tropic.spot_intro q8 q20 0 q16 11 rfl rfl) _ _ (Tropic.spot_intro q8 q20 1 q10 11 rfl rfl) q58 q61 (Tropic.Mag.twoMark q8 q9) :); have q63 := (Tropic.Mag.forceMark _ _ _ _ _
                                              (Tropic.spot_intro q8 q20 0 q16 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q57 _ q62) (@Tropic.checked q8 q20 _ 11 rfl rfl) :); have q64 := (Tropic.Mag.weak _ _ _ _ _ _
                                              (Tropic.spot_intro q8 q20 1 q10 11 rfl rfl) _ _ (Tropic.spot_intro q8 q20 4 q18 11 rfl rfl) q35 q38 q63 :); have q65 := (Tropic.Mag.plus _ _ _ _ q64 _ (@Tropic.Mag.plus q8 q20 q9 _
                                              (@Tropic.Mag.weak q8 q20 q9 q15 q18 _ (Tropic.spot_intro q8 q20 4 q18 11 rfl rfl) q11 _ (Tropic.spot_intro q8 q20 5 q11 11 rfl rfl) (Classical.byContradiction q51)
                                              (Tropic.Step.cmp_link _ _ _ _ q35 q38) (Tropic.Mag.twoMark q8 q9)) _ (@Tropic.Mag.weak q8 q20 q9 q15 q11 _ (Tropic.spot_intro q8 q20 5 q11 11 rfl rfl) q12 _
                                              (Tropic.spot_intro q8 q20 3 q12 11 rfl rfl) (Classical.byContradiction q54) q52 (Tropic.Mag.twoMark q8 q9))) :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                              (Tropic.spot_intro q8 q20 3 q12 11 rfl rfl) _ _ (Tropic.spot_intro q8 q20 1 q10 11 rfl rfl) q13 q55 _ q65 (@Tropic.checked q8 q20 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q66 :) :);
                                              have q68 := (Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q8 q20 0 q16 11 rfl rfl) _ _ (Tropic.spot_intro q8 q20 2 2 11 rfl rfl) (Tropic.Step.cost_ub _ _ q67) q61
                                              (Tropic.Mag.twoMark q8 q9) :); have q81 := (Tropic.Mag.plus _ _ _ _ q57 _ (Tropic.Mag.plus _ _ _ _ q68 _ q80) :); have q82 := (Tropic.Mag.forceMark _ _ _ _ _
                                              (Tropic.spot_intro q8 q20 0 q16 11 rfl rfl) _ q81 (@Tropic.checked q8 q20 _ 11 rfl rfl) :); have q83 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q20 1 q10 11 rfl rfl) _ _
                                              (Tropic.spot_intro q8 q20 4 q18 11 rfl rfl) q35 q38 q82 :); have q84 := (Tropic.Mag.plus _ _ _ _ q83 _ (@Tropic.Mag.plus q8 q20 q9 _ (@Tropic.Mag.weak q8 q20 q9 q15 q18 _
                                              (Tropic.spot_intro q8 q20 4 q18 11 rfl rfl) q11 _ (Tropic.spot_intro q8 q20 5 q11 11 rfl rfl) (Classical.byContradiction q51) (Tropic.Step.cmp_link _ _ _ _ q35 q38) (Tropic.Mag.twoMark q8 q9)) _
                                              (@Tropic.Mag.weak q8 q20 q9 q15 q11 _ (Tropic.spot_intro q8 q20 5 q11 11 rfl rfl) q12 _ (Tropic.spot_intro q8 q20 3 q12 11 rfl rfl) (Classical.byContradiction q54) q52
                                              (Tropic.Mag.twoMark q8 q9))) :); have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q13 q55 _ q84
                                              (@Tropic.checked q8 q20 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q85 :)
                                            exact Classical.byContradiction q86))
  eval s := by
    change (Y.link.cold.map (u.tile s).cold _).comp (X.link.cold.map Y.link.cold (u.z.vx x y A)) =
      ((u.tile s).cold.map (u.tile s).cold (u.playX _ (u.d.lift T))).comp
        (X.link.cold.map (u.tile s).cold _)
    rw [← RC.Cold.Link.map_comp, ← RC.Cold.Link.map_comp, u.playX_lift,e,
      u.z.ev_vx (u.lip_live s) h]

theorem aligned_of_le (h : x ≤ y) (k : x =ₐ[2] y) : Nonempty (X.Align Y) := by
  have g := X.exact_track Y (X.width.pass Y.width (.of_le h)) u.send_one
  have e (s a) : Y.ev s (X.vx Y 1 a) = X.ev s a := by
    have j := g.eval s; rw [(u.plate s).vert_one] at j
    exact DFunLike.congr_fun j a
  have inj : Function.Injective (X.vx Y 1) := by
    obtain ⟨s,hs⟩ := X.faithful
    exact fun a b h => hs (by rw [← e, ← e, h])
  exact ⟨⟨⟨_, inj, Stage.Obj.Hom.surjective_of_injective inj ((X.vol.eq Y.vol).mpr k)⟩,
    g.integral, e⟩⟩

def Align.refl : X.Align X :=
  ⟨.refl _, X.B.integral_id, fun _ _ => rfl⟩

def Align.flip {X : Strip u x} {Y : Strip u y} (i : X.Align Y) : Y.Align X where
  iso := i.iso.symm
  integral := i.integral.inverse i.iso.symm_apply_apply i.iso.apply_symm_apply (by
    rw [X.semistable.mass, Y.semistable.mass])
  eval s a := (i.eval s _).symm.trans (congrArg (Y.ev s) (i.iso.apply_symm_apply a))

theorem aligned (k : x =ₐ[2] y) : Nonempty (X.Align Y) := by
  rcases le_total x y with h|h
  · exact X.aligned_of_le Y h k
  · exact (Y.aligned_of_le X h k.symm).map Align.flip

namespace Track
variable {X Y}
variable {f : X.B.obj ⟶ₒ Y.B.obj}
    {x' y'} {X' : Strip u x'} {Y' : Strip u y'}

theorem ev_apply (h : X.Track Y T f) (s a) :
    Y.ev s (f a) = (u.plate s).vert T (X.ev s a) :=
  DFunLike.congr_fun (h.eval s) a

theorem post (h : X.Track Y T f) (i : Y.Align Y') : X.Track Y' T (i.hom.comp f) :=
  ⟨i.integral.comp h.integral, fun s => Stage.Obj.Hom.ext (fun a =>
    (i.eval s _).trans (h.ev_apply s a))⟩

theorem sq {g} (h : X.Track Y T f) (k : X'.Track Y' T g)
    (i : X.Align X') (j : Y.Align Y') (a) :
    j.hom (f a) = g (i.hom a) := by
  obtain ⟨s,b⟩ := Y'.faithful
  apply b; rw [j.eval, h.ev_apply, k.ev_apply, i.eval]

end Track

theorem tracking (h : T.Good u.d.n) (k : x + std (T.cost u.d.n) ≤ₐ[2] y) :
    ∃ f, X.Track Y T f := by
  let p := u.z.ht (u.send T)
  have hp : p ≤ₐ[2] std (T.cost u.d.n) := u.send_ht h
  have eq : max y (x+p) =ₐ[2] y := by (set_option backward.isDefEq.respectTransparency false in
                                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                       let q3 := x + p
                                       let q4 := max y q3
                                       have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                       let q8 := Tropic.Op.sub q7 q4 y
                                       let q9 := std (Op.cost u.d.n T)
                                       let q10 := p - q9
                                       let q11 := max q10 0
                                       let q12 := Tropic.Step.one q7
                                       let q13 := x + q9 - y
                                       let q14 := max q13 0
                                       let q15 : (Tropic.Basis q7) := { base := 31, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q11) fun h => q12) (Tropic.fork q7 2 (fun h => q8) fun h => x))
                                                                          (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => p) fun h => q3) (Tropic.fork q7 6 (fun h => y) fun h => q4))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8
                                         (fun h => Tropic.Op.sub q7 q4 q3) fun h => q9) (Tropic.fork q7 10 (fun h => x + q9) fun h => q13)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Op.sub q7 q14 q13) fun h => q14)
                                         (Tropic.fork q7 14 (fun h => q10) fun h => Tropic.Op.sub q7 q11 q10))) }
                                       have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q15 3 x 31 rfl rfl) _ _ (Tropic.spot_intro q7 q15 4 p 31 rfl rfl) _ _ (Tropic.spot_intro q7 q15 5 q3 31 rfl rfl) (@Eq.refl (NSA.Obj.El
                                         (fixed ℝ)) q3)
                                       have q17 := Tropic.Lin.radd q7 q15 q8 (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q7 q15 2 q8 31 rfl rfl) y (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.spot_intro q7 q15 6 y 31 rfl rfl) q4
                                         (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.spot_intro q7 q15 7 q4 31 rfl rfl) (Tropic.Op.subRow q7 q4 y)
                                       have q18 := Tropic.Lin.rzNeg q7 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7)))) q17
                                       have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q15 _ _ (@Tropic.spot_intro q7 q15 8 _ 31 rfl rfl) q3 _ (Tropic.spot_intro q7 q15 5 q3 31 rfl rfl) q4 _
                                         (Tropic.spot_intro q7 q15 7 q4 31 rfl rfl) (@Tropic.Op.subRow q7 q4 q3)) _ (@Tropic.Lin.rzNeg q7 q15 _ (@Tropic.Lin.radd q7 q15 x _ (Tropic.spot_intro q7 q15 3 x 31 rfl rfl) q9 _
                                         (@Tropic.spot_intro q7 q15 9 q9 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 10 _ 31 rfl rfl) rfl))
                                       have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q16 _ q18) _ q19
                                       have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q15 q13 _ (@Tropic.spot_intro q7 q15 11 q13 31 rfl rfl) y _ (Tropic.spot_intro q7 q15 6 y 31 rfl rfl) _ _
                                         (@Tropic.spot_intro q7 q15 10 _ 31 rfl rfl) (@Tropic.Op.subRow q7 _ y)) _ (@Tropic.Lin.rzNeg q7 q15 _ (@Tropic.Lin.radd q7 q15 _ _ (@Tropic.spot_intro q7 q15 12 _ 31 rfl rfl) q13 _
                                         (@Tropic.spot_intro q7 q15 11 q13 31 rfl rfl) q14 _ (@Tropic.spot_intro q7 q15 13 q14 31 rfl rfl) (@Tropic.Op.subRow q7 q14 q13)))
                                       have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q15 14 q10 31 rfl rfl) _ _ (Tropic.spot_intro q7 q15 9 q9 31 rfl rfl) _ _ (Tropic.spot_intro q7 q15 4 p 31 rfl rfl) (Tropic.Op.subRow q7 p q9)
                                       have q23 := Tropic.Lin.rzPlus _ _ _ q22 _ (@Tropic.Lin.rzNeg q7 q15 _ (@Tropic.Lin.radd q7 q15 _ _ (@Tropic.spot_intro q7 q15 15 _ 31 rfl rfl) q10 _ (Tropic.spot_intro q7 q15 14 q10 31 rfl rfl) q11 _
                                         (@Tropic.spot_intro q7 q15 0 q11 31 rfl rfl) (@Tropic.Op.subRow q7 q11 q10)))
                                       have q24 := Tropic.Lin.rzPlus _ _ _ q20 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q23)
                                       let q26 := Tropic.Step.two q7
                                       have q28 := @Iff.mp _ (¬Tropic.Cmp q7 q26 q12 q11) (@Iff.refl _) hp
                                       have q31 := Tropic.spot_intro q7 q15 8 (Tropic.Op.sub q7 q4 q3) 31 rfl rfl
                                       have q34 := @Iff.mp _ (¬Tropic.Cmp q7 q26 q12 q14) (@Iff.refl _) k
                                       have q37 := Tropic.checked q7 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 31 2)))))) 31 rfl rfl
                                       let q44 := Tropic.Step.zero q7
                                       have q45 := Tropic.spot_intro q7 q15 15 (Tropic.Op.sub q7 q11 q10) 31 rfl rfl
                                       have q46 := Tropic.Lin.ofGood _ _ true q8 false _ _ q45 (Tropic.Op.maxX q7 q10 q44)
                                       have q48 := Tropic.spot_intro q7 q15 12 (Tropic.Op.sub q7 q14 q13) 31 rfl rfl
                                       have q49 := Tropic.Lin.ofGood _ _ true q8 false _ _ q48 (Tropic.Op.maxX q7 q13 q44)
                                       have q59 := Tropic.checked q7 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 31 2)))))) 31 rfl rfl
                                       have q61 := fun (q1 : ¬AlmostEq 2 q4 y) => have q27 := (fun (q25 : ¬Tropic.Cmp q7 q26 q12 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q25) :); have q29 := (Tropic.Step.cmp_link _ _ _ _
                                         (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q28) :); have q30 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp q7 y q3 q29) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _
                                         (Tropic.spot_intro q7 q15 1 q12 31 rfl rfl) _ _ (Tropic.spot_intro q7 q15 2 q8 31 rfl rfl) (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q28) (Tropic.Mag.rootMark q7 q26) :);
                                         have q39 := (fun (q32 : Tropic.Promo q7 true q8 q14) => have q33 := (Tropic.Step.cmp_link _ q26 _ _ (Tropic.Step.promo_cmp _ _ _ _ q32) q29 :); have q36 := (Tropic.Mag.weak _ _ _ q26 _ _
                                         (Tropic.spot_intro q7 q15 2 q8 31 rfl rfl) _ _ (Tropic.spot_intro q7 q15 13 q14 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q32) q29 (Tropic.Mag.rootMark q7 q26) :);
                                         have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q15 13 q14 31 rfl rfl) _ _ (Tropic.spot_intro q7 q15 1 q12 31 rfl rfl) q34 q33 _ (Tropic.Mag.plus _ _ _ _ q35 _ q36) q37 :);
                                         (Tropic.Mag.finish _ _ q38 :) :); have q40 := (Tropic.Lin.ofNotPromo q7 q15 q8 true q14 (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.spot_intro q7 q15 13 q14 31 rfl rfl) q39 :);
                                         have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q31 q30) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))) q40 :);
                                         have q42 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q24) _ q41 :); have q54 := (fun (q51 : Tropic.Good q7 true true q8) => have q52 := (Tropic.Step.sign_zero _ _
                                         (Tropic.Op.maxX q7 y q3) q51 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q28) q52 :) :); have q56 := (fun (q5 : ¬Tropic.Promo q7 true q8 q11) =>
                                         have q43 := (Tropic.Lin.ofNotPromo q7 q15 q8 true q11 (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.spot_intro q7 q15 0 q11 31 rfl rfl) q5 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 31 0))) q43 (Tropic.Pack.spot (Nat.pow 31 15)) q46 :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 12)) q49 _ q47 :);
                                         (Tropic.Lin.finish q7 q15 true q8 true (Tropic.Pack.spot (Nat.pow 31 2)) (@Tropic.spot_intro q7 _ 2 q8 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))) (Tropic.Pack.swap
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14))
                                         (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot
                                         (Nat.pow 31 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 31 13))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.spot (Nat.pow 31 15)))))
                                         (Tropic.Lin.plus _ _ _ _ _ q42 _ q50) 0 (@Tropic.checked q7 q15 _ 31 rfl rfl) q54 :) :); have q57 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q56) :);
                                         have q58 := (Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q7 q15 2 q8 31 rfl rfl) _ _ (Tropic.spot_intro q7 q15 0 q11 31 rfl rfl) q57 q29 (Tropic.Mag.rootMark q7 q26) :);
                                         have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q15 0 q11 31 rfl rfl) _ _ (Tropic.spot_intro q7 q15 1 q12 31 rfl rfl) q28 (Tropic.Step.cmp_link _ q26 _ _ q57 q29) _
                                         (Tropic.Mag.plus _ _ _ _ q35 _ q58) q59 :); (Tropic.Mag.finish _ _ q60 :)
                                       exact Classical.byContradiction q61)
  obtain ⟨Z⟩ := exists_of u (Y.width.1.trans (le_max_left y (x+p))) (by (set_option backward.isDefEq.respectTransparency false in
                                                                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                         let q3 := max y (x + p)
                                                                         have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                         let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                         let q7 := Tropic.Step.two q6
                                                                         let q8 := Tropic.Op.sub q6 q3 y
                                                                         let q10 := Tropic.Step.one q6
                                                                         have q11 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q10 q8) (@Iff.refl _) eq
                                                                         let q13 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q3) (Tropic.fork q6 2 (fun h => q8) fun h => y) }
                                                                         have q16 := Tropic.checked q6 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                           (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                                         have q28 := Tropic.checked q6 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                           (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                                         have q30 := fun (q1 : ¬Grow 2 q3 1) => have q18 := (fun (q9 : Tropic.Cmp q6 q7 q3 y) => have q12 := (Tropic.Step.cmp_link _ _ _ _ q9
                                                                           (Tropic.Step.cmp_z q6 q7 q3 q10 q1) :); have q14 := (Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q13 3 y 7 rfl rfl) _ _
                                                                           (Tropic.spot_intro q6 q13 0 q10 7 rfl rfl) (@bdd u y Y) q12 (Tropic.Mag.rootMark q6 q7) :); have q15 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                           (Tropic.spot_intro q6 q13 1 q3 7 rfl rfl) _ _ (Tropic.spot_intro q6 q13 3 y 7 rfl rfl) q9 (Tropic.Step.cmp_z q6 q7 q3 q10 q1) (Tropic.Mag.rootMark q6 q7) :);
                                                                           have q17 := (Tropic.Mag.forceOut _ _ _ q7 _ _ (Tropic.spot_intro q6 q13 0 q10 7 rfl rfl) _ _ (Tropic.spot_intro q6 q13 1 q3 7 rfl rfl) q1
                                                                           (Tropic.Step.cmp_z _ _ _ _ q11) _ (Tropic.Mag.plus _ _ _ _ q14 _ q15) q16 :); (Tropic.Mag.finish _ _ q17 :) :); have q19 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                           (Tropic.spot_intro q6 q13 3 y 7 rfl rfl) q18 :); have q24 := (fun (q4 : ¬Tropic.Cmp q6 q7 q3 q8) => have q20 := (Tropic.Lin.ofSmall q6 q13 false q3 true q8
                                                                           (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.spot_intro q6 q13 2 q8 7 rfl rfl) q4 :); have q21 := (Tropic.Lin.plus q6 q13 false q3 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                           (Nat.pow 7 3))) q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q20 :); have q22 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q3 _
                                                                           (@Tropic.Lin.radd q6 _ q8 _ (@Tropic.spot_intro q6 _ 2 q8 7 rfl rfl) y _ (@Tropic.spot_intro q6 _ 3 y 7 rfl rfl) q3 _ (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl)
                                                                           (@Tropic.Op.subRow q6 q3 y))) _ q21 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl) _ q22 0 (@Tropic.checked q6 q13 _ 7 rfl rfl)
                                                                           (Tropic.Step.cmp_z q6 q7 q3 q10 q1) :) :); have q25 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) (Tropic.Step.cmp_z q6 q7 q3 q10 q1) :);
                                                                           have q26 := (Tropic.Mag.strong _ _ q7 _ _ _ (Tropic.spot_intro q6 q13 2 q8 7 rfl rfl) _ _ (Tropic.spot_intro q6 q13 0 q10 7 rfl rfl) q11 q25 :);
                                                                           have q27 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q13 1 q3 7 rfl rfl) _ _ (Tropic.spot_intro q6 q13 2 q8 7 rfl rfl) (Classical.byContradiction q24)
                                                                           (Tropic.Step.cmp_z q6 q7 q3 q10 q1) (Tropic.Mag.rootMark q6 q7) :); have q29 := (Tropic.Mag.forceOut _ _ _ q7 _ _ (Tropic.spot_intro q6 q13 0 q10 7 rfl rfl) _ _
                                                                           (Tropic.spot_intro q6 q13 1 q3 7 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q11) _ (Tropic.Mag.plus _ _ _ _ q26 _ q27) q28 :); (Tropic.Mag.finish _ _ q29 :)
                                                                         exact Classical.byContradiction q30))
  obtain ⟨i⟩ := Z.aligned Y eq
  exact ⟨_, (X.exact_track Z ⟨X.width,Z.width,u.send_ok h.integral,.of_le (le_max_right ..)⟩ rfl).post i⟩

end Strip

namespace Cutting
open Classical
variable (u : Cutting)

def scroll (T : u.d.R) (w w' : ℝ) :=
  epsilon ((u.band w).Track (u.band w') T)

theorem tracking {T : u.d.R} (h : T.Good u.d.n) {w w' : ℝ} (k : w + T.cost u.d.n ≤ w') :
    (u.band w).Track (u.band w') T (u.scroll T w w') := by
  apply epsilon_spec
  rcases le_total 0 w with h0|h0
  · exact (u.band w).tracking (u.band w') h (.of_le (by
      unfold screen; rw [max_eq_left h0]; (suffices q0 : @LE.le ℝ instDistribLatticeOfLinearOrder.toSemilatticeInf.toLE (w + Op.cost u.d.n T) (max w' 0) from (by
                                              set_option backward.isDefEq.respectTransparency false in
                                              have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                              let q2 := std (Op.cost u.d.n T)
                                              have q3 := Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd (std w) q2) _ (@Transfer.Prog.models_push _ _ _ _ _ q2 _ _ (@Transfer.Prog.models_push _
                                                (PUnit.{1}) _ _ _ _ _ _ q1 (@Transfer.tr_std _ ℝ w)) (@Transfer.tr_std _ ℝ _))
                                              have q4 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std w + q2) _ (fun i => w + Op.cost u.d.n T) q1 q3
                                              have q5 := @Transfer.tr_std ShelfModel.Stage.first ℝ (max w' 0)
                                              have q6 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std (max w' 0)) _ (fun i => max w' 0) q4 q5
                                              have q7 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q6
                                              exact Transfer.finish _ _ q7 (fun (q8 : ShelfModel.Sample) => q0))); exact k.trans (le_max_left ..)))
  · exact ⟨0, WC.Bundle.integral_zero .., fun s => by rw [u.vanish h0]; simp⟩

end OAI.NumberTheory.ShaFiniteness.Init.Cutting
