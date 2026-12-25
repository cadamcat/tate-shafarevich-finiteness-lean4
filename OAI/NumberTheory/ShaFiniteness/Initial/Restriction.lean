-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Initial.Fits
public import OAI.NumberTheory.ShaFiniteness.Initial.Warm
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Hot
public import OAI.NumberTheory.RankCircuits.Square.STA.Restrict

/-!
# Real slot restrictions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Growth HX Filter OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096
open Play (lip)

theorem lip_mono : ∀ {s t}, s ≤ t → lip s ≤ lip t := by
  intro s t h; (suffices q0 : s ≤ t from (by
                   set_option backward.isDefEq.respectTransparency false in
                   have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                   have q2 := Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (lip s) _ (fun i => s) q1 (@Transfer.tr_std ShelfModel.Stage.first Stamp s)
                   have q3 := Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (lip t) _ (fun i => t) q2 (@Transfer.tr_std ShelfModel.Stage.first Stamp t)
                   have q4 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q3
                   exact Transfer.finish _ _ q4 (fun (q5 : ShelfModel.Sample) => q0))); exact h

namespace World
variable (u : World) {s t : Stamp}

def res (s t) : (u.tile s).obj ⟶ₒ (u.tile t).obj :=
  (u.tile s).cold.map (u.tile t).cold (u.z.res (lip s) (lip t))

def rhot (s t v) : (u.tile s).loc v ⟶ₜ (u.tile t).loc v :=
  ((u.tile s).hot v).map ((u.tile t).hot v) (u.z.resY (lip s) (lip t) (std v.1) .canon)

theorem res_surj (h : t ≤ s) : Function.Surjective (u.res s t) :=
  (u.tile s).cold.surjective (u.tile t).cold (u.z.res_surj (u.lip_live s) (lip_mono h))

theorem res_act (h : t ≤ s) {T : u.d.Bop} (k : T.Rat) :
    (u.res s t).comp ((u.tile s).act T) = ((u.tile t).act T).comp (u.res s t) := by
  change (u.res s t).comp ((u.tile s).cold.map _ (u.playX _ T)) =
    ((u.tile t).cold.map (u.tile t).cold (u.playX _ T)).comp _
  rw [res, ← RC.Cold.Link.map_comp, ← RC.Cold.Link.map_comp,
      u.playX_res (u.lip_live s) (lip_mono h) k]

theorem spec (h : t ≤ s) (w w' v) :
    ((u.tile s).can w).Spec ((u.tile t).can w') (u.res s t) v (u.rhot s t v) :=
  ((u.tile s).link w).spec ((u.tile t).link w') v
    (u.z.slot_spec_res (M := .canon) (u.lip_live s) (lip_mono h) (u.has v.1) _ _ u.z.valid_canon)

theorem spec_sep (h : t ≤ s) (w w' v) :
    ((u.tile s).sep w).Spec ((u.tile t).sep w') (u.res s t) v (u.rhot s t v) := by
  have hs : ((u.tile s).sep w).Spec ((u.tile t).sep w') (u.res s t) v _ :=
    ((u.tile s).sepLink w).spec ((u.tile t).sepLink w') v
      (u.z.slot_spec_res (M := .sep) (u.lip_live s) (lip_mono h) (u.has v.1) _ _ u.z.valid_sep)
  have g : ((u.tile s).sep w).Sync ((u.tile t).sep w') (u.res s t) v (u.rhot s t v) :=
    (u.spec h w w' v).sync
  rwa [g.unique hs.sync]

theorem onto (h : t ≤ s) (v) :
    (u.rhot s t v).Onto ((u.tile s).base v) ((u.tile t).base v) := by
  have eq := (u.z.resY_surj_canon (u.lip_live s) (lip_mono h) (u.has v.1)).range
  have k := (((u.tile s).link 0).hot v).onto_base (((u.tile t).link 0).hot v)
    (u.z.resY (lip s) (lip t) (std v.1) .canon) (eq.symm ▸ RC.brief_top)
  erw [eq,← RC.Heat.Link.base,
    ((u.tile s).link 0).base, ((u.tile t).link 0).base] at k
  exact k

theorem res_fee (h : t ≤ s) (w) :
    ((u.tile s).sep w).Fee ((u.tile t).sep w) (u.res s t) (ceiling u.κ t) := by
  have b := u.z.slot_res (u.lip_live s) (lip_mono h) (x := std w) (by (set_option backward.isDefEq.respectTransparency false in
                                                                       let q2 := (Play.z u.toPlay).toSettings
                                                                       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                       let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                       let q6 := ScaleSeq.Slack 600000000
                                                                       have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _
                                                                         (@ScaleSeq.Slack_growth _)) (Tropic.Step.of_zero q5 q6 true q3)
                                                                       have q9 := Tropic.Step.cmp_link q5 (Scale.v q2.G) q6 (Tropic.Step.one q5) (@And.right _ _ (@ScaleSeq.SlackS_cmp _)) q8
                                                                       have q10 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => std w }) 0 (Tropic.Step.one q5) 5 rfl rfl
                                                                       have q11 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => std w }) 1 (std w) 5 rfl rfl
                                                                       have q14 := Tropic.checked q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => std w }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                         (Nat.pow 5 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                         (Nat.pow 5 1))))) 5 rfl rfl
                                                                       have q16 := fun (q1 : ¬Scale.Mod q2.u (std w)) => have q12 := (Tropic.Step.cmp_z q5 (Scale.v q2.u) (std w) (Tropic.Step.one q5) q1 :); have q13 := (Tropic.Mag.weak _ _ _
                                                                         (Tropic.Step.two q5) _ _ q11 _ _ q10 (And.left (trop_std w)) q12 (Tropic.Mag.twoMark q5 (Scale.v q2.u)) :);
                                                                         have q15 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q11 q1 q9 _ q13 q14 :); (Tropic.Mag.finish _ _ q15 :)
                                                                       exact Classical.byContradiction q16)) u.z.worn_sep
  exact ((u.tile s).sepLink w).fee ((u.tile t).sepLink w) _ (by (set_option backward.isDefEq.respectTransparency false in
                                                                 let q2 := (Dock.station u.dock).toSettings
                                                                 have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                 let q4 := Play.z u.toPlay
                                                                 let q5 := q4.toPlates
                                                                 let q6 := Station.slot q4 (lip s) (std w) Swatch.sep
                                                                 let q7 := Station.slot q4 (lip t) (std w) Swatch.sep
                                                                 let q8 := Plates.res q5 (lip s) (lip t)
                                                                 let q9 := Curve.Bundle.pole q6 q7 q8
                                                                 let q10 := Scale.ofReal q2.G (ceiling u.κ t)
                                                                 have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                 let q12 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 }
                                                                 let q13 := Scale.R.val q9 - Scale.R.val q10
                                                                 let q14 := q9 - q10
                                                                 let q15 := @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val q14) (@Scale.R.val q2.G 0)
                                                                 let q16 := Tropic.Op.sub q12 q15 q13
                                                                 let q17 := Tropic.Op.sub q12 q15 (Tropic.Step.zero q12)
                                                                 let q18 := q5.toSettings
                                                                 let q19 := Tropic.Step.cost q12 2
                                                                 let q20 := Tropic.Step.one q12
                                                                 let q21 : (Tropic.Basis q12) := { base := 25, env := Tropic.fork q12 6 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q13) (Tropic.fork q12 1 (fun h => std (ceiling u.κ t))
                                                                                                     fun h => Scale.R.val q9)) (Tropic.fork q12 4 (Tropic.fork q12 3 (fun h => q16) fun h => q15) (Tropic.fork q12 5 (fun h => q17) fun h =>
                                                                                                     Tropic.Step.zero q12))) (Tropic.fork q12 10 (Tropic.fork q12 8 (Tropic.fork q12 7 (fun h => Scale.R.val
                                                                   (Curve.Bundle.pole q6 q7 q8) - Station.tax q4 (lip t)) fun h => (q5.K0 + 2) * Slot.self (lip t)) (Tropic.fork q12 9 (fun h => Tropic.Op.sub q12 (max (Scale.R.val
                                                                   (Curve.Bundle.pole q6 q7 q8) - Station.tax q4 (lip t)) 0) (Scale.R.val (Curve.Bundle.pole q6 q7 q8) - Station.tax q4 (lip t))) fun h => max (Scale.R.val
                                                                   (Curve.Bundle.pole q6 q7 q8) - Station.tax q4 (lip t)) 0)) (Tropic.fork q12 12 (Tropic.fork q12 11 (fun h => Tropic.Op.sub q12 ((q5.K0 + 2) * Slot.self (lip t)) (std
                                                                   (ceiling u.κ t))) fun h => q19) (Tropic.fork q12 13 (fun h => q20) fun h => 2))) }
                                                                 have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q21 3 q16 25 rfl rfl) _ _ (Tropic.spot_intro q12 q21 0 q13 25 rfl rfl) _ _
                                                                   (Tropic.spot_intro q12 q21 4 q15 25 rfl rfl) (Tropic.Op.subRow q12 q15 q13)
                                                                 have q23 := Tropic.spot_intro q12 q21 6 (Tropic.Step.zero q12) 25 rfl rfl
                                                                 have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q21 5 q17 25 rfl rfl) _ _ q23 _ _ (Tropic.spot_intro q12 q21 4 q15 25 rfl rfl) (Tropic.Op.subRow q12 q15
                                                                   (Tropic.Step.zero q12))
                                                                 have q25 := Tropic.Lin.rzPlus _ _ _ q22 _ (Tropic.Lin.rzNeg _ _ _ q24)
                                                                 have q26 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q12 q21 q13 _ (Tropic.spot_intro q12 q21 0 q13 25 rfl rfl) _ _ (@Tropic.spot_intro q12 q21 1 _ 25 rfl rfl) _ _
                                                                   (@Tropic.spot_intro q12 q21 2 _ 25 rfl rfl) (@Tropic.Op.subRow q12 _ _))
                                                                 have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q21 _ (@Tropic.Lin.radd q12 q21 _ _ (@Tropic.spot_intro q12 q21 9 _ 25 rfl rfl) _ _
                                                                   (@Tropic.spot_intro q12 q21 7 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q12 q21 10 _ 25 rfl rfl) (@Tropic.Op.subRow q12 _ _))) _ (@Tropic.Lin.radd q12 q21 _ _
                                                                   (@Tropic.spot_intro q12 q21 11 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q12 q21 1 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q12 q21 8 _ 25 rfl rfl) (@Tropic.Op.subRow q12 _ _))
                                                                 have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 q21 _ _ (@Tropic.spot_intro q12 q21 7 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q12 q21 8 _ 25 rfl rfl) _ _
                                                                   (@Tropic.spot_intro q12 q21 2 _ 25 rfl rfl) (@Tropic.Op.subRow q12 _ _)) _ q27
                                                                 have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q26 _ q25) _ q28
                                                                 have q30 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q12))
                                                                 have q32 := Tropic.Lin.ofGood _ _ false q15 false _ _ q23 rfl
                                                                 have q40 := @Nat.le_of_ble_eq_true (Nat.succ 200000000) 300000000 rfl
                                                                 have q41 := @Iff.mp _ (¬Tropic.Cmp q12 (ScaleSeq.Q 200000000) (ScaleSeq.Q 300000000) q20) (@Iff.refl _) (ScaleSeq.Q_gap q40)
                                                                 have q42 := Tropic.Step.cmp_link q12 q18.bar (ScaleSeq.Q 300000000) q20 (@And.right _ _ (@ScaleSeq.QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q41)
                                                                 let q53 := Tropic.Step.two q12
                                                                 have q58 := fun (q56 : Tropic.Good q12 false false q19) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q56)
                                                                 have q75 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q21 _ q13 _ (@Tropic.Lin.rzPlus q12 q21 _ (@Tropic.Lin.rzNeg q12 q21 _ q22) _ q24)) (Tropic.Pack.swap
                                                                   (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Lin.ofGood _ _ false q13 true _ _ q23 rfl)
                                                                 have q92 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q12 q21 14 2 25 rfl rfl) _ _ (Tropic.spot_intro q12 q21 13 q20 25 rfl rfl) _ _ (Tropic.Op.castRow q12 2)
                                                                 have q93 := Tropic.Lin.ofZero q12 q21 true 2 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                   (Tropic.Pack.spot (Nat.pow 25 13)) 2)))) (Tropic.Lin.rzNeg _ _ _ q92)
                                                                 have q96 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q12 2)
                                                                 have q98 := fun (q91 : ¬Tropic.Cmp q12 q53 2 q20) => have q94 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q21 13 q20 25 rfl rfl) q91 :);
                                                                   have q95 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13))) q94 2 :);
                                                                   (Tropic.Lin.finish q12 q21 true 2 true (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.spot_intro q12 q21 14 2 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                      (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 13)) 2)))) (Tropic.Pack.times
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13))) 2)) (Tropic.Lin.plus _ _ _ _ _ q93 _ q95) 0 (@Tropic.checked q12 q21 _ 25 rfl rfl) q96 :)
                                                                 have q101 := fun (q99 : Tropic.Good q12 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q12 2) (Tropic.Step.of_zero _ _ true q99)
                                                                 have q102 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q21 14 2 25 rfl rfl) _ _ (Tropic.spot_intro q12 q21 13 q20 25 rfl rfl) (Classical.byContradiction q98) q101
                                                                   (Tropic.Mag.twoMark q12 (Scale.v q18.u))
                                                                 have q110 := Tropic.Lin.ofGood _ _ true q17 false _ _ (@Tropic.spot_intro q12 q21 9 _ 25 rfl rfl) (@Tropic.Op.maxX q12 _ _)
                                                                 have q111 := Tropic.spot_intro q12 q21 11 (Tropic.Op.sub q12 ((q5.K0 + 2) * Slot.self (lip t)) (std (ceiling u.κ t))) 25 rfl rfl
                                                                 have q112 := @Iff.mp (Station.tax q4 (lip t) ≤ std (ceiling u.κ t)) (Tropic.Good q12 true true (Tropic.Op.sub q12 ((q5.K0 + 2) * Slot.self (lip t)) (std (ceiling u.κ t))))
                                                                   (@Tropic.Op.leSub q12 _ _) (Play.tax_le u.toPlay t)
                                                                 have q113 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 9)) q110 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q111 q112)
                                                                 have q123 := fun (q1 : ¬AlmostLE 2 q9 q10) => have q38 := (fun (q37 : ¬Grow 2 1 (max q14 0)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q37) :); have q39 := (@Iff.mp _
                                                                   (Tropic.Cmp q12 2 q20 q15) (@RTrop.grow _ _ _ _) (Classical.byContradiction q38) :); have q44 := (fun (q31 : ¬Tropic.Good q12 false false q16) =>
                                                                   have q33 := (Tropic.Op.maxComp q12 q13 (Tropic.Step.zero q12) q31 :); have q34 := (Tropic.Lin.ofGood _ _ false q15 false _ _
                                                                   (Tropic.spot_intro q12 q21 5 q17 25 rfl rfl) q33 :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 6)) q32 (Tropic.Pack.spot (Nat.pow 25 5)) q34 :);
                                                                   have q36 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q21 _ q15 _ (Tropic.Lin.rzNeg _ _ _ q24)) _ q35 :); (Tropic.Lin.finish q12 q21 false q15 false
                                                                   (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.spot_intro q12 q21 4 q15 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                   (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6))
                                                                   (Tropic.Pack.spot (Nat.pow 25 5)))) q36 0 (@Tropic.checked q12 q21 _ 25 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ q39 q42) :) :); have q45 := (Tropic.Step.of_zero _ _ true
                                                                   (Classical.byContradiction q44) :); have q46 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q12 q21 3 q16 25 rfl rfl) q45 :); have q47 := (Tropic.Lin.plus _ _ _ _
                                                                   (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q23 q30) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) q46 :);
                                                                   have q48 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q29) _ q47 :); have q52 := (fun (q50 : Tropic.Good q12 false false q17) =>
                                                                   Tropic.Lin.finish q12 q21 false q15 false (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.spot_intro q12 q21 4 q15 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))))
                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 5)))) (@Tropic.Lin.plus q12 q21 _ q15 _ (@Tropic.Lin.ofZero q12 q21 _ q15 _
                                                                   (Tropic.Lin.rzNeg _ _ _ q24)) _ (@Tropic.Lin.plus q12 q21 _ q15 _ q32 _ (@Tropic.Lin.ofGood q12 q21 _ q15 _ q17 _ (Tropic.spot_intro q12 q21 5 q17 25 rfl rfl) q50))) 0
                                                                   (@Tropic.checked q12 q21 _ 25 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ q39 q42) :); have q67 := (fun (q65 : Tropic.Cmp q12 q53 q15 q16) => Tropic.Step.cmp_link _ _ _ _ q65
                                                                   (Tropic.Step.cmp_link _ _ _ _ q39 q42) (Classical.byContradiction q44) :); have q68 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                   (Tropic.spot_intro q12 q21 3 q16 25 rfl rfl) q67 :); have q72 := (fun (q63 : ¬Tropic.Cmp q12 q53 q15 q13) => have q64 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                   (Tropic.spot_intro q12 q21 0 q13 25 rfl rfl) q63 :); have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 0)) q64 (Tropic.Pack.spot (Nat.pow 25 3)) q68 :);
                                                                   have q70 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q21 _ q15 _ (@Tropic.Lin.rzNeg q12 q21 _ q22)) _ q69 :); (Tropic.Lin.finish q12 q21 false q15 false
                                                                   (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.spot_intro q12 q21 4 q15 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                   (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0))
                                                                   (Tropic.Pack.spot (Nat.pow 25 3)))) q70 0 (@Tropic.checked q12 q21 _ 25 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ q39 q42) :) :); have q73 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                   (Tropic.spot_intro q12 q21 4 q15 25 rfl rfl) _ _ (Tropic.spot_intro q12 q21 0 q13 25 rfl rfl) (Classical.byContradiction q72) (Tropic.Step.cmp_link _ _ _ _ q39 q42)
                                                                   (Tropic.Mag.twoMark q12 (Scale.v q18.u)) :); have q77 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q72) (Tropic.Step.cmp_link _ _ _ _ q39 q42) :);
                                                                   have q79 := (fun (q76 : Tropic.Cmp q12 q53 q13 q16) => Tropic.Step.cmp_link _ _ _ _ q76 q77 (Classical.byContradiction q44) :);
                                                                   have q80 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q21 3 q16 25 rfl rfl) q79 :); have q84 := (fun (q74 : ¬Tropic.Cmp q12 q53 q13 q17) =>
                                                                   have q81 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q21 5 q17 25 rfl rfl) q74 :); have q82 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                   (Nat.pow 25 3)) q80 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))) q81 :); (Tropic.Lin.finish q12 q21 false q13 true (Tropic.Pack.spot (Nat.pow 25 0))
                                                                   (Tropic.spot_intro q12 q21 0 q13 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                   (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                   (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))
                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) (Tropic.Lin.plus _ _ _ _ _ q75 _ q82) 0
                                                                   (@Tropic.checked q12 q21 _ 25 rfl rfl) q77 :) :); have q85 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q21 0 q13 25 rfl rfl) _ _
                                                                   (Tropic.spot_intro q12 q21 5 q17 25 rfl rfl) (Classical.byContradiction q84) q77 (Tropic.Mag.twoMark q12 (Scale.v q18.u)) :); have q108 := (fun
                                                                   (q49 : Tropic.Promo q12 true q17 (max (Scale.R.val (Curve.Bundle.pole q6 q7 q8) - Station.tax q4 (lip t)) 0)) => have q54 := (Tropic.Step.cmp_link _ q53 _ _
                                                                   (@Tropic.Step.promo_cmp q12 q17 _ _ q49) q52 :); have q86 := (Tropic.Mag.plus _ _ _ _ q85 _ (@Tropic.Mag.weak q12 q21 _ q53 q17 _
                                                                   (Tropic.spot_intro q12 q21 5 q17 25 rfl rfl) _ _ (@Tropic.spot_intro q12 q21 10 _ 25 rfl rfl) (@Tropic.Step.promo_cmp q12 q17 _ _ q49) q52 (Tropic.Mag.twoMark q12
                                                                   (Scale.v q18.u))) :); have q89 := (fun (q55 : Tropic.Cmp q12 q53 q19 q20) => have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q21 12 q19 25 rfl rfl) _ _
                                                                   (Tropic.spot_intro q12 q21 13 q20 25 rfl rfl) q55 q58 (Tropic.Mag.twoMark q12 (Scale.v q18.u)) :); have q60 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q21 _ _
                                                                   (@Tropic.Mag.negUnit q12 q21 _ (@Tropic.Mag.ofOne q12 q21 _ (Tropic.spot_intro q12 q21 13 q20 25 rfl rfl)))) _ q59 :); have q61 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                   (Tropic.spot_intro q12 q21 12 q19 25 rfl rfl) _ q60 (@Tropic.checked q12 q21 _ 25 rfl rfl) :); have q62 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                   (Tropic.spot_intro q12 q21 13 q20 25 rfl rfl) _ _ (Tropic.spot_intro q12 q21 4 q15 25 rfl rfl) q39 q42 q61 :); have q87 := (Tropic.Mag.plus _ _ _ _
                                                                   (Tropic.Mag.plus _ _ _ _ q62 _ q73) _ q86 :); have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q12 q21 10 _ 25 rfl rfl) _ _
                                                                   (Tropic.spot_intro q12 q21 13 q20 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Curve.Bundle.Budget.pole _ _ _ _ _ _ _ _ _ _ _ _ q6 q7 q8 _ b)) q54 _ q87
                                                                   (@Tropic.checked q12 q21 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q88 :) :); have q90 := (Tropic.Mag.weak _ _ _ q53 _ _ (Tropic.spot_intro q12 q21 12 q19 25 rfl rfl) _ _
                                                                   (Tropic.spot_intro q12 q21 14 2 25 rfl rfl) (Tropic.Step.cost_ub _ _ q89) q58 (Tropic.Mag.twoMark q12 (Scale.v q18.u)) :); have q103 := (Tropic.Mag.plus _ _ _ _
                                                                   (@Tropic.Mag.ofUnit q12 q21 _ _ (@Tropic.Mag.negUnit q12 q21 _ (@Tropic.Mag.ofOne q12 q21 _ (Tropic.spot_intro q12 q21 13 q20 25 rfl rfl)))) _
                                                                   (Tropic.Mag.plus _ _ _ _ q90 _ q102) :); have q104 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q12 q21 12 q19 25 rfl rfl) _ q103
                                                                   (@Tropic.checked q12 q21 _ 25 rfl rfl) :); have q105 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q21 13 q20 25 rfl rfl) _ _
                                                                   (Tropic.spot_intro q12 q21 4 q15 25 rfl rfl) q39 q42 q104 :); have q106 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q105 _ q73) _ q86 :);
                                                                   have q107 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q12 q21 10 _ 25 rfl rfl) _ _ (Tropic.spot_intro q12 q21 13 q20 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                   (@Curve.Bundle.Budget.pole _ _ _ _ _ _ _ _ _ _ _ _ q6 q7 q8 _ b)) q54 _ q106 (@Tropic.checked q12 q21 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q107 :) :);
                                                                   have q109 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q12 q21 10 _ 25 rfl rfl) q108 :); have q114 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                   (Tropic.Pack.spot (Nat.pow 25 10))) q109 _ q113 :); have q121 := (fun (q115 : Tropic.Good q12 true true q17) => have q116 := (Tropic.Step.sign_zero _ q17
                                                                   (Tropic.Op.maxY q12 q13 (Tropic.Step.zero q12)) q115 :); have q117 := (Tropic.Lin.ofGood _ _ false q15 false _ _ (Tropic.spot_intro q12 q21 5 q17 25 rfl rfl) q116 :);
                                                                   have q118 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 6)) q32 (Tropic.Pack.spot (Nat.pow 25 5)) q117 :); have q119 := (Tropic.Lin.plus _ _ _ _ _
                                                                   (@Tropic.Lin.ofZero q12 q21 _ q15 _ (Tropic.Lin.rzNeg _ _ _ q24)) _ q118 :); (Tropic.Lin.finish q12 q21 false q15 false (Tropic.Pack.spot (Nat.pow 25 4))
                                                                   (Tropic.spot_intro q12 q21 4 q15 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot
                                                                   (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 5)))) q119 0
                                                                   (@Tropic.checked q12 q21 _ 25 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ q39 q42) :) :);
                                                                   (Tropic.Lin.finish q12 q21 true q17 true (Tropic.Pack.spot (Nat.pow 25 5)) (@Tropic.spot_intro _ _ 5 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap
                                                                      (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 0)))
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot
                                                                      (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7))
                                                                      (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                      (Nat.pow 25 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.plus
                                                                      (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))))) (Tropic.Lin.plus _ _ _ _ _ q48 _ q114) 0
                                                                      (@Tropic.checked q12 q21 _ 25 rfl rfl) q121 :)
                                                                 exact Classical.byContradiction q123))

end OAI.NumberTheory.ShaFiniteness.Init.World
