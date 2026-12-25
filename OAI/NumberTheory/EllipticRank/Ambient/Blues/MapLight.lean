-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Ambient.Gallery.Reel

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ
set_option synthInstance.maxSize 4096

open NSA HX Growth ScaleSeq
open scoped Performance
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
namespace Run
variable (z : Run)

/-- Internal slot permission: covers both `Live` and `Extra`, so sufficient
 when gating construction of morphisms (see `Intermission`). -/
def Lamp (s : Slot) :=
  z.Spot s ∧ s.t ≤ z.bar

variable {s t : Slot}

lemma lamp_live (h : z.cfg.Live s) : z.Lamp s :=
  ⟨z.live_spot z.v h, by (set_option backward.isDefEq.respectTransparency false in
                          have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                          let q4 := Tropic.Step.two q3
                          let q5 := (cfg z).toSettings
                          let q6 := Tropic.Step.one q3
                          have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          have q8 := @Iff.mp _ (¬Tropic.Cmp q3 q4 (Scale.v q5.G) q6) (Iff.refl (¬Grow 2 (Scale.v q5.sharp) 1)) (And.left (Settings.on_sharp q5))
                          have q9 := Tropic.Step.cmp_link q3 (Scale.v q5.G) (Scale.v q5.G) q6 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
                          let q10 := (Playhouse.high z.toPlayhouse).bar
                          let q11 := Params.floorWide (cfg z)
                          have q12 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q6) fun h => q10) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Params.slotCap (cfg z)))
                                                                (Tropic.fork q3 3 (fun h => Params.slotCap (cfg z)) fun h => q11))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => Tropic.Step.cost q3 q11) (Tropic.fork q3 6 (fun h => Scale.v
                            (Params.d (cfg z))) fun h => Tropic.Step.cost q3 (Scale.v (Params.d (cfg z))))) (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 (Slot.t s) q10) (Tropic.fork q3 9 (fun h => Slot.t s) fun h => Tropic.Op.sub q3
                            (Slot.t s) (Params.slotCap (cfg z))))) }) 2 (Tropic.Step.cost q3 (Params.slotCap (cfg z))) 11 rfl rfl
                          have q13 := Tropic.Mag.rootMark q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Scale.v (Params.d (cfg z))) (Params.slotCap (cfg z))) q11)
                          have q14 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q13)
                          have q15 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _ (@Tropic.spot_intro q3 _ 0 q6 11 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q12 q14)
                          have q16 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v q5.u) (Params.slotCap (cfg z)) q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap _)))
                          have q17 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q6) fun h => q10) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Params.slotCap (cfg z)))
                                                                (Tropic.fork q3 3 (fun h => Params.slotCap (cfg z)) fun h => q11))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => Tropic.Step.cost q3 q11) (Tropic.fork q3 6 (fun h => Scale.v
                            (Params.d (cfg z))) fun h => Tropic.Step.cost q3 (Scale.v (Params.d (cfg z))))) (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 (Slot.t s) q10) (Tropic.fork q3 9 (fun h => Slot.t s) fun h => Tropic.Op.sub q3
                            (Slot.t s) (Params.slotCap (cfg z))))) }) 3 (Params.slotCap (cfg z)) 11 rfl rfl
                          have q18 := Tropic.Mag.twoMark q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Scale.v (Params.d (cfg z))) (Params.slotCap (cfg z))) q11)
                          have q19 := Tropic.Mag.weak _ _ _ q4 _ _ q17 _ _ q12 (Tropic.Step.cost_lb q3 (Params.slotCap (cfg z))) (Tropic.Step.cmp_z _ _ _ _ q16) q18
                          have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 8 _ 11 rfl rfl) q10 _ (@Tropic.spot_intro q3 _ 1 q10 11 rfl rfl) _ _
                            (@Tropic.spot_intro q3 _ 9 _ 11 rfl rfl) (@Tropic.Op.subRow q3 _ q10))) _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 10 _ 11 rfl rfl) _ _ q17 _ _ (@Tropic.spot_intro q3 _ 9 _ 11 rfl rfl)
                            (@Tropic.Op.subRow q3 _ _))
                          have q25 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q6) fun h => q10) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Params.slotCap (cfg z)))
                                                                (Tropic.fork q3 3 (fun h => Params.slotCap (cfg z)) fun h => q11))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => Tropic.Step.cost q3 q11) (Tropic.fork q3 6 (fun h => Scale.v
                            (Params.d (cfg z))) fun h => Tropic.Step.cost q3 (Scale.v (Params.d (cfg z))))) (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 (Slot.t s) q10) (Tropic.fork q3 9 (fun h => Slot.t s) fun h => Tropic.Op.sub q3
                            (Slot.t s) (Params.slotCap (cfg z))))) }) 8 (Tropic.Op.sub q3 (Slot.t s) q10) 11 rfl rfl
                          have q28 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q6) fun h => q10) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Params.slotCap (cfg z)))
                                                                (Tropic.fork q3 3 (fun h => Params.slotCap (cfg z)) fun h => q11))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => Tropic.Step.cost q3 q11) (Tropic.fork q3 6 (fun h => Scale.v
                            (Params.d (cfg z))) fun h => Tropic.Step.cost q3 (Scale.v (Params.d (cfg z))))) (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 (Slot.t s) q10) (Tropic.fork q3 9 (fun h => Slot.t s) fun h => Tropic.Op.sub q3
                            (Slot.t s) (Params.slotCap (cfg z))))) }) 10 (Tropic.Op.sub q3 (Slot.t s) (Params.slotCap (cfg z))) 11 rfl rfl
                          have q29 := Tropic.Op.leSub q3 (Slot.t s) (Params.slotCap (cfg z))
                          have q30 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (Slot.t s) (Params.slotCap (cfg z)))) q29 (And.right (@And.right _ _ h))
                          have q32 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q5)))
                          have q33 := @Iff.mp (0 < q5.bar) (¬Tropic.Good q3 true true q10) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q10) q32
                          have q37 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v q5.u) q10 q6) (@Iff.refl _) (@And.right _ _ (@Settings.on_u _))
                          have q40 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q6) fun h => q10) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Params.slotCap (cfg z)))
                                                                (Tropic.fork q3 3 (fun h => Params.slotCap (cfg z)) fun h => q11))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => Tropic.Step.cost q3 q11) (Tropic.fork q3 6 (fun h => Scale.v
                            (Params.d (cfg z))) fun h => Tropic.Step.cost q3 (Scale.v (Params.d (cfg z))))) (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 (Slot.t s) q10) (Tropic.fork q3 9 (fun h => Slot.t s) fun h => Tropic.Op.sub q3
                            (Slot.t s) (Params.slotCap (cfg z))))) }) 0 q6 11 rfl rfl
                          have q41 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q6) fun h => q10) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Params.slotCap (cfg z)))
                                                                (Tropic.fork q3 3 (fun h => Params.slotCap (cfg z)) fun h => q11))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => Tropic.Step.cost q3 q11) (Tropic.fork q3 6 (fun h => Scale.v
                            (Params.d (cfg z))) fun h => Tropic.Step.cost q3 (Scale.v (Params.d (cfg z))))) (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 (Slot.t s) q10) (Tropic.fork q3 9 (fun h => Slot.t s) fun h => Tropic.Op.sub q3
                            (Slot.t s) (Params.slotCap (cfg z))))) }) 1 q10 11 rfl rfl
                          have q42 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v (Params.d (cfg z))) q10 q6) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d _))
                          have q43 := Tropic.checked q3 ({ base := 11, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q6) fun h => q10) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Params.slotCap (cfg z)))
                                                             (Tropic.fork q3 3 (fun h => Params.slotCap (cfg z)) fun h => q11))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => Tropic.Step.cost q3 q11) (Tropic.fork q3 6 (fun h => Scale.v
                            (Params.d (cfg z))) fun h => Tropic.Step.cost q3 (Scale.v (Params.d (cfg z))))) (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 (Slot.t s) q10) (Tropic.fork q3 9 (fun h => Slot.t s) fun h => Tropic.Op.sub q3
                            (Slot.t s) (Params.slotCap (cfg z))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))
                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl
                          have q45 := @Iff.mp _ (¬Tropic.Cmp q3 (Params.slotCap (cfg z)) q11 q6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap _)))
                          have q46 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v q5.u) q11 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide _)))
                          have q47 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q6) fun h => q10) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Params.slotCap (cfg z)))
                                                                (Tropic.fork q3 3 (fun h => Params.slotCap (cfg z)) fun h => q11))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => Tropic.Step.cost q3 q11) (Tropic.fork q3 6 (fun h => Scale.v
                            (Params.d (cfg z))) fun h => Tropic.Step.cost q3 (Scale.v (Params.d (cfg z))))) (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 (Slot.t s) q10) (Tropic.fork q3 9 (fun h => Slot.t s) fun h => Tropic.Op.sub q3
                            (Slot.t s) (Params.slotCap (cfg z))))) }) 4 q11 11 rfl rfl
                          have q48 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q6) fun h => q10) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Params.slotCap (cfg z)))
                                                                (Tropic.fork q3 3 (fun h => Params.slotCap (cfg z)) fun h => q11))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => Tropic.Step.cost q3 q11) (Tropic.fork q3 6 (fun h => Scale.v
                            (Params.d (cfg z))) fun h => Tropic.Step.cost q3 (Scale.v (Params.d (cfg z))))) (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 (Slot.t s) q10) (Tropic.fork q3 9 (fun h => Slot.t s) fun h => Tropic.Op.sub q3
                            (Slot.t s) (Params.slotCap (cfg z))))) }) 5 (Tropic.Step.cost q3 q11) 11 rfl rfl
                          have q49 := Tropic.Mag.weak _ _ _ q4 _ _ q47 _ _ q48 (Tropic.Step.cost_lb q3 q11) (Tropic.Step.cmp_z _ _ _ _ q46) q18
                          have q50 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q3 _ _ q11 _ (@Tropic.spot_intro q3 _ 5 _ 11 rfl rfl) (@Tropic.Mag.rightMark q3 _ _ q11 q13)) _ q49
                          have q51 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _ q40)) _ q50
                          have q52 := Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ (@Tropic.spot_intro q3 _ 4 q11 11 rfl rfl) q45 q9 _ q51 (@Tropic.checked q3 _ _ 11 rfl rfl)
                          have q53 := @Iff.mp _ (¬Tropic.Cmp q3 q11 (Scale.v (Params.d (cfg z))) q6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide _)))
                          have q54 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _ q40)) _ (@Tropic.Mag.plus q3 _ _ _ (@Tropic.Mag.marked q3 _ _ _ _ (@Tropic.spot_intro q3 _ 7 _ 11 rfl rfl)
                            (@Tropic.Mag.leftMark q3 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q13))) _ (@Tropic.Mag.weak q3 _ _ q4 _ _ (@Tropic.spot_intro q3 _ 6 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 7 _ 11 rfl rfl)
                            (@Tropic.Step.cost_lb q3 _) (@Tropic.Step.cmp_z q3 q11 _ q6 q53) q18))
                          have q55 := Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ (@Tropic.spot_intro q3 _ 6 _ 11 rfl rfl) q53 q9 _ q54 (@Tropic.checked q3 _ _ 11 rfl rfl)
                          have q57 := fun (q1 : ¬Slot.t s ≤ Playhouse.bar z.toPlayhouse) => have q24 := (fun (q22 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 (Slot.t s) q10)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ q10)
                            (@Tropic.Step.sign_cover q3 _ q22)) :); have q26 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q25 (Classical.byContradiction q24) :); have q27 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q21)
                            (Tropic.Pack.spot (Nat.pow 11 8)) q26 :); have q35 := (fun (q20 : ¬Tropic.Promo q3 true q10 (Params.slotCap (cfg z))) => have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))
                            (@Tropic.Lin.ofNotPromo q3 _ q10 _ _ _ q17 q20) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q28 q30) :); (Tropic.Lin.finish q3
                            ({ base := 11, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q6) fun h => q10) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Params.slotCap (cfg z))) (Tropic.fork q3 3 (fun h =>
                                 Params.slotCap (cfg z)) fun h => q11))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => Tropic.Step.cost q3 q11) (Tropic.fork q3 6 (fun h => Scale.v (Params.d (cfg z))) fun h => Tropic.Step.cost q3 (Scale.v
                            (Params.d (cfg z))))) (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 (Slot.t s) q10) (Tropic.fork q3 9 (fun h => Slot.t s) fun h => Tropic.Op.sub q3 (Slot.t s) (Params.slotCap (cfg z))))) }) true q10 true
                            (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q3 _ 1 q10 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 10)) (Tropic.Pack.spot (Nat.pow 11 3)))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))))) (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 11 10))))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q31) 0 (@Tropic.checked q3 _ _ 11 rfl rfl) q33 :) :); have q36 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q35) :);
                            have q38 := (Tropic.Mag.weak _ _ _ q4 _ _ (@Tropic.spot_intro q3 _ 1 q10 11 rfl rfl) _ _ q17 q36 (Tropic.Step.cmp_z _ _ _ _ q37) q18 :); have q39 := (Tropic.Mag.plus _ _ _ _ q15 _
                            (Tropic.Mag.plus _ _ _ _ q19 _ q38) :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ q41 q42 q9 _ q39 q43 :); have q56 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q44 q52) q55 :);
                            (Tropic.Mag.finish _ _ q56 :)
                          exact Classical.byContradiction q57)⟩

lemma lamp_extra (h : z.cfg.Extra s) : z.Lamp s :=
  ⟨z.extra_spot z.v h, by unfold Params.Extra at h; (set_option backward.isDefEq.respectTransparency false in
                                                     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                     let q4 := Tropic.Step.two q3
                                                     let q5 := Tropic.Step.one q3
                                                     have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                     have q7 := And.left (Settings.on_sharp ((cfg z).toSettings))
                                                     have q8 := @Iff.mp _ (¬Tropic.Cmp q3 q4 (Scale.v (cfg z).G) q5) (Iff.refl (¬Grow 2 (Scale.v (cfg z).sharp) 1)) q7
                                                     have q9 := Tropic.Step.cmp_link q3 (Scale.v (cfg z).G) (Scale.v (cfg z).G) q5 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                     let q10 := (Playhouse.high z.toPlayhouse).bar
                                                     have q11 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q10) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3
                                                                                           (Params.loft (cfg z))) fun h => Params.loft (cfg z))) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => Scale.v (Params.bigger (cfg z))) fun h =>
                                                       Tropic.Step.cost q3 (Scale.v (Params.bigger (cfg z)))) (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 (Slot.t s) q10) (Tropic.fork q3 7 (fun h => Slot.t s) fun h => Tropic.Op.sub q3
                                                       (Slot.t s) (Params.loft (cfg z))))) }) 0 q5 11 rfl rfl
                                                     have q12 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q3 (Scale.v (Params.bigger (cfg z))) (Params.loft (cfg z))) _ (Tropic.Mag.ofOne _ _ _ q11)
                                                     have q13 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q10) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3
                                                                                           (Params.loft (cfg z))) fun h => Params.loft (cfg z))) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => Scale.v (Params.bigger (cfg z))) fun h =>
                                                       Tropic.Step.cost q3 (Scale.v (Params.bigger (cfg z)))) (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 (Slot.t s) q10) (Tropic.fork q3 7 (fun h => Slot.t s) fun h => Tropic.Op.sub q3
                                                       (Slot.t s) (Params.loft (cfg z))))) }) 2 (Tropic.Step.cost q3 (Params.loft (cfg z))) 11 rfl rfl
                                                     have q14 := Tropic.Mag.rootMark q3 (Tropic.Mag.join q3 (Scale.v (Params.bigger (cfg z))) (Params.loft (cfg z)))
                                                     have q15 := Tropic.Mag.marked _ _ _ _ _ q13 (Tropic.Mag.rightMark _ _ _ _ q14)
                                                     have q16 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v (Params.basic (cfg z))) (Params.loft (cfg z)) q5) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.loft_gaps _)))
                                                     have q17 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q10) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3
                                                                                           (Params.loft (cfg z))) fun h => Params.loft (cfg z))) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => Scale.v (Params.bigger (cfg z))) fun h =>
                                                       Tropic.Step.cost q3 (Scale.v (Params.bigger (cfg z)))) (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 (Slot.t s) q10) (Tropic.fork q3 7 (fun h => Slot.t s) fun h => Tropic.Op.sub q3
                                                       (Slot.t s) (Params.loft (cfg z))))) }) 3 (Params.loft (cfg z)) 11 rfl rfl
                                                     have q18 := Tropic.Mag.twoMark q3 (Tropic.Mag.join q3 (Scale.v (Params.bigger (cfg z))) (Params.loft (cfg z)))
                                                     have q19 := Tropic.Mag.weak _ _ _ q4 _ _ q17 _ _ q13 (Tropic.Step.cost_lb q3 (Params.loft (cfg z))) (Tropic.Step.cmp_z _ _ _ _ q16) q18
                                                     have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 6 _ 11 rfl rfl) q10 _ (@Tropic.spot_intro q3 _ 1 q10 11 rfl rfl) _ _
                                                       (@Tropic.spot_intro q3 _ 7 _ 11 rfl rfl) (@Tropic.Op.subRow q3 _ q10))) _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 8 _ 11 rfl rfl) _ _ q17 _ _
                                                       (@Tropic.spot_intro q3 _ 7 _ 11 rfl rfl) (@Tropic.Op.subRow q3 _ _))
                                                     have q25 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q10) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3
                                                                                           (Params.loft (cfg z))) fun h => Params.loft (cfg z))) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => Scale.v (Params.bigger (cfg z))) fun h =>
                                                       Tropic.Step.cost q3 (Scale.v (Params.bigger (cfg z)))) (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 (Slot.t s) q10) (Tropic.fork q3 7 (fun h => Slot.t s) fun h => Tropic.Op.sub q3
                                                       (Slot.t s) (Params.loft (cfg z))))) }) 6 (Tropic.Op.sub q3 (Slot.t s) q10) 11 rfl rfl
                                                     have q28 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q10) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3
                                                                                           (Params.loft (cfg z))) fun h => Params.loft (cfg z))) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => Scale.v (Params.bigger (cfg z))) fun h =>
                                                       Tropic.Step.cost q3 (Scale.v (Params.bigger (cfg z)))) (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 (Slot.t s) q10) (Tropic.fork q3 7 (fun h => Slot.t s) fun h => Tropic.Op.sub q3
                                                       (Slot.t s) (Params.loft (cfg z))))) }) 8 (Tropic.Op.sub q3 (Slot.t s) (Params.loft (cfg z))) 11 rfl rfl
                                                     have q29 := Tropic.Op.leSub q3 (Slot.t s) (Params.loft (cfg z))
                                                     have q30 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (Slot.t s) (Params.loft (cfg z)))) q29 (@And.left _ _ h)
                                                     have q32 := And.right (And.right (Settings.gaps ((cfg z).toSettings)))
                                                     have q33 := @Iff.mp (0 < (cfg z).bar) (¬Tropic.Good q3 true true q10) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q10) (And.left q32)
                                                     have q37 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v (Params.d (cfg z))) q10 q5) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d _))
                                                     have q40 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q10) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3
                                                                                           (Params.loft (cfg z))) fun h => Params.loft (cfg z))) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => Scale.v (Params.bigger (cfg z))) fun h =>
                                                       Tropic.Step.cost q3 (Scale.v (Params.bigger (cfg z)))) (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 (Slot.t s) q10) (Tropic.fork q3 7 (fun h => Slot.t s) fun h => Tropic.Op.sub q3
                                                       (Slot.t s) (Params.loft (cfg z))))) }) 1 q10 11 rfl rfl
                                                     have q41 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v (Params.bigger (cfg z))) q10 q5) (@Iff.refl _) (@And.right _ _ (@Params.gaps_bigger _))
                                                     have q42 := Tropic.checked q3 ({ base := 11, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q10) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3
                                                                                        (Params.loft (cfg z))) fun h => Params.loft (cfg z))) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => Scale.v (Params.bigger (cfg z))) fun h =>
                                                       Tropic.Step.cost q3 (Scale.v (Params.bigger (cfg z)))) (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 (Slot.t s) q10) (Tropic.fork q3 7 (fun h => Slot.t s) fun h => Tropic.Op.sub q3
                                                       (Slot.t s) (Params.loft (cfg z))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl
                                                     have q44 := @Iff.mp _ (¬Tropic.Cmp q3 (Params.loft (cfg z)) (Scale.v (Params.bigger (cfg z))) q5) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.loft_gaps _)))
                                                     have q45 := Tropic.Step.cost_lb q3 (Scale.v (Params.bigger (cfg z)))
                                                     have q46 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v (Params.basic (cfg z))) (Scale.v (Params.bigger (cfg z))) q5) (@Iff.refl _) (@And.left _ _ (@Params.gaps_bigger _))
                                                     have q47 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q10) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3
                                                                                           (Params.loft (cfg z))) fun h => Params.loft (cfg z))) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => Scale.v (Params.bigger (cfg z))) fun h =>
                                                       Tropic.Step.cost q3 (Scale.v (Params.bigger (cfg z)))) (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 (Slot.t s) q10) (Tropic.fork q3 7 (fun h => Slot.t s) fun h => Tropic.Op.sub q3
                                                       (Slot.t s) (Params.loft (cfg z))))) }) 4 (Scale.v (Params.bigger (cfg z))) 11 rfl rfl
                                                     have q48 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q10) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3
                                                                                           (Params.loft (cfg z))) fun h => Params.loft (cfg z))) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => Scale.v (Params.bigger (cfg z))) fun h =>
                                                       Tropic.Step.cost q3 (Scale.v (Params.bigger (cfg z)))) (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 (Slot.t s) q10) (Tropic.fork q3 7 (fun h => Slot.t s) fun h => Tropic.Op.sub q3
                                                       (Slot.t s) (Params.loft (cfg z))))) }) 5 (Tropic.Step.cost q3 (Scale.v (Params.bigger (cfg z)))) 11 rfl rfl
                                                     have q49 := Tropic.Mag.weak _ _ _ q4 _ _ q47 _ _ q48 q45 (Tropic.Step.cmp_z _ _ _ _ q46) q18
                                                     have q50 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q3 _ _ _ _ (@Tropic.spot_intro q3 _ 5 _ 11 rfl rfl) (@Tropic.Mag.leftMark q3 _ _ _ q14)) _ q49
                                                     have q51 := Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ (@Tropic.spot_intro q3 _ 4 _ 11 rfl rfl) q44 q9 _ (Tropic.Mag.plus _ _ _ _ q12 _ q50) (@Tropic.checked q3 _ _ 11 rfl rfl)
                                                     have q53 := fun (q1 : ¬Slot.t s ≤ Playhouse.bar z.toPlayhouse) => have q24 := (fun (q22 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 (Slot.t s) q10)) => q1 (@Iff.mpr _ _
                                                       (@Tropic.Op.leSub q3 _ q10) (@Tropic.Step.sign_cover q3 _ q22)) :); have q26 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q25 (Classical.byContradiction q24) :);
                                                       have q27 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q21) (Tropic.Pack.spot (Nat.pow 11 6)) q26 :); have q35 := (fun (q20 : ¬Tropic.Promo q3 true q10 (Params.loft
                                                       (cfg z))) => have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q17 q20) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 11 8))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q28 q30) :); (Tropic.Lin.finish q3
                                                       ({ base := 11, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q10) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Params.loft (cfg z))) fun h =>
                                                            Params.loft (cfg z))) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => Scale.v (Params.bigger (cfg z))) fun h => Tropic.Step.cost q3 (Scale.v (Params.bigger (cfg z))))
                                                       (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 (Slot.t s) q10) (Tropic.fork q3 7 (fun h => Slot.t s) fun h => Tropic.Op.sub q3 (Slot.t s) (Params.loft (cfg z))))) }) true q10 true
                                                       (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q3 _ 1 q10 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q31) 0 (@Tropic.checked q3 _ _ 11 rfl rfl) q33 :) :);
                                                       have q36 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q35) :); have q38 := (Tropic.Mag.weak _ _ _ q4 _ _ (@Tropic.spot_intro q3 _ 1 q10 11 rfl rfl) _ _ q17 q36
                                                       (Tropic.Step.cmp_z _ _ _ _ q37) q18 :); have q39 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q12 _ q15) _ (Tropic.Mag.plus _ _ _ _ q19 _ q38) :);
                                                       have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q40 q41 q9 _ q39 q42 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q43 q51) :)
                                                     exact Classical.byContradiction q53)⟩

lemma lamp (h : z.cfg.Live s ∨ z.cfg.Extra s) : z.Lamp s :=
  h.elim (z.lamp_live ·) (z.lamp_extra ·)

variable {z}

lemma Lamp.mono (h : z.Lamp s) (e : t ≤ s) : z.Lamp t := by
  obtain ⟨u,v⟩ := (Slot.le_def ..).mp e
  obtain ⟨a,b⟩ := HB.subset.mp u
  exact ⟨⟨v.trans h.1.1, b.trans h.1.2.1,(inv_anti₀ s.a_pos a).trans h.1.2.2⟩, v.trans h.2⟩

lemma Lamp.mu (h : z.Lamp s) : z.cfg.Strip s.mu :=
  ⟨s.mu_pos.le,(mul_le_of_le_one_right s.t_pos.le s.ell_lt.le).trans h.2⟩
