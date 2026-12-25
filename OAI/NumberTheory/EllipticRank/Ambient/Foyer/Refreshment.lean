-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Ambient.Tuning
public import OAI.NumberTheory.EllipticRank.Arrow.Home

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square NSA Growth HX ScaleSeq
open scoped Performance

set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

namespace Showpiece
variable {z : Playhouse} (b : Showpiece z) (v : View) (r : Rack)

lemma restrict_roof (x) : (b.plates v r).restrict (z.roofZone v r) x = ⊤ := by
  rw [← Obj.Sub.zone_inj, Obj.Sub.zone_top]
  let X := (b.plates v r).V x
  change z.roofZone v r ⊓ X.num ⊔ X.den = X.num
  rw [inf_eq_right.mpr (z.roof_top ..), sup_eq_left.mpr X.le]

/-- Top supplied by whole rack object from Arrow; synchronizes on every section. -/
theorem sync_roof : Sync (b.plates v r) (z.roofZone v r) where
  ht := z.ht_roof ..
  track _ := z.roof_top ..
  dim_restrict hx := by
    rw [Sheets.mass, restrict_roof, restrict_roof, Obj.Sub.dim_top, Obj.Sub.dim_top,
      (b.plates v r).dim_V_mass hx, (b.plates v r).dim_V_mass (by (set_option backward.isDefEq.respectTransparency false in
                                                                   let q2 := (plates b v r).toParams
                                                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                   let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                   let q5 := Tropic.Step.one q4
                                                                   have q6 := Tropic.spot_intro q4 ({ base := 3, env := fun h => q5 }) 0 q5 3 rfl rfl
                                                                   let q8 := Params.d q2
                                                                   have q11 := fun (q9 : ¬Tropic.Good q4 true false q5) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q9)
                                                                   let q14 := Scale.v q2.G
                                                                   have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                   have q16 := @Iff.mp _ (¬Tropic.Cmp q4 (Tropic.Step.two q4) q14 q5) (Iff.refl (¬Grow 2 (Scale.v q2.sharp) 1)) (And.left (Settings.on_sharp q2.toSettings))
                                                                   have q17 := Tropic.Step.cmp_link q4 q14 q14 q5 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q16)
                                                                   have q18 := Tropic.Mag.zero q4 ({ base := 3, env := fun h => q5 }) (Scale.v q8)
                                                                   have q19 := Tropic.checked q4 ({ base := 3, env := fun h => q5 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 3 0)))) Tropic.Pack.zero) 3 rfl rfl
                                                                   have q21 := fun (q1 : ¬Params.Width q2 1) => have q13 := (fun (q7 : Tropic.Cmp q4 (Scale.v q8) q5 q5) => have q12 := (@And.intro (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 1)
                                                                     (Scale.Mod q8 1) (Classical.byContradiction q11) q7 :); (q1 q12 :) :); have q20 := (Tropic.Mag.forceOut _ _ _ _ _ _ q6 _ _ q6 q13 q17 _ q18 q19 :);
                                                                     (Tropic.Mag.finish _ _ q20 :)
                                                                   exact Classical.byContradiction q21)), Scale.res_one,
      mul_one]
  ev _ _ := by rw [restrict_roof, restrict_roof]; exact le_top
  ev_extra _ _ _ := by rw [restrict_roof, restrict_roof]; exact le_top
  br _ _ := by rw [restrict_roof]; exact le_top

theorem rooted (air : ∃ a : Air (b.plates .mid r), AirPage a) :
    Rooted (b.plates .mid r) where
  toPages := b.pages ..
  toPlusPage := b.plus ..
  mesh := z.mesh _
  has_air := air
  top := ⟨_,b.sync_roof _ _, z.roof_top _ _⟩
  prime_small {p} hp := by (set_option backward.isDefEq.respectTransparency false in
                            have q2 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 17 rfl)
                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                            let q5 := Tropic.Step.one q4
                            have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 17) q5) (@Iff.refl _) q2
                            have q7 := Tropic.Step.cmp_link q4 (Scale.v (EjS 17)) (Ej 17) q5 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q6)
                            have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                            let q10 := Tropic.Op.inv q4 2
                            have q11 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q4 q5 2) (Tropic.Op.oneRow q4)
                            let q12 := Tropic.Op.sub q4 2 (HPrime.num p)
                            let q13 := Q 100000000
                            let q14 : (Tropic.Basis q4) := { base := 19, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => HPrime.num p) fun h => HPrime.log p)) (Tropic.fork q4 3 (fun h =>
                                                               q10) (Tropic.fork q4 4 (fun h => 1 / 2) fun h => Tropic.Op.sub q4 (1 / 2) (HPrime.log p)))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => 2) (Tropic.fork q4 7 (fun h => q12)
                              fun h => Tropic.Op.sub q4 (HPrime.num p) q13)) (Tropic.fork q4 9 (fun h => q13) (Tropic.fork q4 10 (fun h => Tropic.Step.cost q4 q13) fun h => Q 200000000))) }
                            have q15 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q14 4 (1 / 2) 19 rfl rfl) _ _ (Tropic.spot_intro q4 q14 3 q10 19 rfl rfl) _ _ q11
                            have q16 := Tropic.spot_intro q4 q14 2 (HPrime.log p) 19 rfl rfl
                            have q17 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 q14 5 _ 19 rfl rfl) _ _ q16 _ _ (Tropic.spot_intro q4 q14 4 (1 / 2) 19 rfl rfl) (Tropic.Op.subRow q4 (1 / 2) (HPrime.log p))
                            have q18 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q17)
                            have q19 := Tropic.spot_intro q4 q14 5 (Tropic.Op.sub q4 (1 / 2) (HPrime.log p)) 19 rfl rfl
                            have q20 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q4 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                            have q22 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q4 2)
                            have q24 := fun (q8 : ¬Tropic.Promo q4 true q10 (HPrime.log p)) => have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q16 q8)
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q19 q20) :);
                              (Tropic.Lin.finish q4 q14 true q10 true (Tropic.Pack.spot (Nat.pow 19 3)) (@Tropic.spot_intro q4 _ 3 q10 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                 (Nat.pow 19 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 3)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 2)))
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))))
                                 (Tropic.Lin.plus _ _ _ _ _ q18 _ q21) 0 (@Tropic.checked q4 q14 _ 19 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q22) :)
                            have q25 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q24)
                            have q28 := fun (q26 : Tropic.Good q4 false false q10) => Tropic.Op.scalePos _ _ _ _ q22 (Tropic.Step.of_zero _ _ true q26)
                            let q29 := Tropic.Step.two q4
                            have q30 := Tropic.Mag.rootMark q4 (Scale.v (plates b View.mid r).u)
                            have q31 := Tropic.Mag.weak _ _ _ _ _ _ q16 _ _ (Tropic.spot_intro q4 q14 0 q5 19 rfl rfl) (Tropic.Op.impApp _ _ (@Settings.on_p _ p) hp) (Tropic.Step.cmp_link _ q29 _ _ q25 q28) q30
                            have q32 := Tropic.spot_intro q4 q14 1 (HPrime.num p) 19 rfl rfl
                            have q34 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q14 6 2 19 rfl rfl) _ _ (Tropic.spot_intro q4 q14 0 q5 19 rfl rfl) _ _ (Tropic.Op.castRow q4 2)
                            have q35 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q14 7 q12 19 rfl rfl) _ _ q32 _ _ (Tropic.spot_intro q4 q14 6 2 19 rfl rfl) (Tropic.Op.subRow q4 2 (HPrime.num p))
                            have q36 := Tropic.Lin.rzPlus _ _ _ q35 _ (@Tropic.Lin.rzTimes q4 q14 _ (@Tropic.Lin.rzNeg q4 q14 _ (@Tropic.Lin.rscale q4 q14 q10 _ (Tropic.spot_intro q4 q14 3 q10 19 rfl rfl) q5 _
                              (Tropic.spot_intro q4 q14 0 q5 19 rfl rfl) 2 1 q22)) 2)
                            have q37 := Tropic.Lin.ofZero _ _ false (HPrime.num p) _ (Tropic.Lin.rzPlus _ _ _ q34 _ q36)
                            have q39 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q14 0 q5 19 rfl rfl)
                            have q40 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 (Scale.v (plates b View.mid r).u) q13) _ q39
                            have q41 := Tropic.spot_intro q4 q14 10 (Tropic.Step.cost q4 q13) 19 rfl rfl
                            have q42 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Scale.v (plates b View.mid r).u) q13)
                            have q43 := Tropic.Mag.marked _ _ _ _ _ q41 (Tropic.Mag.rightMark _ _ _ _ q42)
                            have q46 := fun (q44 : Tropic.Good q4 false false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q4 true true q13) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q13) (@And.left _ _ (@Q_large _))
                              (Tropic.Step.of_zero q4 q13 true q44)
                            have q47 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Scale.v (plates b View.mid r).u) q13)
                            have q48 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q4 q14 9 q13 19 rfl rfl) _ _ q41 (Tropic.Step.cost_lb q4 q13) q46 q47
                            have q50 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzPlus q4 q14 _ (@Tropic.Lin.radd q4 q14 _ _ (@Tropic.spot_intro q4 q14 8 _ 19 rfl rfl) q13 _ (Tropic.spot_intro q4 q14 9 q13 19 rfl rfl) _ _ q32
                              (@Tropic.Op.subRow q4 _ q13)) _ (@Tropic.Lin.rzPlus q4 q14 _ q34 _ q35))
                            have q53 := fun (q51 : ¬Tropic.Good q4 true false q5) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q51)
                            have q54 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q4 q14 0 q5 19 rfl rfl) (Classical.byContradiction q53)
                            have q55 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 0)) q54 2
                            have q57 := Tropic.spot_intro q4 q14 8 (Tropic.Op.sub q4 (HPrime.num p) q13) 19 rfl rfl
                            have q58 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (HPrime.num p) q13)) (Tropic.Op.leSub q4 (HPrime.num p) q13) (StageLimits.num (Playhouse.size z) _ hp)
                            have q72 := Tropic.spot_intro q4 q14 11 (Q 200000000) 19 rfl rfl
                            have q73 := @Nat.le_of_ble_eq_true (Nat.succ 100000000) 200000000 rfl
                            have q74 := @Iff.mp _ (¬Tropic.Cmp q4 q13 (Q 200000000) q5) (@Iff.refl _) (Q_gap q73)
                            have q75 := Tropic.Mag.weak _ _ _ _ _ _ q72 _ _ (Tropic.spot_intro q4 q14 0 q5 19 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q74) (@Tropic.Mag.leftMark q4 _ _ q13 q42)
                            have q76 := Tropic.checked q4 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))))) 19 rfl rfl
                            have q77 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q14 0 q5 19 rfl rfl) _ _ q72 q74 q7 _ q75 q76
                            have q87 := Tropic.Mag.twoMark q4 (Scale.v (plates b View.mid r).u)
                            have q90 := Tropic.checked q4 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                              (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))
                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))))) 19 rfl rfl
                            have q92 := fun (q1 : ¬Scale.Mod (plates b View.mid r).u (HPrime.num p)) => have q79 := (fun (q38 : Tropic.Cmp q4 q29 (HPrime.num p) q12) => have q64 := (fun (q61 : Tropic.Good q4 true false q12) =>
                              have q62 := (Tropic.Step.sign_zero _ _ q61 (@Iff.mp _ _ (@Tropic.Op.leSub q4 _ _) (@HPrime.num_two_le p)) :); (Tropic.Step.cmp_link _ _ _ _ q38 (@Tropic.Step.cmp_z q4 _ _ q5 q1) q62 :) :); have q66 := (fun
                              (q49 : ¬Tropic.Cmp q4 q29 q12 q13) => have q56 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q14 9 q13 19 rfl rfl) q49 :); have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 19 9))) q56 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q57 q58) :); have q60 := (Tropic.Lin.plus _ _ _ _ _
                              (Tropic.Lin.plus _ _ _ _ _ q50 _ q55) _ q59 :); (Tropic.Lin.finish q4 q14 true q12 false (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.spot_intro q4 q14 7 q12 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus
                              (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                              (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) q60 0 (@Tropic.checked q4 q14 _ 19 rfl rfl) q64 :) :); have q67 := (Tropic.Step.cmp_link _ _ _ _ q38
                              (@Tropic.Step.cmp_z q4 _ _ q5 q1) :); have q68 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 7 q12 19 rfl rfl) _ _ (Tropic.spot_intro q4 q14 9 q13 19 rfl rfl)
                              (Classical.byContradiction q66) q67 q47 :); have q69 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q14 _ q29 _ _ q32 q12 _ (Tropic.spot_intro q4 q14 7 q12 19 rfl rfl) q38
                              (@Tropic.Step.cmp_z q4 _ _ q5 q1) q47) _ q68 :); have q70 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q40 _ q43) _ (Tropic.Mag.plus _ _ _ _ q48 _ q69) :); have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _
                              (Tropic.spot_intro q4 q14 0 q5 19 rfl rfl) _ _ q32 q1 q7 _ q70 (@Tropic.checked q4 q14 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q71 q77) :) :);
                              have q80 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q14 7 q12 19 rfl rfl) q79 :); have q85 := (fun (q33 : ¬Tropic.Cmp q4 q29 (HPrime.num p) q10) =>
                              have q81 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q14 3 q10 19 rfl rfl) q33 :); have q82 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 3)) q81 4 :);
                              have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q80 _ q82 :); (Tropic.Lin.finish q4 q14 false (HPrime.num p) false (Tropic.Pack.spot (Nat.pow 19 1)) q32
                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 2))) (Tropic.Pack.plus
                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.times (Tropic.Pack.swap
                              (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 3)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 1)))) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 19 7))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 3)) 4))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q83) 0 (@Tropic.checked q4 q14 _ 19 rfl rfl) (@Tropic.Step.cmp_z q4 _ _ q5 q1) :) :);
                              have q86 := (Tropic.Step.cmp_z q4 (Scale.v (plates b View.mid r).u) (HPrime.num p) q5 q1 :); have q88 := (Tropic.Mag.weak _ _ _ _ _ _ q32 _ _ (Tropic.spot_intro q4 q14 3 q10 19 rfl rfl)
                              (Classical.byContradiction q85) q86 q87 :); have q89 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q14 _ q29 q10 _ (Tropic.spot_intro q4 q14 3 q10 19 rfl rfl) _ _ q16 q25 q28
                              (@Tropic.Mag.twoMark q4 _)) _ q88 :); have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q14 0 q5 19 rfl rfl) _ _ q32 q1 q7 _ (Tropic.Mag.plus _ _ _ _ q31 _ q89) q90 :);
                              (Tropic.Mag.finish _ _ q91 :)
                            exact Classical.byContradiction q92)
  mid := rfl
  sharp := rfl
  roomy := rfl
  sharper := by (set_option backward.isDefEq.respectTransparency false in
                 let q2 := (plates b View.mid r).toSettings
                 let q3 := q2.G
                 have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                 let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                 let q7 := Q 300000000
                 have q9 := fun (q4 : Tropic.Good q6 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q7) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q7 true q4)
                 let q10 := Tropic.Step.one q6
                 have q11 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q7 q10 (@And.right _ _ (@QS_cmp _)) q9
                 let q13 := Scale.v q3
                 have q14 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q13) (Tropic.fork q6 2 (fun h => Scale.v (EjS 17)) (Tropic.fork q6 3 (fun h => Ej 54) fun h =>
                   Tropic.Op.sub q6 q13 (Scale.v (EjS 17)))) }) 2 (Scale.v (EjS 17)) 7 rfl rfl
                 have q15 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q13) (Tropic.fork q6 2 (fun h => Scale.v (EjS 17)) (Tropic.fork q6 3 (fun h => Ej 54) fun h =>
                   Tropic.Op.sub q6 q13 (Scale.v (EjS 17)))) }) 4 (Tropic.Op.sub q6 q13 (Scale.v (EjS 17))) 7 rfl rfl
                 have q16 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 q13 (Scale.v (EjS 17)))) (Tropic.Op.eqSub q6 q13 (Scale.v (EjS 17))) rfl
                 have q19 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                 have q20 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.h) q13 q10) (@Iff.refl _) (And.right (And.right q19))
                 have q22 := fun (q12 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) q13 (Scale.v (EjS 17))) => have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
                   (Tropic.Lin.ofSmall _ _ false _ true _ _ q14 q12) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Lin.ofGood _ _ false q13 true _ _ q15 q16) :); have q18 := (Tropic.Lin.plus _ _ _ _ _
                   (@Tropic.Lin.ofZero q6 _ _ q13 _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 4 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 2 _ 7 rfl rfl) q13 _ (@Tropic.spot_intro q6 _ 1 q13 7 rfl rfl)
                   (@Tropic.Op.subRow q6 q13 _))) _ q17 :); (Tropic.Lin.finish q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q13) (Tropic.fork q6 2 (fun h => Scale.v (EjS 17)) (Tropic.fork q6 3 (fun h =>
                                                               Ej 54) fun h => Tropic.Op.sub q6 q13 (Scale.v (EjS 17)))) }) false q13 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q6 _ 1 q13 7 rfl rfl) (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))))) q18 0 (@Tropic.checked q6 _ _ 7 rfl rfl)
                                                               (Tropic.Step.cmp_z _ _ _ _ q20) :)
                 have q23 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q20)
                 have q24 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q13) (Tropic.fork q6 2 (fun h => Scale.v (EjS 17)) (Tropic.fork q6 3 (fun h => Ej 54) fun h =>
                   Tropic.Op.sub q6 q13 (Scale.v (EjS 17)))) }) 0 q10 7 rfl rfl
                 have q25 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Scale.v (EjS 54)) (Ej 17))
                 have q26 := Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ q24 (And.left (EjS_cmp 17)) q23 (Tropic.Mag.rightMark _ _ _ _ q25)
                 have q27 := Tropic.Mag.plus _ _ _ _ q26 _ (@Tropic.Mag.weak q6 _ _ _ q13 _ (@Tropic.spot_intro q6 _ 1 q13 7 rfl rfl) _ _ q14 (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q20) (@Tropic.Mag.twoMark q6 _))
                 have q28 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q13) (Tropic.fork q6 2 (fun h => Scale.v (EjS 17)) (Tropic.fork q6 3 (fun h => Ej 54) fun h =>
                   Tropic.Op.sub q6 q13 (Scale.v (EjS 17)))) }) 1 q13 7 rfl rfl
                 have q29 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q13) (Tropic.fork q6 2 (fun h => Scale.v (EjS 17)) (Tropic.fork q6 3 (fun h => Ej 54) fun h =>
                   Tropic.Op.sub q6 q13 (Scale.v (EjS 17)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                 have q31 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 17) 54 rfl)
                 have q32 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 17) (Ej 54) q10) (@Iff.refl _) q31
                 have q33 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 3 _ 7 rfl rfl) _ _ q24 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q32) (@Tropic.Mag.leftMark q6 _ _ _ q25)
                 have q34 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q13) (Tropic.fork q6 2 (fun h => Scale.v (EjS 17)) (Tropic.fork q6 3 (fun h => Ej 54) fun h =>
                   Tropic.Op.sub q6 q13 (Scale.v (EjS 17)))) }) 3 (Ej 54) 7 rfl rfl
                 have q35 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q13) (Tropic.fork q6 2 (fun h => Scale.v (EjS 17)) (Tropic.fork q6 3 (fun h => Ej 54) fun h =>
                   Tropic.Op.sub q6 q13 (Scale.v (EjS 17)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
                 have q36 := Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q34 q32 q11 _ q33 q35
                 have q38 := fun (q1 : ¬q3 ≤ EjS 54) => have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q28 q1 q11 _ q27 q29 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q30 q36) :)
                 exact Classical.byContradiction q38)
  large_n := by (set_option backward.isDefEq.respectTransparency false in
                 let q2 := Scale.v (EjS 54)
                 let q3 := (plates b View.mid r).toSettings
                 let q4 : (Hy ℝ) := hnatCast q3.T
                 let q5 := q4 ^ 4
                 let q6 : (Hy ℝ) := hnatCast q3.n
                 have q7 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
                 have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                 let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                 let q10 := Tropic.Step.one q9
                 have q11 := @Iff.mp _ (¬Tropic.Cmp q9 (Q 300000000) (Q 400000000) q10) (@Iff.refl _) (Q_gap q7)
                 have q12 := Tropic.Step.cmp_link q9 (Scale.v q3.h) (Q 400000000) q10 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q11)
                 have q13 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q3.sharp) q4 q10) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q3))
                 let q14 := Q 1000000000
                 let q15 := Q 700000000
                 let q16 := Tropic.Step.cost q9 q2
                 have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                 let q18 : (Tropic.Basis q9) := { base := 33, env := Tropic.fork q9 7 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q10) fun h => q14) (Tropic.fork q9 2 (fun h => q4) fun h => q5)) (Tropic.fork q9 5
                                                    (Tropic.fork q9 4 (fun h => q6) fun h => Tropic.Step.cost q9 q15) (Tropic.fork q9 6 (fun h => q15) fun h => Tropic.Op.sub q9 q4 q15))) (Tropic.fork q9 11 (Tropic.fork q9 9
                   (Tropic.fork q9 8 (fun h => q16) fun h => q2) (Tropic.fork q9 10 (fun h => Q 510000001) fun h => Tropic.Step.cost q9 (Q 510000001))) (Tropic.fork q9 13 (Tropic.fork q9 12 (fun h => Ej 54) fun h => 2) (Tropic.fork q9 14
                   (fun h => Tropic.Op.sub q9 2 q2) fun h => Tropic.Op.sub q9 q6 q14))) }
                 have q19 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q9 q18 2 q4 33 rfl rfl) _ _ (Tropic.spot_intro q9 q18 3 q5 33 rfl rfl) _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) q5) (Tropic.Step.cmp_z _ _ _ _ q13)
                 have q20 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q9 q15 q2) _ q19
                 let q24 := Tropic.Step.two q9
                 have q25 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 17) 54 rfl)
                 have q26 := @Iff.mp _ (¬Tropic.Cmp q9 (Ej 17) (Ej 54) q10) (@Iff.refl _) q25
                 have q27 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q18 0 q10 33 rfl rfl)
                 have q28 := Tropic.Mag.ofUnit _ _ (Ej 17) _ (Tropic.Mag.negUnit _ _ _ q27)
                 have q31 := fun (q29 : Tropic.Good q9 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q29)
                 have q35 := Tropic.checked q9 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0))
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12))))) 33 rfl rfl
                 have q37 := fun (q23 : Tropic.Cmp q9 q24 q16 q10) => have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q18 8 q16 33 rfl rfl) _ _ (Tropic.spot_intro q9 q18 0 q10 33 rfl rfl) q23 q31 (Tropic.Mag.twoMark q9
                   (Ej 17)) :); have q33 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q9 q18 8 q16 33 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q28 _ q32) (@Tropic.checked q9 q18 _ 33 rfl rfl) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _
                   (Tropic.spot_intro q9 q18 12 (Ej 54) 33 rfl rfl) _ _ (Tropic.spot_intro q9 q18 0 q10 33 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q26) q33 :); have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _
                   (Tropic.spot_intro q9 q18 0 q10 33 rfl rfl) _ _ (Tropic.spot_intro q9 q18 12 (Ej 54) 33 rfl rfl) q26 q12 _ q34 q35 :); (Tropic.Mag.finish _ _ q36 :)
                 have q38 := Tropic.Mag.twoMark q9 (Tropic.Mag.join q9 (Q 510000001) (Ej 54))
                 have q39 := Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q9 q18 8 q16 33 rfl rfl) _ _ (Tropic.spot_intro q9 q18 9 q2 33 rfl rfl) (Tropic.Step.cost_ub _ _ q37) q31 q38
                 have q41 := Tropic.Lin.ofZero _ _ true q10 _ (@Tropic.Lin.rzPlus q9 q18 _ (@Tropic.Lin.rscale q9 q18 _ _ (@Tropic.spot_intro q9 q18 13 _ 33 rfl rfl) q10 _ (Tropic.spot_intro q9 q18 0 q10 33 rfl rfl) 1 2
                   (@Tropic.Op.castRow q9 2)) _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 14 _ 33 rfl rfl) q2 _ (Tropic.spot_intro q9 q18 9 q2 33 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 13 _ 33 rfl rfl)
                   (@Tropic.Op.subRow q9 _ q2)))
                 have q43 := Tropic.spot_intro q9 q18 14 (Tropic.Op.sub q9 2 q2) 33 rfl rfl
                 have q44 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 2 q2)) (Tropic.Op.leSub q9 2 q2) (Scale.two_le (EjS 54))
                 have q47 := fun (q40 : ¬Tropic.Promo q9 true q10 q2) => have q42 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q18 9 q2 33 rfl rfl) q40 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 33 9))) q42 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q43 q44) :);
                   (Tropic.Lin.finish q9 q18 true q10 true (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.spot_intro q9 q18 0 q10 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                      (Nat.pow 33 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 14)) (Tropic.Pack.spot (Nat.pow 33 9)))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14)))))
                      (Tropic.Lin.plus _ _ _ _ _ q41 _ q45) 1 (@Tropic.checked q9 q18 _ 33 rfl rfl) (Tropic.Step.pos_one q9) :)
                 have q48 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q47)
                 have q49 := Tropic.Mag.rootMark q9 (Tropic.Mag.join q9 (Q 510000001) (Ej 54))
                 have q50 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q18 9 q2 33 rfl rfl) _ _ (Tropic.spot_intro q9 q18 0 q10 33 rfl rfl) (And.left (EjS_cmp 54)) (Tropic.Step.cmp_link _ q24 _ _ q48 q12)
                   (Tropic.Mag.rightMark _ _ _ _ q49)
                 have q51 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q18 _ _ (@Tropic.Mag.negUnit q9 q18 _ (@Tropic.Mag.ofOne q9 q18 _ (Tropic.spot_intro q9 q18 0 q10 33 rfl rfl)))) _ (Tropic.Mag.plus _ _ _ _ q39 _ q50)
                 have q52 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q9 q18 8 q16 33 rfl rfl) _ q51 (@Tropic.checked q9 q18 _ 33 rfl rfl)
                 have q55 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 7 _ 33 rfl rfl) q15 _ (Tropic.spot_intro q9 q18 6 q15 33 rfl rfl) q4 _
                   (Tropic.spot_intro q9 q18 2 q4 33 rfl rfl) (@Tropic.Op.subRow q9 q4 q15)))
                 have q57 := Tropic.spot_intro q9 q18 7 (Tropic.Op.sub q9 q4 q15) 33 rfl rfl
                 have q58 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q9 q4 q15) (@QN_cast _))
                 have q61 := fun (q54 : ¬Tropic.Cmp q9 q24 q15 q4) => have q56 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q18 2 q4 33 rfl rfl) q54 :); have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 33 2))) q56 (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q57 q58) :);
                   (Tropic.Lin.finish q9 q18 true q15 true (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.spot_intro q9 q18 6 q15 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                      (Nat.pow 33 7)) (Tropic.Pack.spot (Nat.pow 33 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))) (Tropic.Pack.spot (Nat.pow 33 7))))
                      (Tropic.Lin.plus _ _ _ _ _ q55 _ q59) 0 (@Tropic.checked q9 q18 _ 33 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q9 _ q15) (@And.left _ _ (@Q_large _))) :)
                 have q62 := @Nat.le_of_ble_eq_true (Nat.succ 510000001) 700000000 rfl
                 have q63 := @Iff.mp _ (¬Tropic.Cmp q9 (Q 510000001) q15 q10) (@Iff.refl _) (Q_gap q62)
                 have q64 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q18 6 q15 33 rfl rfl) _ _ (Tropic.spot_intro q9 q18 2 q4 33 rfl rfl) (Classical.byContradiction q61) (Tropic.Step.cmp_z _ _ _ _ q63) q38
                 have q65 := Tropic.checked q9 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 33 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))))) 33 rfl rfl
                 have q67 := Tropic.spot_intro q9 q18 10 (Q 510000001) 33 rfl rfl
                 have q68 := @Iff.mp _ (¬Tropic.Cmp q9 (Ej 54) (Q 510000001) q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Ej_trigger _)))
                 have q69 := @Nat.le_of_ble_eq_true (Nat.succ 510000000) 510000001 rfl
                 have q70 := @Iff.mp _ (¬Tropic.Cmp q9 (Q 510000000) (Q 510000001) q10) (@Iff.refl _) (Q_gap q69)
                 have q71 := Tropic.Mag.weak _ _ _ q24 _ _ q67 _ _ (@Tropic.spot_intro q9 q18 11 _ 33 rfl rfl) (Tropic.Step.cost_lb q9 (Q 510000001)) (Tropic.Step.cmp_z _ _ _ _ q70) q38
                 have q72 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 q18 _ _ _ (@Tropic.spot_intro q9 q18 11 _ 33 rfl rfl) (@Tropic.Mag.leftMark q9 _ _ _ q49)) _ q71
                 have q73 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q18 _ _ q27) _ q72
                 have q74 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 0 q10 33 rfl rfl) _ _ q67 q68 q12 _ q73 (@Tropic.checked q9 q18 _ 33 rfl rfl)
                 have q76 := fun (q22 : Tropic.Cmp q9 q2 q4 q10) => have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q18 2 q4 33 rfl rfl) _ _ (Tropic.spot_intro q9 q18 0 q10 33 rfl rfl) q22
                   (Tropic.Step.cmp_z _ _ _ _ q13) q52 :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 0 q10 33 rfl rfl) _ _ (Tropic.spot_intro q9 q18 6 q15 33 rfl rfl) q63 q12 _
                   (Tropic.Mag.plus _ _ _ _ q53 _ q64) q65 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q66 q74) :)
                 have q77 := @Iff.mpr _ (¬Tropic.Cmp q9 q2 q4 q10) (Iff.refl (¬Grow q2 q4 1)) q76
                 have q82 := fun (q80 : Tropic.Good q9 false false q6) => @Iff.mp (q6 > 0) (¬Tropic.Good q9 true true q6) (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) q6) (@And.left _ _ (@Settings.on_n q3)) (Tropic.Step.of_zero q9 q6 true q80)
                 have q85 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.marked q9 q18 _ q15 _ (@Tropic.spot_intro q9 q18 5 _ 33 rfl rfl) (@Tropic.Mag.leftMark q9 _ q15 q2 (@Tropic.Mag.rootMark q9 _))) 4
                 have q86 := Tropic.Mag.plus _ _ _ _ q85 _ (@Tropic.Mag.times q9 q18 _ _ (@Tropic.Mag.weak q9 q18 _ q24 q15 _ (Tropic.spot_intro q9 q18 6 q15 33 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 5 _ 33 rfl rfl)
                   (@Tropic.Step.cost_lb q9 q15) (Tropic.Step.cmp_z _ _ _ _ q63) (@Tropic.Mag.twoMark q9 _)) 4)
                 have q89 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q9 q4 q15) (@QN_cast _))
                 have q94 := fun (q92 : Tropic.Good q9 true true q4) => have q93 := (Tropic.Step.sign_zero q9 q4 (trop_hnatCast (QN 700000000)) q92 :); (Tropic.Step.cmp_z _ _ _ _ q13 q93 :)
                 have q96 := fun (q87 : ¬Tropic.Cmp q9 q24 q4 q15) => have q88 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q18 6 q15 33 rfl rfl) q87 :); have q90 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 33 6))) q88 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q57 q89) :); have q91 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q18 _ q4 _
                   (@Tropic.Lin.radd q9 q18 _ _ q57 q15 _ (Tropic.spot_intro q9 q18 6 q15 33 rfl rfl) q4 _ (Tropic.spot_intro q9 q18 2 q4 33 rfl rfl) (@Tropic.Op.subRow q9 q4 q15))) _ q90 :);
                   (Tropic.Lin.finish q9 q18 true q4 true (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.spot_intro q9 q18 2 q4 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.spot
                      (Nat.pow 33 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))))) q91 0
                      (@Tropic.checked q9 q18 _ 33 rfl rfl) q94 :)
                 have q97 := Tropic.Mag.twoMark q9 (Tropic.Mag.join q9 q15 q2)
                 have q98 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q18 2 q4 33 rfl rfl) _ _ (Tropic.spot_intro q9 q18 6 q15 33 rfl rfl) (Classical.byContradiction q96) (Tropic.Step.cmp_z _ _ _ _ q13) q97
                 have q100 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 15 _ 33 rfl rfl) q14 _ (Tropic.spot_intro q9 q18 1 q14 33 rfl rfl) q6 _
                   (Tropic.spot_intro q9 q18 4 q6 33 rfl rfl) (@Tropic.Op.subRow q9 q6 q14)))
                 have q102 := @Iff.mp _ (Tropic.Good q9 false false (Tropic.Op.sub q9 q6 q14)) (Tropic.Op.eqSub q9 q6 q14) (@And.left _ _ (@And.right _ _ (@Soundstage.facts _)))
                 have q103 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q9 q18 15 _ 33 rfl rfl) (Tropic.Step.of_zero _ _ false q102)
                 have q106 := fun (q99 : ¬Tropic.Cmp q9 q24 q14 q6) => have q101 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q18 4 q6 33 rfl rfl) q99 :); have q104 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 33 4))) q101 (Tropic.Pack.spot (Nat.pow 33 15)) q103 :); (Tropic.Lin.finish q9 q18 true q14 true (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.spot_intro q9 q18 1 q14 33 rfl rfl) (Tropic.Pack.plus
                                                                                                          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15)) (Tropic.Pack.spot (Nat.pow 33 1)))
                                                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4)))
                                                                                                          (Tropic.Pack.spot (Nat.pow 33 15)))) (Tropic.Lin.plus _ _ _ _ _ q100 _ q104) 0 (@Tropic.checked q9 q18 _ 33 rfl rfl) (@Iff.mp _ _
                   (@Tropic.Op.ltNot q9 _ q14) (@And.left _ _ (@Q_large _))) :)
                 have q107 := @Nat.le_of_ble_eq_true (Nat.succ 700000000) 1000000000 rfl
                 have q108 := @Iff.mp _ (¬Tropic.Cmp q9 q15 q14 q10) (@Iff.refl _) (Q_gap q107)
                 have q109 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q18 1 q14 33 rfl rfl) _ _ (Tropic.spot_intro q9 q18 4 q6 33 rfl rfl) (Classical.byContradiction q106) (Tropic.Step.cmp_z _ _ _ _ q108) q97
                 have q110 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q98 4) _ q109
                 have q112 := Tropic.checked q9 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 33 0)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 2)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3))
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))) 4) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 33 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))) 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) 4)
                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1)))))))) 33 rfl rfl
                 have q114 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q18 _ _ q27) _ (@Tropic.Mag.marked q9 q18 _ q15 _ (@Tropic.spot_intro q9 q18 5 _ 33 rfl rfl) (@Tropic.Mag.leftMark q9 _ q15 q2 (@Tropic.Mag.rootMark q9 _)))
                 have q115 := Tropic.Mag.plus _ _ _ _ q114 _ (@Tropic.Mag.plus q9 q18 _ _ (@Tropic.Mag.weak q9 q18 _ q24 q15 _ (Tropic.spot_intro q9 q18 6 q15 33 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 5 _ 33 rfl rfl)
                   (@Tropic.Step.cost_lb q9 q15) (Tropic.Step.cmp_z _ _ _ _ q63) q97) _ q98)
                 have q116 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 0 q10 33 rfl rfl) _ _ (Tropic.spot_intro q9 q18 2 q4 33 rfl rfl) q76 q12 _ q115 (@Tropic.checked q9 q18 _ 33 rfl rfl)
                 have q118 := fun (q1 : ¬(Much q2 1 q4 ∧ Much q2 q5 q6)) => have q79 := (fun (q21 : ¬Tropic.Cmp q9 q2 q6 q5) => have q78 := (@And.intro (Much q2 1 q4) (Much q2 q5 q6) q77 (@Iff.mpr _ _ (@Iff.refl _) q21) :); (q1 q78 :) :);
                   have q83 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q18 4 q6 33 rfl rfl) _ _ (Tropic.spot_intro q9 q18 3 q5 33 rfl rfl) (Classical.byContradiction q79) q82 (@Tropic.Mag.rightMark q9 _ q15 q2
                   (@Tropic.Mag.rootMark q9 _)) :); have q84 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ _ _ (@Tropic.Mag.ofOne q9 _ _ (@Tropic.spot_intro q9 _ 0 q10 33 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q20 _ q83) :);
                   have q111 := (Tropic.Mag.plus _ _ _ _ q84 _ (Tropic.Mag.plus _ _ _ _ q86 _ q110) :); have q113 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 0 q10 33 rfl rfl) _ _
                   (Tropic.spot_intro q9 q18 1 q14 33 rfl rfl) q108 q12 _ q111 q112 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q113 q116) :)
                 exact Classical.byContradiction q118)
  lanes := by
    -- As in Desk.Roost.log_volume
    have hl : hlog (hcard (b.plates .mid r).L) ≤ Slack 640000000 := by
      rw [← hlog_Cloud]
      have p : (0 : ℝˢ) < hcard (b.plates .mid r).L := by (set_option backward.isDefEq.respectTransparency false in
                                                           let q2 : (Hy ℝ) := hnatCast (hcard (plates b View.mid r).L)
                                                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                           let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                           have q7 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 (Tropic.Step.one q5) q2) (Tropic.fork q5 1 (fun h => q2) fun h =>
                                                             Tropic.Step.one q5) }) 1 q2 7 rfl rfl
                                                           have q9 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 (Tropic.Step.one q5) q2) (Tropic.fork q5 1 (fun h => q2) fun h =>
                                                             Tropic.Step.one q5) }) 0 (Tropic.Op.sub q5 (Tropic.Step.one q5) q2) 7 rfl rfl
                                                           have q10 := @Iff.mp (1 ≤ q2) (Tropic.Good q5 true true (Tropic.Op.sub q5 (Tropic.Step.one q5) q2)) (Tropic.Op.leSub q5 (Tropic.Step.one q5) q2) (@Settings.lge _)
                                                           have q11 := Tropic.Lin.ofGood _ _ _ (Tropic.Step.one q5) _ _ _ q9 q10
                                                           have q13 := Tropic.Lin.ofZero _ _ true (Tropic.Step.one q5) _ (@Tropic.Lin.radd q5 _ _ _ q9 q2 _ q7 _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) (@Tropic.Op.subRow q5 _ q2))
                                                           have q15 := fun (q1 : ¬0 < q2) => have q6 := (fun (q3 : ¬Tropic.Good q5 true true q2) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q5 _ q2) q3) :); have q8 := (Tropic.Lin.ofGood _ _ _
                                                             (Tropic.Step.one q5) _ _ _ q7 (Classical.byContradiction q6) :); have q12 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q8 (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 7 0))) q11 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q13 _ q12) 0
                                                                                                          (@Tropic.checked q5 _ _ 7 rfl rfl) (Tropic.Step.pos_one q5) :)
                                                           exact Classical.byContradiction q15)
      have h : (hcard (b.plates .mid r).L : ℝˢ) ≤ Cloud 640000000 := z.size.lanes
      (suffices q0 : ∀ (capture : Type), ∀ (x10 : ℝ), (Nat.cast (Nat.card capture) ≤ x10) → (@LT.lt ℝ _ 0 (Nat.cast (Nat.card capture))) → Real.log (Nat.cast (Nat.card capture)) ≤ Real.log x10 from (by
          set_option backward.isDefEq.respectTransparency false in
          let q6 := fixed ℝ
          let q7 := Cloud 640000000
          let q8 := (plates b View.mid r).L
          let q9 := hcard q8
          let q14 : (Hy ℝ) := hnatCast q9
          have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 (Playhouse.sound z).L q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ q2
            (@Transfer.Prog.models_empty q1) q3 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q8) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => Nat.card (q2 i))
            (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q9) _ q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q14 _ (fun i => Nat.cast
            (Nat.card (q2 i))) (@Transfer.Prog.models_empty q1) q13 :); have q43 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 q7 q4) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q7 _ q4 q15 q5 :);
            have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q16 :); have q42 := (fun (q18 : Reidx q1) (q19 : ∀ (i : ShelfModel.Sample), Nat.cast (Nat.card (q2 (q18.run i))) ≤ q4 (q18.run i)) =>
            have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q18.stage) (@Transfer.tr_std q18.stage ℝ 0) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _
            (fun i => Nat.card (q2 (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (hcard._proof_1 q8) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q8 _ _
            (@Transfer.Prog.models_empty q18.stage) (@Rep.reidx q1 _ _ _ q2 q3 q18))) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q9) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
            ℝ) q6 _ q14 _ (fun i => Nat.cast (Nat.card (q2 (q18.run i)))) q20 q22 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q23 :); have q41 := (fun (q25 : Reidx q18.stage)
            (q26 : ∀ (i : ShelfModel.Sample), @LT.lt ℝ _ 0 (Nat.cast (Nat.card (q2 (q18.run (q25.run i)))))) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i => q2 (q18.run (q25.run i)))
            (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q3 q18) q25) :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q8) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _
            (fun i => Nat.card (q2 (q18.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) q28 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q9) _ q29 :);
            have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q14 _ (fun i => Nat.cast (Nat.card (q2 (q18.run (q25.run i))))) (@Transfer.Prog.models_empty q25.stage) q30 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _
            (hlog._proof_1 q14) _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (hlog q14) _ (fun i => Real.log (Nat.cast (Nat.card (q2 (q18.run (q25.run i)))))) (@Transfer.Prog.models_empty q25.stage) q32 :);
            have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q7 _ (fun i => q4 (q18.run (q25.run i))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q5 q18) q25) :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _
            (hlog._proof_1 q7) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (hlog q7) _ (fun i => Real.log (q4 (q18.run (q25.run i)))) q33 q35 :); have q37 := (Transfer.Prog.tr_readProp _ (fun ρ =>
            ρ.1.2 ≤ ρ.2) _ _ q36 :); have q39 := (fun (q38 : ShelfModel.Sample) => q0 _ _ (q19 (q25.run q38)) (q26 q38) :); (Transfer.doneBase q25.stage _ (Transfer.finish _ _ q37 q39) :) :);
            (Transfer.dischargeProof _ _ _ p _ q24 q41 :) :); (Transfer.dischargeProof _ _ _ h _ q17 q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q43 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q45 :)
          exact Transfer.doneClose _ _ q47); clear p h; intro capture capture h p); exact Real.log_le_log p h
    have p : (1 : ℝˢ) ≤ hcard (b.plates .mid r).L := by (set_option backward.isDefEq.respectTransparency false in
                                                         have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                         have q3 := Tropic.Op.leSub ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 })
                                                           (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) (hnatCast (hcard (plates b View.mid r).L))
                                                         have q4 := @Iff.mp (@LE.le (Hy ℝ) _ 1 (hnatCast (hcard (plates b View.mid r).L)))
                                                           (Tropic.Good { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } true true
                                                           (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 })
                                                           (hnatCast (hcard (plates b View.mid r).L)))) q3 (@Settings.lge _)
                                                         have q5 := @Iff.mpr (@LE.le (NSA.Obj.El (fixed ℝ)) _ 1 (hnatCast (hcard (plates b View.mid r).L)))
                                                           (Tropic.Good { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } true true
                                                           (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 })
                                                           (hnatCast (hcard (plates b View.mid r).L)))) q3 q4
                                                         have q6 := fun (q1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ 1 (hnatCast (hcard (plates b View.mid r).L)))) => q1 q5
                                                         exact Classical.byContradiction q6)
    have nn : 0 ≤ hlog (hcard (b.plates .mid r).L) := by
      (suffices q0 : ∀ (capture : Type), (@LE.le ℝ _ 1 (Nat.cast (Nat.card capture))) → 0 ≤ Real.log (Nat.cast (Nat.card capture)) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q5 := (plates b View.mid r).L
          let q6 := hcard q5
          let q11 : (Hy ℝ) := hnatCast q6
          have q28 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 1) :); have q26 := (fun
            (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 (Playhouse.sound z).L q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
            have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q5) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _ (fun i => Nat.card (q2 i)) (@Transfer.Prog.models_empty q1) q8 :);
            have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q6) _ q9 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q11 _ (fun i => Nat.cast (Nat.card (q2 i))) q4 q10 :);
            have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q12 :); have q25 := (fun (q14 : Reidx q1) (q15 : ∀ (i : ShelfModel.Sample), @LE.le ℝ _ 1 (Nat.cast (Nat.card (q2 (q14.run i))))) =>
            have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q14.stage) (@Transfer.tr_std q14.stage ℝ 0) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
            (fixed ℕ) _ q6 _ (fun i => Nat.card (q2 (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (hcard._proof_1 q5) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q5 _ _
            (@Transfer.Prog.models_empty q14.stage) (@Rep.reidx q1 _ _ _ q2 q3 q14))) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q6) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
            ℝ) (fixed ℝ) _ q11 _ (fun i => Nat.cast (Nat.card (q2 (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) q18 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q11) _ q19 :);
            have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog q11) _ (fun i => Real.log (Nat.cast (Nat.card (q2 (q14.run i))))) q16 q20 :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q21 :);
            have q24 := (Transfer.finish _ _ q22 (fun (q23 : ShelfModel.Sample) => q0 _ (q15 q23)) :); (Transfer.doneBase q14.stage _ q24 :) :); (Transfer.dischargeProof _ _ _ p _ q13 q25 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q26 :)
          exact Transfer.doneClose _ _ q28); clear p; intro capture p); exact Real.log_nonneg p
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Scale.v (EjS 54)
     let q3 := (plates b View.mid r).toSettings
     let q4 := hlog (hnatCast (hcard q3.L))
     let q5 : (Hy ℝ) := hnatCast q3.n
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q8 := Ej 54
     let q9 := Q 510000001
     let q10 := Tropic.Step.one q7
     have q11 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q9 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Ej_trigger _)))
     have q12 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
     have q13 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 300000000) (Q 400000000) q10) (@Iff.refl _) (Q_gap q12)
     have q14 := Tropic.Step.cmp_link q7 (Scale.v q3.h) (Q 400000000) q10 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q13)
     let q15 := Tropic.Step.cost q7 q2
     let q16 := Q 700000000
     let q17 : (Hy ℝ) := hnatCast q3.T
     let q18 := Slack 640000000
     let q19 := Slack 0
     let q20 := Tropic.Op.sub q7 q18 q19
     let q21 := Q 510000000
     have q22 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q23 : (Tropic.Basis q7) := { base := 35, env := Tropic.fork q7 12 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q15) (Tropic.fork q7 1 (fun h => q10) fun h => q2)) (Tropic.fork q7 3 (fun h => q9) (Tropic.fork q7 4
                                        (fun h => Tropic.Step.cost q7 q9) fun h => q16))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => q5) (Tropic.fork q7 7 (fun h => q4) fun h => q17)) (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h =>
                                        q17 ^ 4) fun h => Tropic.Step.cost q7 q18) (Tropic.fork q7 11 (fun h => q18) fun h => q19)))) (Tropic.fork q7 19 (Tropic.fork q7 15 (Tropic.fork q7 13 (fun h => Tropic.Step.cost q7 q8)
       (Tropic.fork q7 14 (fun h => q8) fun h => q20)) (Tropic.fork q7 17 (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 (Ej 17)) fun h => Ej 17) (Tropic.fork q7 18 (fun h => q21) fun h => Tropic.Op.sub q7 q19 q21))) (Tropic.fork q7 22
       (Tropic.fork q7 20 (fun h => Tropic.Op.sub q7 (Ej 0) q21) (Tropic.fork q7 21 (fun h => Ej 0) fun h => Tropic.Op.sub q7 (Ej 0) (Ej 17))) (Tropic.fork q7 24 (Tropic.fork q7 23 (fun h => Tropic.Op.sub q7 q17 q16) fun h =>
       Tropic.Op.sub q7 q4 q18) (Tropic.fork q7 25 (fun h => 2) fun h => Tropic.Op.sub q7 2 q2)))) }
     have q24 := Tropic.spot_intro q7 q23 4 (Tropic.Step.cost q7 q9) 35 rfl rfl
     let q25 := Tropic.Mag.join q7 (Tropic.Mag.join q7 q8 q9) q18
     have q26 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q25)
     have q27 := Tropic.Mag.marked _ _ _ _ _ q24 (Tropic.Mag.rightMark _ _ _ _ q26)
     have q28 := @Nat.le_of_ble_eq_true (Nat.succ 510000000) 510000001 rfl
     have q29 := @Iff.mp _ (¬Tropic.Cmp q7 q21 q9 q10) (@Iff.refl _) (Q_gap q28)
     let q30 := Tropic.Step.two q7
     have q31 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q7 q23 3 q9 35 rfl rfl) _ _ q24 (Tropic.Step.cost_lb q7 q9) (Tropic.Step.cmp_z _ _ _ _ q29) (Tropic.Mag.twoMark q7 q25)
     have q32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 1 q10 35 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q27 _ q31)
     have q33 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 1 _ 35 rfl rfl) _ _ (@Tropic.spot_intro _ _ 3 _ 35 rfl rfl) q11 q14 _ q32 (@Tropic.checked q7 q23 _ 35 rfl rfl)
     have q34 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q23 1 q10 35 rfl rfl)
     have q35 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q25 _ q34) 4
     have q38 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q3.sharp) q5 (q17 ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
     have q39 := Tropic.Mag.ofUnit _ _ q25 _ (Tropic.Mag.negUnit _ _ _ q34)
     have q41 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q23 13 _ 35 rfl rfl) (@Tropic.Mag.rightMark q7 _ q18 q8 (@Tropic.Mag.leftMark q7 _ _ q9 (@Tropic.Mag.rootMark q7 _)))
     have q42 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q23 _ _ q34) _ q41
     have q43 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 17) 54 rfl)
     have q44 := @Iff.mp _ (¬Tropic.Cmp q7 (Ej 17) q8 q10) (@Iff.refl _) q43
     have q45 := Tropic.spot_intro q7 q23 13 (Tropic.Step.cost q7 q8) 35 rfl rfl
     let q46 := Tropic.Mag.join q7 (Tropic.Mag.join q7 q18 q8) q9
     have q47 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q7 q23 14 q8 35 rfl rfl) _ _ q45 (Tropic.Step.cost_lb q7 q8) (Tropic.Step.cmp_z _ _ _ _ q44) (Tropic.Mag.twoMark q7 q46)
     have q49 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q23 16 _ 35 rfl rfl) (Tropic.Mag.rootMark q7 (Ej 17))
     have q50 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 17 rfl)
     have q51 := @Iff.mp _ (¬Tropic.Cmp q7 (Ej 0) (Ej 17) q10) (@Iff.refl _) q50
     have q52 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q7 q23 17 (Ej 17) 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q23 16 _ 35 rfl rfl) (Tropic.Step.cost_lb q7 (Ej 17)) (Tropic.Step.cmp_z _ _ _ _ q51) (Tropic.Mag.twoMark q7 (Ej 17))
     have q53 := Tropic.Mag.ofUnit _ _ (Ej 17) _ q34
     have q54 := Tropic.Mag.plus _ _ _ _ q49 _ q52
     have q57 := And.right (And.right (And.right (Slack_growth 0)))
     have q58 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 q19 q21)) (Tropic.Op.eqSub q7 q19 q21) q57
     have q59 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro q7 q23 19 _ 35 rfl rfl) (Tropic.Step.of_zero _ _ true q58)
     have q63 := fun (q55 : ¬Tropic.Cmp q7 q30 q19 q21) => have q56 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q23 18 q21 35 rfl rfl) q55 :); have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 35 18))) q56 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))) q59 :); have q61 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q23 _ q19 _ (@Tropic.Lin.radd q7 q23 _ _
       (@Tropic.spot_intro q7 q23 19 _ 35 rfl rfl) q21 _ (Tropic.spot_intro q7 q23 18 q21 35 rfl rfl) q19 _ (Tropic.spot_intro q7 q23 12 q19 35 rfl rfl) (@Tropic.Op.subRow q7 q19 q21))) _ q60 :);
       (Tropic.Lin.finish q7 q23 true q19 true (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.spot_intro q7 q23 12 q19 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot
          (Nat.pow 35 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))))) q61 0
          (@Tropic.checked q7 q23 _ 35 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 _ q19) (@And.left _ _ (Slack_growth 0))) :)
     have q64 := @Nat.le_of_ble_eq_true (Nat.succ 0) 640000000 rfl
     have q65 := @Iff.mp _ (¬Tropic.Cmp q7 q18 q19 q10) (@Iff.refl _) (Slack_gap q64)
     have q66 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 12 q19 35 rfl rfl) _ _ (Tropic.spot_intro q7 q23 18 q21 35 rfl rfl) (Classical.byContradiction q63) (Tropic.Step.cmp_z _ _ _ _ q65) (Tropic.Mag.twoMark q7 (Ej 17))
     have q68 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q23 _ (@Tropic.Lin.radd q7 q23 _ _ (@Tropic.spot_intro q7 q23 20 _ 35 rfl rfl) q21 _ (Tropic.spot_intro q7 q23 18 q21 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q23 21 _ 35 rfl rfl)
       (@Tropic.Op.subRow q7 _ q21))) _ (@Tropic.Lin.radd q7 q23 _ _ (@Tropic.spot_intro q7 q23 22 _ 35 rfl rfl) _ _ (Tropic.spot_intro q7 q23 17 (Ej 17) 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q23 21 _ 35 rfl rfl)
       (@Tropic.Op.subRow q7 _ _))
     have q69 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 (Ej 0) q21)) (Tropic.Op.eqSub q7 (Ej 0) q21) (And.left (And.right (Ej_trigger 17)))
     have q70 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (@Tropic.spot_intro q7 q23 20 _ 35 rfl rfl) (Tropic.Step.of_zero _ _ false q69)
     have q71 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q68) (Tropic.Pack.spot (Nat.pow 35 20)) q70
     have q73 := Tropic.spot_intro q7 q23 22 (Tropic.Op.sub q7 (Ej 0) (Ej 17)) 35 rfl rfl
     have q74 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (Ej 0) (Ej 17))) (Tropic.Op.leSub q7 (Ej 0) (Ej 17)) (@And.left _ _ (Ej_trigger 17))
     have q77 := fun (q67 : ¬Tropic.Promo q7 true q21 (Ej 17)) => have q72 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q23 17 (Ej 17) 35 rfl rfl) q67 :); have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 35 17))) q72 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 22))) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q73 q74) :);
       (Tropic.Lin.finish q7 q23 true q21 true (Tropic.Pack.spot (Nat.pow 35 18)) (Tropic.spot_intro q7 q23 18 q21 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 35 20)) (Tropic.Pack.spot (Nat.pow 35 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 22)) (Tropic.Pack.spot
          (Nat.pow 35 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 21))))) (Tropic.Pack.spot (Nat.pow 35 20))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 35 22))))) (Tropic.Lin.plus _ _ _ _ _ q71 _ q75) 0 (@Tropic.checked q7 q23 _ 35 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 _ q21) (@And.left _ _ (@Q_large _))) :)
     have q78 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q77)
     have q79 := @Nat.le_of_ble_eq_true (Nat.succ 509999999) 510000000 rfl
     have q80 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 509999999) q21 q10) (@Iff.refl _) (Q_gap q79)
     have q81 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q7 q23 18 q21 35 rfl rfl) _ _ (Tropic.spot_intro q7 q23 17 (Ej 17) 35 rfl rfl) q78 (Tropic.Step.cmp_z _ _ _ _ q80) (Tropic.Mag.twoMark q7 (Ej 17))
     have q86 := fun (q84 : ¬Tropic.Good q7 true false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q7 true true q18) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q18) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.sign_cover _ _ q84)
     have q87 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q7 q23 11 q18 35 rfl rfl) (Classical.byContradiction q86)
     have q92 := And.left (And.right (And.right (Slack_growth 640000000)))
     have q93 := @Iff.mp _ (Tropic.Good q7 true true q20) (Tropic.Op.leSub q7 q18 q19) q92
     have q103 := fun (q48 : Tropic.Cmp q7 q30 q8 q20) => have q82 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 14 q8 35 rfl rfl) _ _ (Tropic.spot_intro q7 q23 15 q20 35 rfl rfl) q48 (Tropic.Step.cmp_z _ _ _ _ q44)
       (Tropic.Mag.twoMark q7 (Ej 17)) :); have q95 := (fun (q91 : Tropic.Good q7 true false q20) => Tropic.Step.cmp_link _ _ _ _ q48 (Tropic.Step.cmp_z _ _ _ _ q44) (Tropic.Step.sign_zero _ _ q91 q93) :); have q97 := (fun
       (q83 : ¬Tropic.Cmp q7 q30 q20 q19) => have q88 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q23 12 q19 35 rfl rfl) q83 :); have q89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 11)) q87
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))) q88 :); have q90 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q23 _ q20 _ (@Tropic.Lin.radd q7 q23 q20 _ (Tropic.spot_intro q7 q23 15 q20 35 rfl rfl) q19 _
       (Tropic.spot_intro q7 q23 12 q19 35 rfl rfl) q18 _ (@Tropic.spot_intro q7 q23 11 q18 35 rfl rfl) (@Tropic.Op.subRow q7 q18 q19))) _ q89 :); (Tropic.Lin.finish q7 q23 true q20 false (Tropic.Pack.spot (Nat.pow 35 15))
       (Tropic.spot_intro q7 q23 15 q20 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))))) q90 0 (@Tropic.checked q7 q23 _ 35 rfl rfl) q95 :) :); have q98 := (Tropic.Step.cmp_link _ _ _ _ q48
       (Tropic.Step.cmp_z _ _ _ _ q44) :); have q99 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 15 q20 35 rfl rfl) _ _ (Tropic.spot_intro q7 q23 12 q19 35 rfl rfl) (Classical.byContradiction q97) q98 (Tropic.Mag.twoMark q7
       (Ej 17)) :); have q100 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q66 _ q81) _ (Tropic.Mag.plus _ _ _ _ q82 _ q99) :); have q101 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q53 _ q54) _ q100 :);
       have q102 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 1 q10 35 rfl rfl) _ _ (Tropic.spot_intro q7 q23 14 q8 35 rfl rfl) q44 q14 _ q101 (@Tropic.checked q7 q23 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q102 :)
     have q105 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzNeg q7 q23 _ (@Tropic.Lin.radd q7 q23 q20 _ (Tropic.spot_intro q7 q23 15 q20 35 rfl rfl) q19 _ (Tropic.spot_intro q7 q23 12 q19 35 rfl rfl) q18 _
       (Tropic.spot_intro q7 q23 11 q18 35 rfl rfl) (@Tropic.Op.subRow q7 q18 q19)))
     have q107 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q23 10 _ 35 rfl rfl) (Tropic.Mag.rootMark q7 q18)
     have q108 := Tropic.Mag.ofUnit _ _ q18 _ q34
     have q111 := fun (q109 : Tropic.Good q7 false false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q7 true true q18) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q18) (@And.left _ _ (Slack_growth 640000000))
       (Tropic.Step.of_zero q7 q18 true q109)
     have q112 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q7 q23 11 q18 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q23 10 _ 35 rfl rfl) (Tropic.Step.cost_lb q7 q18) q111 (Tropic.Mag.twoMark q7 q18)
     have q116 := fun (q106 : Tropic.Cmp q7 q30 q19 q18) => have q113 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 12 q19 35 rfl rfl) _ _ (Tropic.spot_intro q7 q23 11 q18 35 rfl rfl) q106 (Tropic.Step.cmp_z _ _ _ _ q65)
       (Tropic.Mag.twoMark q7 q18) :); have q114 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q108 _ q107) _ (Tropic.Mag.plus _ _ _ _ q112 _ q113) :); have q115 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q7 q23 1 q10 35 rfl rfl) _ _ (Tropic.spot_intro q7 q23 12 q19 35 rfl rfl) q65 q14 _ q114 (@Tropic.checked q7 q23 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q115 :)
     have q117 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q23 11 q18 35 rfl rfl) q116
     have q121 := fun (q104 : ¬Tropic.Cmp q7 q30 q19 q20) => have q118 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q7 q23 15 q20 35 rfl rfl) q104 :); have q119 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 35 11))) q117 (Tropic.Pack.spot (Nat.pow 35 15)) q118 :); (Tropic.Lin.finish q7 q23 true q19 true (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.spot_intro q7 q23 12 q19 35 rfl rfl) (Tropic.Pack.plus
                                                                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap
                                                                                               (Tropic.Pack.spot (Nat.pow 35 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.spot
                                                                                               (Nat.pow 35 15)))) (Tropic.Lin.plus _ _ _ _ _ q105 _ q119) 0 (@Tropic.checked q7 q23 _ 35 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 _ q19)
       (@And.left _ _ (Slack_growth 0))) :)
     have q122 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q121) (Tropic.Step.cmp_z _ _ _ _ q65)
     have q123 := Tropic.Mag.strong _ _ q46 _ _ _ (Tropic.spot_intro q7 q23 15 q20 35 rfl rfl) _ _ (Tropic.spot_intro q7 q23 14 q8 35 rfl rfl) q103 q122
     have q124 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 12 q19 35 rfl rfl) _ _ (Tropic.spot_intro q7 q23 15 q20 35 rfl rfl) (Classical.byContradiction q121) (Tropic.Step.cmp_z _ _ _ _ q65) (Tropic.Mag.twoMark q7 q46)
     have q125 := Tropic.Mag.plus _ _ _ _ q47 _ (Tropic.Mag.plus _ _ _ _ q123 _ q124)
     have q126 := Tropic.checked q7 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14)))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12)))))))) 35 rfl rfl
     have q127 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 1 q10 35 rfl rfl) _ _ (Tropic.spot_intro q7 q23 12 q19 35 rfl rfl) q65 q14 _ (Tropic.Mag.plus _ _ _ _ q42 _ q125) q126
     have q128 := Tropic.Mag.marked _ _ _ _ _ q24 (@Tropic.Mag.rightMark q7 q46 _ q9 (@Tropic.Mag.rootMark q7 q46))
     have q129 := Tropic.Mag.plus _ _ _ _ q128 _ (@Tropic.Mag.weak q7 q23 q46 q30 q9 _ (Tropic.spot_intro q7 q23 3 q9 35 rfl rfl) _ _ q24 (Tropic.Step.cost_lb q7 q9) (Tropic.Step.cmp_z _ _ _ _ q29) (Tropic.Mag.twoMark q7 q46))
     have q130 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q46 _ q34) _ q129
     have q131 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 1 q10 35 rfl rfl) _ _ (Tropic.spot_intro q7 q23 3 q9 35 rfl rfl) q11 q14 _ q130 (@Tropic.checked q7 q23 _ 35 rfl rfl)
     have q132 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q46 _ q34) 4
     have q133 := Tropic.Mag.ofUnit _ _ q46 _ (Tropic.Mag.negUnit _ _ _ q34)
     have q136 := fun (q134 : Tropic.Good q7 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q134)
     have q140 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q3.sharp) q17 q10) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q3))
     have q141 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q7 q23 8 q17 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q23 9 _ 35 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q140)
     have q142 := Tropic.Mag.ofUnit _ _ q46 _ (Tropic.Mag.negUnit _ _ _ q141)
     have q145 := fun (q143 : (Tropic.Good q7 false false (q17 ^ 4) :)) => Tropic.Step.cmp_z _ _ _ _ q140 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q17 _ 3 rfl) q143)
     have q146 := Tropic.Mag.strong _ _ q46 _ _ _ (@Tropic.spot_intro q7 q23 9 _ 35 rfl rfl) _ _ (Tropic.spot_intro q7 q23 6 q5 35 rfl rfl) q38 q145
     have q148 := @Nat.le_of_ble_eq_true (Nat.succ 510000001) 700000000 rfl
     have q149 := @Iff.mp _ (¬Tropic.Cmp q7 q9 q16 q10) (@Iff.refl _) (Q_gap q148)
     have q150 := Tropic.Mag.strong _ _ q46 _ _ _ (Tropic.spot_intro q7 q23 1 q10 35 rfl rfl) _ _ (Tropic.spot_intro q7 q23 5 q16 35 rfl rfl) q149 q14
     have q151 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q7 q46 _ q9 (@Tropic.Mag.rootMark q7 q46))
     have q152 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q23 10 _ 35 rfl rfl) q151
     have q153 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q150 3) _ q152
     have q155 := Tropic.Lin.ofZero _ _ true q16 _ (@Tropic.Lin.rzNeg q7 q23 _ (@Tropic.Lin.radd q7 q23 _ _ (@Tropic.spot_intro q7 q23 23 _ 35 rfl rfl) q16 _ (Tropic.spot_intro q7 q23 5 q16 35 rfl rfl) q17 _
       (Tropic.spot_intro q7 q23 8 q17 35 rfl rfl) (@Tropic.Op.subRow q7 q17 q16)))
     have q157 := Tropic.spot_intro q7 q23 23 (Tropic.Op.sub q7 q17 q16) 35 rfl rfl
     have q158 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q17 q16) (@QN_cast _))
     have q161 := fun (q154 : ¬Tropic.Cmp q7 q30 q16 q17) => have q156 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q23 8 q17 35 rfl rfl) q154 :); have q159 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 35 8))) q156 (Tropic.Pack.spot (Nat.pow 35 23)) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q157 q158) :);
       (Tropic.Lin.finish q7 q23 true q16 true (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.spot_intro q7 q23 5 q16 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 23))
          (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.spot (Nat.pow 35 23))))
          (Tropic.Lin.plus _ _ _ _ _ q155 _ q159) 0 (@Tropic.checked q7 q23 _ 35 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 _ q16) (@And.left _ _ (@Q_large _))) :)
     have q162 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 5 q16 35 rfl rfl) _ _ (Tropic.spot_intro q7 q23 8 q17 35 rfl rfl) (Classical.byContradiction q161) (Tropic.Step.cmp_z _ _ _ _ q149) (Tropic.Mag.twoMark q7 q46)
     have q165 := Tropic.spot_intro q7 q23 24 (Tropic.Op.sub q7 q4 q18) 35 rfl rfl
     have q166 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q4 q18)) (Tropic.Op.leSub q7 q4 q18) hl
     have q179 := Tropic.checked q7 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 35 1)) 4) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 35 8)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9)))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) 3) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10)))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 35 5)))) 4) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))))))))) 35 rfl rfl
     have q185 := Tropic.Lin.ofZero _ _ true q10 _ (@Tropic.Lin.rzPlus q7 q23 _ (@Tropic.Lin.rscale q7 q23 _ _ (@Tropic.spot_intro q7 q23 25 _ 35 rfl rfl) q10 _ (Tropic.spot_intro q7 q23 1 q10 35 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2)) _
       (@Tropic.Lin.radd q7 q23 _ _ (@Tropic.spot_intro q7 q23 26 _ 35 rfl rfl) q2 _ (Tropic.spot_intro q7 q23 2 q2 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q23 25 _ 35 rfl rfl) (@Tropic.Op.subRow q7 _ q2)))
     have q187 := Tropic.spot_intro q7 q23 26 (Tropic.Op.sub q7 2 q2) 35 rfl rfl
     have q188 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 2 q2)) (Tropic.Op.leSub q7 2 q2) (Scale.two_le (EjS 54))
     have q191 := fun (q184 : ¬Tropic.Promo q7 true q10 q2) => have q186 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q23 2 q2 35 rfl rfl) q184 :); have q189 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 35 2))) q186 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 26))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q187 q188) :);
       (Tropic.Lin.finish q7 q23 true q10 true (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.spot_intro q7 q23 1 q10 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 25)) 1)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 26)) (Tropic.Pack.spot (Nat.pow 35 2))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 35 25))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 26))))) (Tropic.Lin.plus _ _ _ _ _ q185 _ q189) 1 (@Tropic.checked q7 q23 _ 35 rfl rfl)
          (Tropic.Step.pos_one q7) :)
     have q192 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q191)
     have q193 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 2 q2 35 rfl rfl) _ _ (Tropic.spot_intro q7 q23 1 q10 35 rfl rfl) (@And.left _ _ (@EjS_cmp _)) (Tropic.Step.cmp_link _ q30 _ _ q192 q14)
       (Tropic.Mag.leftMark _ _ _ _ q26)
     have q201 := Tropic.Mag.marked _ _ _ _ _ q45 (Tropic.Mag.leftMark _ _ _ _ q26)
     have q202 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q25 _ q34) _ q201
     have q203 := Tropic.Mag.plus _ _ _ _ q202 _ (@Tropic.Mag.plus q7 q23 q25 _ (@Tropic.Mag.weak q7 q23 q25 q30 q8 _ (Tropic.spot_intro q7 q23 14 q8 35 rfl rfl) _ _ q45 (Tropic.Step.cost_lb q7 q8) (Tropic.Step.cmp_z _ _ _ _ q44)
       (Tropic.Mag.twoMark q7 q25)) _ (@Tropic.Mag.plus q7 q23 q25 _ (@Tropic.Mag.strong q7 q23 q25 q30 q20 _ (Tropic.spot_intro q7 q23 15 q20 35 rfl rfl) q8 _ (Tropic.spot_intro q7 q23 14 q8 35 rfl rfl) q103 q122) _
       (@Tropic.Mag.weak q7 q23 q25 q30 q19 _ (Tropic.spot_intro q7 q23 12 q19 35 rfl rfl) q20 _ (Tropic.spot_intro q7 q23 15 q20 35 rfl rfl) (Classical.byContradiction q121) (Tropic.Step.cmp_z _ _ _ _ q65) (Tropic.Mag.twoMark q7 q25))))
     have q204 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 1 q10 35 rfl rfl) _ _ (Tropic.spot_intro q7 q23 12 q19 35 rfl rfl) q65 q14 _ q203 q126
     have q206 := fun (q1 : ¬Much q2 q4 q5) => have q37 := (fun (q36 : ¬Tropic.Cmp q7 q2 q5 q4) => q1 (@Iff.mpr _ _ (@Iff.refl _) q36) :); have q171 := (fun (q169 : Tropic.Good q7 true true q4) => Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q38) (Tropic.Step.sign_zero q7 q4 nn q169) :); have q173 := (fun (q163 : ¬Tropic.Cmp q7 q30 q4 q18) => have q164 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q7 q23 11 q18 35 rfl rfl) q163 :); have q167 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))) q164 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 24)))
       (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q165 q166) :); have q168 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q23 _ q4 _ (@Tropic.Lin.radd q7 q23 _ _ (@Tropic.spot_intro q7 q23 24 _ 35 rfl rfl) q18 _
       (Tropic.spot_intro q7 q23 11 q18 35 rfl rfl) q4 _ (Tropic.spot_intro q7 q23 7 q4 35 rfl rfl) (@Tropic.Op.subRow q7 q4 q18))) _ q167 :); (Tropic.Lin.finish q7 q23 true q4 true (Tropic.Pack.spot (Nat.pow 35 7))
       (Tropic.spot_intro q7 q23 7 q4 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 24)) (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 24))))) q168 0 (@Tropic.checked q7 q23 _ 35 rfl rfl) q171 :) :); have q174 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q38) :); have q175 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 7 q4 35 rfl rfl) _ _ (Tropic.spot_intro q7 q23 11 q18 35 rfl rfl)
       (Classical.byContradiction q173) q174 (Tropic.Mag.twoMark q7 q46) :); have q176 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q162 4) _ q175 :); have q177 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q23 q46 q30 q18 _
       (Tropic.spot_intro q7 q23 11 q18 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q23 10 _ 35 rfl rfl) (Tropic.Step.cost_lb q7 q18) q111 (Tropic.Mag.twoMark q7 q46)) _ q176 :); have q182 := (fun (q40 : Tropic.Cmp q7 q30 q15 q10) =>
       have q137 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 0 q15 35 rfl rfl) _ _ (Tropic.spot_intro q7 q23 1 q10 35 rfl rfl) q40 q136 (Tropic.Mag.twoMark q7 q46) :); have q138 := (Tropic.Mag.forceMark _ _ _ _ _
       (Tropic.spot_intro q7 q23 0 q15 35 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q133 _ q137) (@Tropic.checked q7 q23 _ 35 rfl rfl) :); have q139 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 6 q5 35 rfl rfl) _ _
       (Tropic.spot_intro q7 q23 7 q4 35 rfl rfl) (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q38) q138 :); have q147 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q132 _ q139) _
       (Tropic.Mag.plus _ _ _ _ q142 _ q146) :); have q178 := (Tropic.Mag.plus _ _ _ _ q147 _ (Tropic.Mag.plus _ _ _ _ q153 _ q177) :); have q180 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 1 q10 35 rfl rfl) _ _
       (Tropic.spot_intro q7 q23 5 q16 35 rfl rfl) q149 q14 _ q178 q179 :); have q181 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q127 q131) q180 :); (Tropic.Mag.finish _ _ q181 :) :);
       have q183 := (Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q7 q23 0 q15 35 rfl rfl) _ _ (Tropic.spot_intro q7 q23 2 q2 35 rfl rfl) (Tropic.Step.cost_ub _ _ q182) q136 (Tropic.Mag.twoMark q7 q25) :);
       have q194 := (Tropic.Mag.plus _ _ _ _ q39 _ (Tropic.Mag.plus _ _ _ _ q183 _ q193) :); have q195 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q23 0 q15 35 rfl rfl) _ q194 (@Tropic.checked q7 q23 _ 35 rfl rfl) :);
       have q196 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 6 q5 35 rfl rfl) _ _ (Tropic.spot_intro q7 q23 7 q4 35 rfl rfl) (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q38) q195 :);
       have q197 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q35 _ q196) _ (@Tropic.Mag.plus q7 q23 q25 _ (@Tropic.Mag.ofUnit q7 q23 q25 _ (Tropic.Mag.negUnit _ _ _ q141)) _ (@Tropic.Mag.strong q7 q23 q25 _ _ _
       (@Tropic.spot_intro q7 q23 9 _ 35 rfl rfl) q5 _ (Tropic.spot_intro q7 q23 6 q5 35 rfl rfl) q38 q145)) :); have q198 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q23 q25 q30 q18 _ (Tropic.spot_intro q7 q23 11 q18 35 rfl rfl) _ _
       (@Tropic.spot_intro q7 q23 10 _ 35 rfl rfl) (Tropic.Step.cost_lb q7 q18) q111 (Tropic.Mag.twoMark q7 q25)) _ (@Tropic.Mag.plus q7 q23 q25 _ (@Tropic.Mag.times q7 q23 q25 _ (@Tropic.Mag.weak q7 q23 q25 q30 q16 _
       (Tropic.spot_intro q7 q23 5 q16 35 rfl rfl) q17 _ (Tropic.spot_intro q7 q23 8 q17 35 rfl rfl) (Classical.byContradiction q161) (Tropic.Step.cmp_z _ _ _ _ q149) (Tropic.Mag.twoMark q7 q25)) 4) _ (@Tropic.Mag.weak q7 q23 q25 q30 q4 _
       (Tropic.spot_intro q7 q23 7 q4 35 rfl rfl) q18 _ (Tropic.spot_intro q7 q23 11 q18 35 rfl rfl) (Classical.byContradiction q173) q174 (Tropic.Mag.twoMark q7 q25))) :); have q199 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.plus q7 q23 q25 _ (@Tropic.Mag.times q7 q23 q25 _ (@Tropic.Mag.strong q7 q23 q25 q9 q10 _ (Tropic.spot_intro q7 q23 1 q10 35 rfl rfl) q16 _ (Tropic.spot_intro q7 q23 5 q16 35 rfl rfl) q149 q14) 3) _
       (@Tropic.Mag.marked q7 q23 q25 q18 _ (@Tropic.spot_intro q7 q23 10 _ 35 rfl rfl) (@Tropic.Mag.rightMark q7 q25 _ q18 (Tropic.Mag.rootMark q7 q25)))) _ q198 :); have q200 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q7 q23 1 q10 35 rfl rfl) _ _ (Tropic.spot_intro q7 q23 5 q16 35 rfl rfl) q149 q14 _ (Tropic.Mag.plus _ _ _ _ q197 _ q199) q179 :); have q205 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q33 q200) q204 :); (Tropic.Mag.finish _ _ q205 :)
     exact Classical.byContradiction q206)

theorem watered_mid (air : ∃ a : Air (b.plates .mid .big), AirPage a)
    (sale : (b.plates .mid .big).Sale) : Watered (b.plates .mid .big) where
  rooted := b.rooted _ air
  unit := rfl
  rebate := z.rebate _
  sale := sale

end Showpiece
end OAI.NumberTheory.EllipticRank.Casting
