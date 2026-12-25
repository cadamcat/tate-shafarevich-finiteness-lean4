-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Initial.RiseRange
public import OAI.NumberTheory.RankCircuits.Square.STA.Width

/-!
# Endpoint price on vertical operators
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.Play
open Filter OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square

set_option synthInstance.maxSize 4096

variable (u : Play)

theorem vertical_price (s : Stamp) {A : u.d.R} (h : A.Good u.d.n) (x y : ℝ)
    (w : x + A.cost u.d.n ≤ y) :
    (u.z.slot (lip s) (std x) .canon).pole (u.z.slot (lip s) (std y) .canon)
      (u.playX (lip s) (u.d.lift A)) ≤ₐ[2] (0 : u.z.G.R) := by
  rw [u.playX_lift]
  let a := u.z.ht (u.send A)
  have ha : a ≤ₐ[2] std (A.cost u.d.n) := u.send_ht h
  have az : 0 ≤ a := u.z.ht_nonneg _
  have ma : u.z.u.Mod (std x + a) := by (set_option backward.isDefEq.respectTransparency false in
                                         let q2 := (z u).toSettings
                                         let q3 := q2.u
                                         have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                         let q7 := ScaleSeq.Slack 600000000
                                         have q9 := fun (q4 : Tropic.Good q6 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q7) (@And.left _ _ (@ScaleSeq.Slack_growth _))
                                           (Tropic.Step.of_zero q6 q7 true q4)
                                         have q10 := Tropic.Step.cmp_link q6 (Scale.v q2.G) q7 (Tropic.Step.one q6) (@And.right _ _ (@ScaleSeq.SlackS_cmp _)) q9
                                         let q12 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => std x + a) (Tropic.fork q6 2 (fun h => max (a - std
                                                                            (Op.cost u.d.n A)) 0) fun h => a)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => a - std (Op.cost u.d.n A)) fun h => std (Op.cost u.d.n A)) (Tropic.fork q6 6
                                           (fun h => Tropic.Op.sub q6 (max (a - std (Op.cost u.d.n A)) 0) (a - std (Op.cost u.d.n A))) fun h => std x)) }
                                         have q13 := Tropic.spot_intro q6 q12 4 (a - std (Op.cost u.d.n A)) 11 rfl rfl
                                         have q14 := Tropic.spot_intro q6 q12 5 (std (Op.cost u.d.n A)) 11 rfl rfl
                                         have q15 := Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ (Tropic.spot_intro q6 q12 3 a 11 rfl rfl) (Tropic.Op.subRow q6 a (std (Op.cost u.d.n A)))
                                         have q16 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 q12 _ _ (@Tropic.spot_intro q6 q12 6 _ 11 rfl rfl) _ _ q13 _ _ (@Tropic.spot_intro q6 q12 2 _ 11 rfl rfl) (@Tropic.Op.subRow q6 _ _))
                                         have q17 := Tropic.Lin.ofZero _ _ true a _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16)
                                         have q19 := Tropic.spot_intro q6 q12 0 (Tropic.Step.one q6) 11 rfl rfl
                                         have q20 := Tropic.spot_intro q6 q12 1 (std x + a) 11 rfl rfl
                                         let q22 := Tropic.Step.two q6
                                         have q43 := Tropic.Lin.ofGood _ _ true a false _ _ (@Tropic.spot_intro q6 q12 6 _ 11 rfl rfl) (@Tropic.Op.maxX q6 _ _)
                                         have q51 := Tropic.spot_intro q6 q12 2 (max (a - std (Op.cost u.d.n A)) 0) 11 rfl rfl
                                         have q52 := @Iff.mp _ (¬Tropic.Cmp q6 q22 (Tropic.Step.one q6) (max (a - std (Op.cost u.d.n A)) 0)) (@Iff.refl _) ha
                                         have q55 := Tropic.checked q6 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
                                         have q57 := fun (q1 : ¬Scale.Mod q3 (std x + a)) => have q28 := (fun (q23 : Tropic.Cmp q6 q22 (std x + a) (std x)) => have q24 := (Tropic.Step.cmp_link _ _ _ _ q23
                                           (@Tropic.Step.cmp_z q6 _ _ _ q1) :); have q25 := (Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q6 q12 7 (std x) 11 rfl rfl) _ _ q19 (And.left (trop_std x)) q24 (Tropic.Mag.twoMark q6
                                           (Scale.v q3)) :); have q26 := (Tropic.Mag.weak _ _ _ _ _ _ q20 _ _ (Tropic.spot_intro q6 q12 7 (std x) 11 rfl rfl) q23 (@Tropic.Step.cmp_z q6 _ _ _ q1) (Tropic.Mag.twoMark q6 (Scale.v q3)) :);
                                           have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ q20 q1 q10 _ (Tropic.Mag.plus _ _ _ _ q25 _ q26) (@Tropic.checked q6 q12 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q27 :) :);
                                           have q29 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q12 7 (std x) 11 rfl rfl) q28 :); have q34 := (fun (q21 : ¬Tropic.Cmp q6 q22 (std x + a) a) =>
                                           have q30 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q12 3 a 11 rfl rfl) q21 :); have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) q29
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q30 :); have q32 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q12 _ _ _ (@Tropic.Lin.radd q6 q12 _ _
                                           (@Tropic.spot_intro q6 q12 7 _ 11 rfl rfl) a _ (Tropic.spot_intro q6 q12 3 a 11 rfl rfl) _ _ q20 rfl)) _ q31 :); (Tropic.Lin.finish q6 q12 false (std x + a) true (Tropic.Pack.spot
                                           (Nat.pow 11 1)) q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))
                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) q32 0 (@Tropic.checked q6 q12 _ 11 rfl rfl)
                                           (@Tropic.Step.cmp_z q6 _ _ _ q1) :) :); have q35 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) (@Tropic.Step.cmp_z q6 _ _ _ q1) :); have q40 := (fun (q18 : Tropic.Promo q6 true a
                                           (std (Op.cost u.d.n A))) => have q36 := (Tropic.Step.cmp_link _ q22 _ _ (Tropic.Step.promo_cmp _ _ _ _ q18) q35 :); have q37 := (Tropic.Mag.weak _ _ _ q22 _ _ q14 _ _ q19 (@And.left _ _
                                           (@trop_std _)) q36 (Tropic.Mag.twoMark q6 (Scale.v q3)) :); have q38 := (Tropic.Mag.plus _ _ _ _ q37 _ (@Tropic.Mag.plus q6 q12 _ _ (@Tropic.Mag.weak q6 q12 _ q22 _ _ q20 a _
                                           (Tropic.spot_intro q6 q12 3 a 11 rfl rfl) (Classical.byContradiction q34) (@Tropic.Step.cmp_z q6 _ _ _ q1) (Tropic.Mag.twoMark q6 (Scale.v q3))) _ (@Tropic.Mag.weak q6 q12 _ q22 a _
                                           (Tropic.spot_intro q6 q12 3 a 11 rfl rfl) _ _ q14 (Tropic.Step.promo_cmp _ _ _ _ q18) q35 (Tropic.Mag.twoMark q6 (Scale.v q3)))) :);
                                           have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ q20 q1 q10 _ q38 (@Tropic.checked q6 q12 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q39 :) :); have q41 := (Tropic.Lin.plus _ _ _ _ _ q17
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q14 q40) :); have q47 := (fun (q45 : Tropic.Good q6 true true a) => Tropic.Step.cmp_link _ _ _ _
                                           (Classical.byContradiction q34) (@Tropic.Step.cmp_z q6 _ _ _ q1) (Tropic.Step.sign_zero q6 a az q45) :); have q49 := (fun (q11 : ¬Tropic.Promo q6 true a (max (a - std (Op.cost u.d.n A)) 0)) =>
                                           have q42 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q6 q12 2 _ 11 rfl rfl) q11 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q42
                                           (Tropic.Pack.spot (Nat.pow 11 6)) q43 :); (Tropic.Lin.finish q6 q12 true a true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro q6 _ 3 a 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.swap
                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.spot (Nat.pow 11 6)))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q44) 0
                                           (@Tropic.checked q6 q12 _ 11 rfl rfl) q47 :) :); have q50 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q49) :); have q53 := (Tropic.Mag.strong _ _ (Scale.v q3) _ _ _ q51 _ _ q19 q52
                                           (Tropic.Step.cmp_link _ q22 _ _ q50 q35) :); have q54 := (Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.plus q6 q12 _ _ (@Tropic.Mag.weak q6 q12 _ q22 _ _ q20 a _
                                           (Tropic.spot_intro q6 q12 3 a 11 rfl rfl) (Classical.byContradiction q34) (@Tropic.Step.cmp_z q6 _ _ _ q1) (Tropic.Mag.twoMark q6 (Scale.v q3))) _ (@Tropic.Mag.weak q6 q12 _ q22 a _
                                           (Tropic.spot_intro q6 q12 3 a 11 rfl rfl) _ _ q51 q50 q35 (Tropic.Mag.twoMark q6 (Scale.v q3)))) :); have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ q20 q1 q10 _ q54 q55 :);
                                           (Tropic.Mag.finish _ _ q56 :)
                                         exact Classical.byContradiction q57)
  have ok : u.z.OK (u.send A) := u.send_ok h.integral
  have p := u.z.slot_ver (x := std x) (u.lip_mod s) (by (set_option backward.isDefEq.respectTransparency false in
                                                         let q2 := (z u).toSettings
                                                         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                         let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                         let q6 := ScaleSeq.Slack 600000000
                                                         have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _
                                                           (@ScaleSeq.Slack_growth _)) (Tropic.Step.of_zero q5 q6 true q3)
                                                         have q9 := Tropic.Step.cmp_link q5 (Scale.v q2.G) q6 (Tropic.Step.one q5) (@And.right _ _ (@ScaleSeq.SlackS_cmp _)) q8
                                                         have q10 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => std x }) 0 (Tropic.Step.one q5) 5 rfl rfl
                                                         have q11 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => std x }) 1 (std x) 5 rfl rfl
                                                         have q14 := Tropic.checked q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => std x }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                           (Nat.pow 5 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 5 1))))) 5 rfl rfl
                                                         have q16 := fun (q1 : ¬Scale.Mod q2.u (std x)) => have q12 := (Tropic.Step.cmp_z q5 (Scale.v q2.u) (std x) (Tropic.Step.one q5) q1 :); have q13 := (Tropic.Mag.weak _ _ _
                                                           (Tropic.Step.two q5) _ _ q11 _ _ q10 (And.left (trop_std x)) q12 (Tropic.Mag.twoMark q5 (Scale.v q2.u)) :);
                                                           have q15 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q11 q1 q9 _ q13 q14 :); (Tropic.Mag.finish _ _ q15 :)
                                                         exact Classical.byContradiction q16)) ma
    u.z.worn_canon u.z.worn_canon ok (.of_le le_rfl) (fun _ _ => ok.flies ..)
  have q := (u.z.slot_price_width (y := std y) (u.lip_live s) ma (by (set_option backward.isDefEq.respectTransparency false in
                                                                      let q2 := (z u).toSettings
                                                                      have q3 := ScaleSeq.Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 54 rfl)
                                                                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                      let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                      have q6 := @Iff.mp _ (¬Tropic.Cmp q5 (ScaleSeq.Ej 0) (ScaleSeq.Ej 54) (Tropic.Step.one q5)) (@Iff.refl _) q3
                                                                      have q7 := Tropic.Step.cmp_link q5 (Scale.v q2.sharp) (ScaleSeq.Ej 54) (Tropic.Step.one q5) (@And.right _ _ (@ScaleSeq.EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q6)
                                                                      have q8 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => std y }) 0 (Tropic.Step.one q5) 5 rfl rfl
                                                                      have q9 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => std y }) 1 (std y) 5 rfl rfl
                                                                      have q12 := Tropic.checked q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => std y }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                        (Nat.pow 5 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                        (Nat.pow 5 1))))) 5 rfl rfl
                                                                      have q14 := fun (q1 : ¬Scale.Mod q2.u (std y)) => have q10 := (Tropic.Step.cmp_z q5 (Scale.v q2.u) (std y) (Tropic.Step.one q5) q1 :); have q11 := (Tropic.Mag.weak _ _ _
                                                                        (Tropic.Step.two q5) _ _ q9 _ _ q8 (And.left (trop_std y)) q10 (Tropic.Mag.twoMark q5 (Scale.v q2.u)) :);
                                                                        have q13 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ q9 q1 q7 _ q11 q12 :); (Tropic.Mag.finish _ _ q13 :)
                                                                      exact Classical.byContradiction q14))
    u.z.worn_canon).comp p
  rw [Hom.id_comp, zero_add] at q
  have hw := (((HasSt.of_std x).add (HasSt.of_std _)).le (HasSt.of_std y)).mp w
  rw [show (lip s).nu = std s.nu by (suffices qqq0 : s.t * (s.a⁻¹ - s.b⁻¹) = Stamp.nu s from (by
                                        set_option backward.isDefEq.respectTransparency false in
                                        let qq1 := (Slot.a (lip s))⁻¹
                                        let qq2 := (Slot.b (lip s))⁻¹
                                        have qq3 := @instMulHy._proof_1 ℝ Real.instMul (Slot.t (lip s)) (qq1 - qq2)
                                        have qq4 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                        have qq5 := Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (lip s) _ (fun i => s) qq4 (@Transfer.tr_std ShelfModel.Stage.first Stamp s)
                                        have qq6 := Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 (lip s)) _ qq5
                                        have qq7 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.t (lip s)) _ (fun i => s.t) qq4 qq6
                                        have qq8 := @instInvHy._proof_1 ℝ Real.instInv (Slot.a (lip s))
                                        have qq9 := Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 (lip s)) _ qq5
                                        have qq10 := Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I (lip s)) _ (fun i => s.toBand) qq4 qq9
                                        have qq11 := Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I (lip s))) _ qq10
                                        have qq12 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.a (lip s)) _ (fun i => s.a) qq4 qq11
                                        have qq13 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ qq1 _ (fun i => s.a⁻¹) qq4 (Transfer.Prog.rep_read _ _ _ _ _ qq8 _ qq12)
                                        have qq14 := @instInvHy._proof_1 ℝ Real.instInv (Slot.b (lip s))
                                        have qq15 := Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I (lip s))) _ qq10
                                        have qq16 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.b (lip s)) _ (fun i => s.b) qq4 qq15
                                        have qq17 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ qq2 _ (fun i => s.b⁻¹) qq13 (Transfer.Prog.rep_read _ _ _ _ _ qq14 _ qq16)
                                        have qq18 := Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub qq1 qq2) _ qq17
                                        have qq19 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (qq1 - qq2) _ (fun i => s.a⁻¹ - s.b⁻¹) qq7 qq18
                                        have qq20 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Stamp.nu s)
                                        have qq21 := Transfer.tr_eq _ _ (Slot.nu (lip s)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ qq3 _ qq19) qq20
                                        exact Transfer.finish _ _ qq21 (fun (qq22 : ShelfModel.Sample) => qqq0))); rfl] at q
  (set_option backward.isDefEq.respectTransparency false in
   let qq2 := (z u).toSettings
   have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let qq4 := Curve.Bundle.pole (Station.slot (z u) (lip s) (std x) Swatch.canon) (Station.slot (z u) (lip s) (std y) Swatch.canon) (Plates.ver (z u).toPlates (lip s) (Setup.send u.toSetup A))
   have qq6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let qq7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq6 }
   let qq8 := qq4 - 0
   let qq9 := @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val qq8) (@Scale.R.val qq2.G 0)
   let qq10 := Tropic.Step.zero qq7
   let qq11 := Tropic.Op.sub qq7 qq9 qq10
   let qq12 := Scale.R.val qq4
   let qq13 := std x + a - std y
   let qq14 := max 0 qq13
   let qq15 := qq14 * std (Stamp.nu s)
   let qq16 := Tropic.Step.cost qq7 2
   let qq17 := Tropic.Step.one qq7
   let qq18 := @Tropic.Op.sub qq7 qq9 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ qq12 (@Scale.R.val qq2.G 0))
   let qq19 := Tropic.Op.sub qq7 qq14 qq10
   let qq20 := @Tropic.Basis.mk qq7 (nat_lit 35) (@Tropic.fork qq7 (nat_lit 14) (@Tropic.fork qq7 (nat_lit 6) (Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => qq16) (Tropic.fork qq7 1 (fun h => qq17) fun h => max (qq12 - qq15) 0))
     (Tropic.fork qq7 4 (Tropic.fork qq7 3 (fun h => qq9) fun h => qq12) (Tropic.fork qq7 5 (fun h => qq11) fun h => 2))) (@Tropic.fork qq7 (nat_lit 10) (@Tropic.fork qq7 (nat_lit 8) (@Tropic.fork qq7 (nat_lit 7) (fun (x36 : ℕ) =>
     @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ qq12 (@Scale.R.val qq2.G 0)) (fun h => qq10)) (Tropic.fork qq7 9 (fun h => qq18) fun h => qq12 - qq15)) (Tropic.fork qq7 12 (Tropic.fork qq7 11 (fun h =>
     qq15) fun h => Tropic.Op.sub qq7 (max (qq12 - qq15) 0) (qq12 - qq15)) (Tropic.fork qq7 13 (fun h => qq19) fun h => qq14)))) (Tropic.fork qq7 21 (Tropic.fork qq7 17 (Tropic.fork qq7 15 (fun h => max (std x + std
     (Op.cost u.d.n A) - std y) 0) (Tropic.fork qq7 16 (fun h => std (Stamp.nu s)) fun h => std x)) (Tropic.fork qq7 19 (Tropic.fork qq7 18 (fun h => a) fun h => std x + a) (Tropic.fork qq7 20 (fun h => qq13) fun h => std y)))
     (Tropic.fork qq7 25 (Tropic.fork qq7 23 (Tropic.fork qq7 22 (fun h => Tropic.Op.sub qq7 qq14 qq13) fun h => std (Op.cost u.d.n A)) (Tropic.fork qq7 24 (fun h => std x + std (Op.cost u.d.n A)) fun h => std x + std
     (Op.cost u.d.n A) - std y)) (Tropic.fork qq7 27 (Tropic.fork qq7 26 (fun h => Tropic.Op.sub qq7 (max (std x + std (Op.cost u.d.n A) - std y) 0) (std x + std (Op.cost u.d.n A) - std y)) fun h => a - std (Op.cost u.d.n A))
     (Tropic.fork qq7 28 (fun h => Tropic.Op.sub qq7 (max (a - std (Op.cost u.d.n A)) 0) (a - std (Op.cost u.d.n A))) fun h => max (a - std (Op.cost u.d.n A)) 0)))))
   have qq21 := Tropic.spot_intro qq7 qq20 7 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ qq12 (@Scale.R.val qq2.G 0)) 35 rfl rfl
   have qq22 := Tropic.Lin.radd _ _ _ _ qq21 _ _ (Tropic.spot_intro qq7 qq20 8 qq10 35 rfl rfl) _ _ (Tropic.spot_intro qq7 qq20 4 qq12 35 rfl rfl) (Tropic.Op.subRow qq7 qq12 qq10)
   have qq23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq7 qq20 9 qq18 35 rfl rfl) _ _ qq21 _ _ (Tropic.spot_intro qq7 qq20 3 qq9 35 rfl rfl) (@Tropic.Op.subRow qq7 qq9 _)
   have qq24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq22) _ qq23
   have qq25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq7 qq20 _ _ (@Tropic.spot_intro qq7 qq20 10 _ 35 rfl rfl) qq15 _ (@Tropic.spot_intro qq7 qq20 11 qq15 35 rfl rfl) qq12 _ (Tropic.spot_intro qq7 qq20 4 qq12 35 rfl rfl)
     (@Tropic.Op.subRow qq7 qq12 qq15)) _ (@Tropic.Lin.rzNeg qq7 qq20 _ (@Tropic.Lin.radd qq7 qq20 _ _ (@Tropic.spot_intro qq7 qq20 12 _ 35 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq20 10 _ 35 rfl rfl) _ _
     (@Tropic.spot_intro qq7 qq20 2 _ 35 rfl rfl) (@Tropic.Op.subRow qq7 _ _)))
   have qq26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq7 qq20 _ (@Tropic.Lin.radd qq7 qq20 qq11 _ (@Tropic.spot_intro qq7 qq20 5 qq11 35 rfl rfl) qq10 _ (Tropic.spot_intro qq7 qq20 8 qq10 35 rfl rfl) qq9 _
     (Tropic.spot_intro qq7 qq20 3 qq9 35 rfl rfl) (@Tropic.Op.subRow qq7 qq9 qq10))) _ qq25
   have qq27 := Tropic.Lin.ofZero _ _ true qq11 _ (Tropic.Lin.rzPlus _ _ _ qq24 _ qq26)
   have qq28 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) qq10)
   have qq29 := Tropic.Lin.ofGood _ _ _ qq11 _ _ _ (Tropic.spot_intro qq7 qq20 8 qq10 35 rfl rfl) qq28
   have qq30 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 8)) qq29 2
   have qq32 := Tropic.Lin.ofZero _ _ false qq9 _ (@Tropic.Lin.rzNeg qq7 qq20 _ (@Tropic.Lin.radd qq7 qq20 qq11 _ (@Tropic.spot_intro qq7 qq20 5 qq11 35 rfl rfl) qq10 _ (Tropic.spot_intro qq7 qq20 8 qq10 35 rfl rfl) qq9 _
     (Tropic.spot_intro qq7 qq20 3 qq9 35 rfl rfl) (@Tropic.Op.subRow qq7 qq9 qq10)))
   have qq33 := Tropic.Lin.ofGood _ _ false qq9 false _ _ (Tropic.spot_intro qq7 qq20 8 qq10 35 rfl rfl) rfl
   have qq39 := @Nat.le_of_ble_eq_true (Nat.succ 200000000) 300000000 rfl
   have qq40 := @Iff.mp _ (¬Tropic.Cmp qq7 (ScaleSeq.Q 200000000) (ScaleSeq.Q 300000000) qq17) (@Iff.refl _) (ScaleSeq.Q_gap qq39)
   have qq41 := Tropic.Step.cmp_link qq7 qq2.bar (ScaleSeq.Q 300000000) qq17 (@And.right _ _ (@ScaleSeq.QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ qq40)
   have qq49 := Tropic.spot_intro qq7 qq20 19 (std x + a) 35 rfl rfl
   have qq50 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq7 qq20 17 (std x) 35 rfl rfl) _ _ (Tropic.spot_intro qq7 qq20 18 a 35 rfl rfl) _ _ qq49 rfl
   have qq51 := Tropic.Lin.rzPlus _ _ _ qq50 _ (@Tropic.Lin.rzNeg qq7 qq20 _ (@Tropic.Lin.radd qq7 qq20 qq13 _ (@Tropic.spot_intro qq7 qq20 20 qq13 35 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq20 21 _ 35 rfl rfl) _ _ qq49
     (@Tropic.Op.subRow qq7 _ _)))
   have qq52 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq7 qq20 _ (@Tropic.Lin.radd qq7 qq20 qq19 _ (Tropic.spot_intro qq7 qq20 13 qq19 35 rfl rfl) qq10 _ (Tropic.spot_intro qq7 qq20 8 qq10 35 rfl rfl) qq14 _
     (@Tropic.spot_intro qq7 qq20 14 qq14 35 rfl rfl) (@Tropic.Op.subRow qq7 qq14 qq10))) _ (@Tropic.Lin.radd qq7 qq20 _ _ (@Tropic.spot_intro qq7 qq20 22 _ 35 rfl rfl) qq13 _ (@Tropic.spot_intro qq7 qq20 20 qq13 35 rfl rfl) qq14 _
     (@Tropic.spot_intro qq7 qq20 14 qq14 35 rfl rfl) (@Tropic.Op.subRow qq7 qq14 qq13))
   have qq53 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq7 qq20 _ (@Tropic.Lin.radd qq7 qq20 _ _ (Tropic.spot_intro qq7 qq20 17 (std x) 35 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq20 23 _ 35 rfl rfl) _ _
     (@Tropic.spot_intro qq7 qq20 24 _ 35 rfl rfl) rfl)) _ (@Tropic.Lin.radd qq7 qq20 _ _ (@Tropic.spot_intro qq7 qq20 25 _ 35 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq20 21 _ 35 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq20 24 _ 35 rfl rfl)
     (@Tropic.Op.subRow qq7 _ _))
   have qq54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq7 qq20 _ _ (@Tropic.spot_intro qq7 qq20 27 _ 35 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq20 23 _ 35 rfl rfl) a _ (Tropic.spot_intro qq7 qq20 18 a 35 rfl rfl)
     (@Tropic.Op.subRow qq7 a _)) _ (@Tropic.Lin.rzNeg qq7 qq20 _ (@Tropic.Lin.radd qq7 qq20 _ _ (@Tropic.spot_intro qq7 qq20 28 _ 35 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq20 27 _ 35 rfl rfl) _ _
     (@Tropic.spot_intro qq7 qq20 29 _ 35 rfl rfl) (@Tropic.Op.subRow qq7 _ _)))
   have qq55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq7 qq20 _ (@Tropic.Lin.radd qq7 qq20 _ _ (@Tropic.spot_intro qq7 qq20 26 _ 35 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq20 25 _ 35 rfl rfl) _ _
     (@Tropic.spot_intro qq7 qq20 15 _ 35 rfl rfl) (@Tropic.Op.subRow qq7 _ _))) _ qq54
   have qq56 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq51 _ qq52) _ (Tropic.Lin.rzPlus _ _ _ qq53 _ qq55)
   have qq57 := Tropic.Lin.ofGood _ _ _ qq19 _ _ _ (Tropic.spot_intro qq7 qq20 8 qq10 35 rfl rfl) qq28
   let qq59 := Tropic.Step.two qq7
   have qq60 := Tropic.Lin.ofZero _ _ false qq14 _ (@Tropic.Lin.rzNeg qq7 qq20 _ (@Tropic.Lin.radd qq7 qq20 qq19 _ (Tropic.spot_intro qq7 qq20 13 qq19 35 rfl rfl) qq10 _ (Tropic.spot_intro qq7 qq20 8 qq10 35 rfl rfl) qq14 _
     (Tropic.spot_intro qq7 qq20 14 qq14 35 rfl rfl) (@Tropic.Op.subRow qq7 qq14 qq10)))
   have qq61 := Tropic.Lin.ofGood _ _ false qq14 false _ _ (Tropic.spot_intro qq7 qq20 8 qq10 35 rfl rfl) rfl
   have qq79 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq7 qq20 1 qq17 35 rfl rfl)
   have qq80 := Tropic.Mag.ofUnit _ _ qq59 _ (Tropic.Mag.negUnit _ _ _ qq79)
   have qq84 := fun (qq82 : Tropic.Good qq7 false false qq16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq82)
   have qq87 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq7 qq20 6 2 35 rfl rfl) _ _ (Tropic.spot_intro qq7 qq20 1 qq17 35 rfl rfl) _ _ (Tropic.Op.castRow qq7 2)
   have qq88 := Tropic.Lin.ofZero qq7 qq20 true 2 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 1)) 2))))
     (Tropic.Lin.rzNeg _ _ _ qq87)
   have qq91 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow qq7 2)
   have qq93 := fun (qq86 : ¬Tropic.Cmp qq7 qq59 2 qq17) => have qq89 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq7 qq20 1 qq17 35 rfl rfl) qq86 :); have qq90 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 1))) qq89 2 :); (Tropic.Lin.finish qq7 qq20 true 2 true (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.spot_intro qq7 qq20 6 2 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                      (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 1)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 35 1))) 2)) (Tropic.Lin.plus _ _ _ _ _ qq88 _ qq90) 0 (@Tropic.checked qq7 qq20 _ 35 rfl rfl) qq91 :)
   have qq96 := fun (qq94 : Tropic.Good qq7 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow qq7 2) (Tropic.Step.of_zero _ _ true qq94)
   have qq97 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq20 6 2 35 rfl rfl) _ _ (Tropic.spot_intro qq7 qq20 1 qq17 35 rfl rfl) (Classical.byContradiction qq93) qq96 (Tropic.Mag.rootMark qq7 qq59)
   have qq103 := fun (qq81 : ¬Tropic.Cmp qq7 qq59 qq16 qq17) => have qq85 := (Tropic.Mag.weak _ _ _ qq59 _ _ (Tropic.spot_intro qq7 qq20 0 qq16 35 rfl rfl) _ _ (Tropic.spot_intro qq7 qq20 6 2 35 rfl rfl) (Tropic.Step.cost_ub _ _ qq81) qq84
     (Tropic.Mag.rootMark qq7 qq59) :); have qq98 := (Tropic.Mag.plus _ _ _ _ qq80 _ (Tropic.Mag.plus _ _ _ _ qq85 _ qq97) :); have qq99 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq7 qq20 0 qq16 35 rfl rfl) _ qq98
     (@Tropic.checked qq7 qq20 _ 35 rfl rfl) :); have qq100 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro qq7 qq20 0 qq16 35 rfl rfl) qq99 :); have qq101 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq59 _ qq79) _ qq100 :);
     have qq102 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq20 1 qq17 35 rfl rfl) _ _ (Tropic.spot_intro qq7 qq20 0 qq16 35 rfl rfl) qq81 qq41 _ qq101 (@Tropic.checked qq7 qq20 _ 35 rfl rfl) :);
     (Tropic.Mag.finish _ _ qq102 :)
   have qq104 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq20 0 qq16 35 rfl rfl) _ _ (Tropic.spot_intro qq7 qq20 1 qq17 35 rfl rfl) (Classical.byContradiction qq103) qq84 (Tropic.Mag.rootMark qq7 qq59)
   have qq105 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq7 qq20 0 qq16 35 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq80 _ qq104) (@Tropic.checked qq7 qq20 _ 35 rfl rfl)
   have qq107 := Tropic.spot_intro qq7 qq20 16 (std (Stamp.nu s)) 35 rfl rfl
   have qq116 := Tropic.Lin.ofGood _ _ false qq9 true _ _ (Tropic.spot_intro qq7 qq20 8 qq10 35 rfl rfl) rfl
   have qq117 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq7 qq20 _ qq9 _ (@Tropic.Lin.rzPlus qq7 qq20 _ qq22 _ (@Tropic.Lin.rzNeg qq7 qq20 _ qq23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))) qq116
   have qq128 := Tropic.Lin.rzPlus _ _ _ qq23 _ (@Tropic.Lin.rzNeg qq7 qq20 _ (@Tropic.Lin.radd qq7 qq20 qq11 _ (Tropic.spot_intro qq7 qq20 5 qq11 35 rfl rfl) qq10 _ (Tropic.spot_intro qq7 qq20 8 qq10 35 rfl rfl) qq9 _
     (Tropic.spot_intro qq7 qq20 3 qq9 35 rfl rfl) (@Tropic.Op.subRow qq7 qq9 qq10)))
   have qq129 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq22) _ qq128
   have qq130 := Tropic.Lin.ofGood _ _ false qq12 false _ _ (Tropic.spot_intro qq7 qq20 8 qq10 35 rfl rfl) rfl
   have qq131 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 8)) qq130 2
   have qq132 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq12 _ qq129) _ qq131
   have qq146 := Tropic.spot_intro qq7 qq20 15 (max (std x + std (Op.cost u.d.n A) - std y) 0) 35 rfl rfl
   have qq147 := @Iff.mp _ (¬Tropic.Cmp qq7 qq59 qq17 (max (std x + std (Op.cost u.d.n A) - std y) 0)) (@Iff.refl _) hw
   have qq149 := Tropic.checked qq7 qq20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14))
     (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))))))))) 35 rfl rfl
   have qq153 := Tropic.Lin.ofGood _ _ true qq19 false _ _ (@Tropic.spot_intro qq7 qq20 26 _ 35 rfl rfl) (@Tropic.Op.maxX qq7 _ qq10)
   have qq156 := Tropic.Lin.ofGood _ _ true qq19 false _ _ (@Tropic.spot_intro qq7 qq20 28 _ 35 rfl rfl) (@Tropic.Op.maxX qq7 _ qq10)
   have qq168 := Tropic.spot_intro qq7 qq20 29 (max (a - std (Op.cost u.d.n A)) 0) 35 rfl rfl
   have qq169 := @Iff.mp _ (¬Tropic.Cmp qq7 qq59 qq17 (max (a - std (Op.cost u.d.n A)) 0)) (@Iff.refl _) ha
   have qq170 := Tropic.checked qq7 qq20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 29)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14))
     (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 29)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))))))))) 35 rfl rfl
   have qq175 := Tropic.Lin.ofGood _ _ true qq11 false _ _ (@Tropic.spot_intro qq7 qq20 12 _ 35 rfl rfl) (@Tropic.Op.maxX qq7 _ qq10)
   have qq188 := Tropic.Mag.ofUnit _ _ (Scale.v qq2.u) _ (Tropic.Mag.negUnit _ _ _ qq79)
   have qq189 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq20 0 qq16 35 rfl rfl) _ _ (Tropic.spot_intro qq7 qq20 1 qq17 35 rfl rfl) (Classical.byContradiction qq103) qq84 (Tropic.Mag.twoMark qq7 (Scale.v qq2.u))
   have qq190 := Tropic.checked qq7 qq20 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 0)))))) 35 rfl rfl
   have qq191 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq7 qq20 0 qq16 35 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq188 _ qq189) qq190
   have qq195 := Tropic.spot_intro qq7 qq20 2 (max (qq12 - qq15) 0) 35 rfl rfl
   have qq196 := @Iff.mp _ (¬Tropic.Cmp qq7 (Scale.v qq2.u) qq17 (max (qq12 - qq15) 0)) (@Iff.refl _) (@Curve.Bundle.Budget.pole _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ qq15 q)
   have qq197 := Tropic.checked qq7 qq20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 35 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 35 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))))))) 35 rfl rfl
   have qq199 := fun (qq1 : ¬AlmostLE 2 qq4 0) => have qq37 := (fun (qq36 : ¬Grow 2 1 (max qq8 0)) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq36) :); have qq38 := (@Iff.mp _ (Tropic.Cmp qq7 2 qq17 qq9) (@RTrop.grow _ _ _ _)
     (Classical.byContradiction qq37) :); have qq43 := (fun (qq31 : ¬Tropic.Good qq7 false false qq18) => have qq34 := (Tropic.Lin.ofGood _ _ false qq9 false _ _ (Tropic.spot_intro qq7 qq20 5 qq11 35 rfl rfl)
     (@Tropic.Op.maxComp qq7 _ qq10 qq31) :); have qq35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 8)) qq33 (Tropic.Pack.spot (Nat.pow 35 5)) qq34 :); (Tropic.Lin.finish qq7 qq20 false qq9 false (Tropic.Pack.spot
     (Nat.pow 35 3)) (Tropic.spot_intro qq7 qq20 3 qq9 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.spot (Nat.pow 35 5)))) (Tropic.Lin.plus _ _ _ _ _ qq32 _ qq35) 0 (@Tropic.checked qq7 qq20 _ 35 rfl rfl)
     (Tropic.Step.cmp_link _ _ _ _ qq38 qq41) :) :); have qq44 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction qq43) :); have qq45 := (Tropic.Lin.ofGood _ _ _ qq11 _ _ _ (Tropic.spot_intro qq7 qq20 9 qq18 35 rfl rfl) qq44 :);
     have qq46 := (Tropic.Lin.plus _ _ _ _ _ qq30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))) qq45 :); have qq67 := (fun (qq65 : Tropic.Good qq7 false false qq11) => Tropic.Lin.finish qq7 qq20 false qq9 false (Tropic.Pack.spot
     (Nat.pow 35 3)) (Tropic.spot_intro qq7 qq20 3 qq9 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.spot (Nat.pow 35 5)))) (@Tropic.Lin.plus qq7 qq20 _ qq9 _ qq32 _ (@Tropic.Lin.plus qq7 qq20 _ qq9 _ qq33 _
     (@Tropic.Lin.ofGood qq7 qq20 _ qq9 _ qq11 _ (Tropic.spot_intro qq7 qq20 5 qq11 35 rfl rfl) qq65))) 0 (@Tropic.checked qq7 qq20 _ 35 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ qq38 qq41) :); have qq106 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro qq7 qq20 1 qq17 35 rfl rfl) _ _ (Tropic.spot_intro qq7 qq20 3 qq9 35 rfl rfl) qq38 qq41 qq105 :); have qq121 := (fun (qq119 : Tropic.Cmp qq7 qq59 qq9 qq18) => Tropic.Step.cmp_link _ _ _ _ qq119
     (Tropic.Step.cmp_link _ _ _ _ qq38 qq41) (Classical.byContradiction qq43) :); have qq122 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq7 qq20 9 qq18 35 rfl rfl) qq121 :); have qq125 := (fun
     (qq115 : ¬Tropic.Cmp qq7 qq59 qq9 qq12) => have qq118 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq7 qq20 4 qq12 35 rfl rfl) qq115 :); have qq123 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 4)) qq118
     (Tropic.Pack.spot (Nat.pow 35 9)) qq122 :); (Tropic.Lin.finish qq7 qq20 false qq9 false (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.spot_intro qq7 qq20 3 qq9 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot
     (Nat.pow 35 9)))) (Tropic.Lin.plus _ _ _ _ _ qq117 _ qq123) 0 (@Tropic.checked qq7 qq20 _ 35 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ qq38 qq41) :) :); have qq126 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro qq7 qq20 3 qq9 35 rfl rfl) _ _ (Tropic.spot_intro qq7 qq20 4 qq12 35 rfl rfl) (Classical.byContradiction qq125) (Tropic.Step.cmp_link _ _ _ _ qq38 qq41) (Tropic.Mag.rootMark qq7 qq59) :);
     have qq134 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq125) (Tropic.Step.cmp_link _ _ _ _ qq38 qq41) :); have qq136 := (fun (qq133 : Tropic.Cmp qq7 qq59 qq12 qq18) => Tropic.Step.cmp_link _ _ _ _ qq133 qq134
     (Classical.byContradiction qq43) :); have qq137 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq7 qq20 9 qq18 35 rfl rfl) qq136 :); have qq141 := (fun (qq127 : ¬Tropic.Cmp qq7 qq59 qq12 qq11) =>
     have qq138 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq7 qq20 5 qq11 35 rfl rfl) qq127 :); have qq139 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))) qq137 (Tropic.Pack.spot
     (Nat.pow 35 5)) qq138 :); (Tropic.Lin.finish qq7 qq20 false qq12 false (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.spot_intro qq7 qq20 4 qq12 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 8)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.spot (Nat.pow 35 5))))
     (Tropic.Lin.plus _ _ _ _ _ qq132 _ qq139) 0 (@Tropic.checked qq7 qq20 _ 35 rfl rfl) qq134 :) :); have qq142 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq20 4 qq12 35 rfl rfl) _ _
     (Tropic.spot_intro qq7 qq20 5 qq11 35 rfl rfl) (Classical.byContradiction qq141) qq134 (Tropic.Mag.rootMark qq7 qq59) :); have qq172 := (fun (qq47 : Tropic.Promo qq7 true qq11 qq15) => have qq70 := (fun
     (qq64 : Tropic.Good qq7 false false qq14) => have qq68 := (Tropic.Step.prod_left qq7 qq14 (std (Stamp.nu s)) qq15 rfl qq64 :); (Tropic.Step.cmp_link _ qq59 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq47) qq67 qq68 :) :); have qq72 := (fun
     (qq58 : ¬Tropic.Cmp qq7 qq59 qq14 qq19) => have qq62 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq7 qq20 13 qq19 35 rfl rfl) qq58 :); have qq63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 8)) qq61
     (Tropic.Pack.spot (Nat.pow 35 13)) qq62 :); (Tropic.Lin.finish qq7 qq20 false qq14 false (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.spot_intro qq7 qq20 14 qq14 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.spot (Nat.pow 35 13))))
     (Tropic.Lin.plus _ _ _ _ _ qq60 _ qq63) 0 (@Tropic.checked qq7 qq20 _ 35 rfl rfl) qq70 :) :); have qq73 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq72) qq70 :); have qq74 := (Tropic.Step.of_zero _
     (Tropic.Op.sub qq7 qq14 qq13) true (Tropic.Op.maxComp qq7 qq10 qq13 qq73) :); have qq75 := (Tropic.Lin.ofGood _ _ _ qq19 _ _ _ (@Tropic.spot_intro qq7 qq20 22 _ 35 rfl rfl) qq74 :); have qq76 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 35 8)) qq57 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 22))) qq75 :); have qq77 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq19 _ qq56) _ qq76 :); have qq111 := (fun
     (qq108 : Tropic.Good qq7 false false (std (Stamp.nu s))) => have qq109 := (Tropic.Step.prod_right qq7 qq14 (std (Stamp.nu s)) qq15 rfl qq108 :); (Tropic.Step.cmp_link _ qq59 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq47) qq67 qq109 :) :);
     have qq112 := (Tropic.Mag.weak _ _ _ qq59 _ _ qq107 _ _ (Tropic.spot_intro qq7 qq20 1 qq17 35 rfl rfl) (@And.left _ _ (@trop_std _)) qq111 (Tropic.Mag.rootMark qq7 qq59) :); have qq113 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit qq7 qq20 qq59 _ (@Tropic.Mag.ofMul qq7 qq20 qq14 _ (Tropic.spot_intro qq7 qq20 14 qq14 35 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq20 16 _ 35 rfl rfl) qq15 _ (Tropic.spot_intro qq7 qq20 11 qq15 35 rfl rfl) rfl
     (@Tropic.Step.cmp_link qq7 qq59 qq11 qq15 (Tropic.Step.promo_cmp _ _ _ _ qq47) qq67))) _ qq112 :); have qq114 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq80 _ qq106) _ qq113 :); have qq143 := (Tropic.Mag.weak _ _ _ qq59 _ _
     (Tropic.spot_intro qq7 qq20 5 qq11 35 rfl rfl) _ _ (Tropic.spot_intro qq7 qq20 11 qq15 35 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq47) qq67 (Tropic.Mag.rootMark qq7 qq59) :); have qq151 := (fun (qq78 : Tropic.Promo qq7 true qq19 (max
     (std x + std (Op.cost u.d.n A) - std y) 0)) => have qq144 := (Tropic.Mag.plus _ _ _ _ qq143 _ (@Tropic.Mag.plus qq7 qq20 qq59 _ (@Tropic.Mag.weak qq7 qq20 qq59 qq59 qq14 _ (Tropic.spot_intro qq7 qq20 14 qq14 35 rfl rfl) qq19 _
     (Tropic.spot_intro qq7 qq20 13 qq19 35 rfl rfl) (Classical.byContradiction qq72) qq70 (Tropic.Mag.rootMark qq7 qq59)) _ (@Tropic.Mag.weak qq7 qq20 qq59 qq59 qq19 _ (Tropic.spot_intro qq7 qq20 13 qq19 35 rfl rfl) _ _
     (@Tropic.spot_intro qq7 qq20 15 _ 35 rfl rfl) (@Tropic.Step.promo_cmp qq7 qq19 _ _ qq78) qq73 (Tropic.Mag.rootMark qq7 qq59))) :); have qq145 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq126 _ qq142) _ qq144 :);
     have qq148 := (Tropic.Step.cmp_link _ qq59 _ _ (@Tropic.Step.promo_cmp qq7 qq19 _ _ qq78) qq73 :); have qq150 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq146 _ _ (Tropic.spot_intro qq7 qq20 1 qq17 35 rfl rfl) qq147 qq148 _
     (Tropic.Mag.plus _ _ _ _ qq114 _ qq145) qq149 :); (Tropic.Mag.finish _ _ qq150 :) :); have qq152 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro qq7 qq20 15 _ 35 rfl rfl) qq151 :); have qq154 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))) qq152 (Tropic.Pack.spot (Nat.pow 35 26)) qq153 :); have qq162 := (fun (qq159 : Tropic.Good qq7 true true qq19) => have qq160 := (Tropic.Step.sign_zero _ qq19
     (Tropic.Op.maxX qq7 qq10 qq13) qq159 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq72) qq70 qq160 :) :); have qq164 := (fun (qq48 : ¬Tropic.Promo qq7 true qq19 (max (a - std (Op.cost u.d.n A)) 0)) =>
     have qq155 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro qq7 qq20 29 _ 35 rfl rfl) qq48 :); have qq157 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 29))) qq155 (Tropic.Pack.spot
     (Nat.pow 35 28)) qq156 :); have qq158 := (Tropic.Lin.plus _ _ _ _ _ qq77 _ (Tropic.Lin.plus _ _ _ _ _ qq154 _ qq157) :); (Tropic.Lin.finish qq7 qq20 true qq19 true (Tropic.Pack.spot (Nat.pow 35 13))
     (Tropic.spot_intro qq7 qq20 13 qq19 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 17)) (Tropic.Pack.spot
     (Nat.pow 35 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 20)) (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 19)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 22)) (Tropic.Pack.spot (Nat.pow 35 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 17)) (Tropic.Pack.spot (Nat.pow 35 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 24))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 25)) (Tropic.Pack.spot
     (Nat.pow 35 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 24))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 26)) (Tropic.Pack.spot (Nat.pow 35 25))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 27)) (Tropic.Pack.spot (Nat.pow 35 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 28)) (Tropic.Pack.spot (Nat.pow 35 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 29))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 22))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))) (Tropic.Pack.spot (Nat.pow 35 26))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 29))) (Tropic.Pack.spot (Nat.pow 35 28))))) qq158 0 (@Tropic.checked qq7 qq20 _ 35 rfl rfl) qq162 :) :); have qq165 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq164) :);
     have qq166 := (Tropic.Mag.plus _ _ _ _ qq143 _ (@Tropic.Mag.plus qq7 qq20 qq59 _ (@Tropic.Mag.weak qq7 qq20 qq59 qq59 qq14 _ (Tropic.spot_intro qq7 qq20 14 qq14 35 rfl rfl) qq19 _ (Tropic.spot_intro qq7 qq20 13 qq19 35 rfl rfl)
     (Classical.byContradiction qq72) qq70 (Tropic.Mag.rootMark qq7 qq59)) _ (@Tropic.Mag.weak qq7 qq20 qq59 qq59 qq19 _ (Tropic.spot_intro qq7 qq20 13 qq19 35 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq20 29 _ 35 rfl rfl) qq165 qq73
     (Tropic.Mag.rootMark qq7 qq59))) :); have qq167 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq126 _ qq142) _ qq166 :); have qq171 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq168 _ _
     (Tropic.spot_intro qq7 qq20 1 qq17 35 rfl rfl) qq169 (Tropic.Step.cmp_link _ qq59 _ _ qq165 qq73) _ (Tropic.Mag.plus _ _ _ _ qq114 _ qq167) qq170 :); (Tropic.Mag.finish _ _ qq171 :) :); have qq173 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro qq7 qq20 11 qq15 35 rfl rfl) qq172 :); have qq184 := (fun (qq179 : Tropic.Good qq7 true true qq11) => have qq180 := (Tropic.Step.sign_zero _ qq11 (@Tropic.Op.maxY qq7 _ qq10) qq179 :);
     have qq181 := (Tropic.Lin.ofGood _ _ false qq9 false _ _ (Tropic.spot_intro qq7 qq20 5 qq11 35 rfl rfl) qq180 :); have qq182 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 8)) qq33 (Tropic.Pack.spot (Nat.pow 35 5)) qq181 :);
     (Tropic.Lin.finish qq7 qq20 false qq9 false (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.spot_intro qq7 qq20 3 qq9 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5))
     (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.spot (Nat.pow 35 5)))) (Tropic.Lin.plus _ _ _ _ _ qq32 _ qq182) 0
     (@Tropic.checked qq7 qq20 _ 35 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ qq38 qq41) :) :); have qq186 := (fun (qq5 : ¬Tropic.Promo qq7 true qq11 (max (qq12 - qq15) 0)) => have qq174 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (@Tropic.spot_intro qq7 qq20 2 _ 35 rfl rfl) qq5 :); have qq176 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))) qq174 (Tropic.Pack.spot (Nat.pow 35 12)) qq175 :); have qq177 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))) qq173 _ qq176 :); have qq178 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq27 _ qq46) _ qq177 :); (Tropic.Lin.finish qq7 qq20 true qq11 true (Tropic.Pack.spot
     (Nat.pow 35 5)) (@Tropic.spot_intro qq7 _ 5 qq11 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7))
     (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 8)) 2) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))) (Tropic.Pack.spot (Nat.pow 35 12))))) qq178 0
     (@Tropic.checked qq7 qq20 _ 35 rfl rfl) qq184 :) :); have qq187 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq186) :); have qq192 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq20 1 qq17 35 rfl rfl) _ _
     (Tropic.spot_intro qq7 qq20 3 qq9 35 rfl rfl) qq38 qq41 qq191 :); have qq193 := (Tropic.Mag.plus _ _ _ _ qq192 _ (@Tropic.Mag.weak qq7 qq20 _ qq59 qq9 _ (Tropic.spot_intro qq7 qq20 3 qq9 35 rfl rfl) qq12 _
     (Tropic.spot_intro qq7 qq20 4 qq12 35 rfl rfl) (Classical.byContradiction qq125) (Tropic.Step.cmp_link _ _ _ _ qq38 qq41) (Tropic.Mag.twoMark qq7 (Scale.v qq2.u))) :); have qq194 := (Tropic.Mag.plus _ _ _ _ qq193 _
     (@Tropic.Mag.plus qq7 qq20 _ _ (@Tropic.Mag.weak qq7 qq20 _ qq59 qq12 _ (Tropic.spot_intro qq7 qq20 4 qq12 35 rfl rfl) qq11 _ (Tropic.spot_intro qq7 qq20 5 qq11 35 rfl rfl) (Classical.byContradiction qq141) qq134
     (Tropic.Mag.twoMark qq7 (Scale.v qq2.u))) _ (@Tropic.Mag.weak qq7 qq20 _ qq59 qq11 _ (Tropic.spot_intro qq7 qq20 5 qq11 35 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq20 2 _ 35 rfl rfl) qq187 qq67 (Tropic.Mag.twoMark qq7
     (Scale.v qq2.u)))) :); have qq198 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq195 _ _ (Tropic.spot_intro qq7 qq20 1 qq17 35 rfl rfl) qq196 (Tropic.Step.cmp_link _ qq59 _ _ qq187 qq67) _ qq194 qq197 :); (Tropic.Mag.finish _ _ qq198 :)
   exact Classical.byContradiction qq199)

end OAI.NumberTheory.ShaFiniteness.Init.Play
